import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35614 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 12616974396) (lf 90117)) (node (lf 55528894341157) (lf 12080021511) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 737324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 6493893502061884063756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793767374980) (lf 3490115) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 117653784674309) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1080962874132299828) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056363) (lf 6936768483318561112078) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 136347495268380) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 1117004865827717196) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 118757188632596) (lf 2023669) (lf 2023669))) (node (node (lf 50029859659795) (lf 963857190736281630) (lf 50029859659795) (lf 50029859659795)) (node (lf 94905178115550791936065562) (lf 86867458834462) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 136355548954736) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521933528) (lf 6936804524210208047140) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597575) (lf 3211559) (lf 15570108478) (lf 1597575)) (node (lf 96218610196643) (lf 102260219002885) (lf 96218610196643) (lf 96218610196643)) (node (lf 4899528773) (lf 918829986595913774) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 7674539165976971395084) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 15033171975) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465167) (lf 136351522422836) (lf 5436465167) (lf 5436465167)) (node (lf 16175177933) (lf 990906276760911886) (lf 16175177933) (lf 16175177933))) (node (node (lf 46731190542357) (lf 3506547) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 1008908577555300380) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486509076) (lf 123159127523406) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007157) (lf 990893083158052886) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 5637505029) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 126454441230366) (lf 33538661785629) (lf 33538661785629)) (node (lf 6107619407) (lf 846758102060990484) (lf 6107619407) (lf 6107619407)) (node (lf 14020088513050675347516) (lf 14765293604) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 122887) (lf 3178801) (lf 127557845188696) (lf 122887)) (node (lf 3825606697) (lf 12483354682) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 131953073193006) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899593) (lf 103363488743436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370723245044590043142) (lf 3227993) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 26941189365777) (lf 15435874311) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434573) (lf 16107044918) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040714415) (lf 7674584206371291693076) (lf 16040714415) (lf 16040714415))) (node (node (lf 84023517546408279848181766) (lf 3473789) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65425170178103) (lf 123151745499164) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804116066455) (lf 16912449620) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 747682204699901978) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228112407) (lf 95666571755566) (lf 4228112407) (lf 4228112407)) (node (lf 1548473) (lf 1035926877187244076) (lf 1548473) (lf 1548473)) (node (lf 811043) (lf 16845684774) (lf 811043) (lf 811043)) (node (lf 3514795) (lf 990906278371524646) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3522871) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3020251171) (lf 13825064967) (lf 3020251171) (lf 3020251171)) (node (lf 1679437) (lf 102266661453876) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 666610814337318926) (lf 811083) (lf 811083))) (node (node (lf 5435957263) (lf 3490145) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 837756396002066460) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 9298167921729048674362) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587504) (lf 101165002326036) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893333) (lf 102258473926661) (lf 10268893333) (lf 10268893333)) (node (lf 94300641405253634983526424) (lf 86867056099358) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526963769417) (lf 15435874394) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440295481) (lf 990906277566218266) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2885984291) (lf 98965106638900) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1080966172666970156) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 2056254) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244303) (lf 118759067680816) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3375389) (lf 990906279847919676) (lf 286731)) (node (lf 810740302977712260) (lf 102263641554998) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127007083520195) (lf 1135032458745249836) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076843046387410583718) (lf 78074720927756) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812062219) (lf 3260741) (lf 1812062219) (lf 1812062219)) (node (lf 90671650296583557193433100) (lf 14362402902) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 117659824472116) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 828740400922951694) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3539307) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 837768490630152220) (lf 33538661720085) (lf 33538661720085)) (node (lf 102157552558725185994768402) (lf 9150611993433217990732) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007219) (lf 84672461881366) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707979) (lf 10603446279) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126003273486450858) (lf 9297996769550045495326) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138553499295948) (lf 15234859020) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531562716496056) (lf 101166076067876) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1335443) (lf 3326247) (lf 114362363281476) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1026922978548154426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 102266258800686) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 6125057699778824273932) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 42334217805837) (lf 3342673) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510351) (lf 1080989263820882020) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 927853678659469366) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 927853678659469340) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401623) (lf 136353267253326) (lf 5973401623) (lf 5973401623)) (node (lf 8121131061) (lf 936831191234363414) (lf 8121131061) (lf 8121131061))) (node (node (lf 1279055281468424204) (lf 125351036813317) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 11658900734477227884572) (lf 810743593928343596) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1576312651909808158) (lf 1130512368188047382) (lf 1576312651909808158) (lf 1576312651909808158)) (node (lf 1139548161054703836) (lf 6936804525309719674918) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1171591) (lf 3195187) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 1080976068271767557) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 918833285130797108) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 7674728317161321299980) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938911371) (lf 3359067) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215841098488869093392) (lf 16107044871) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750395977) (lf 918836584605384762) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 91269397528596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118208171532435) (lf 8925708295) (lf 118208171532435) (lf 118208171532435)) (node (lf 65425170161703) (lf 1026943867054456860) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076770979996205891734) (lf 125358687682646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 96767358402586) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671546511) (lf 95666572001326) (lf 10671546511) (lf 10671546511)) (node (lf 1597507) (lf 102258474139692) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 15235153968) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 6936804530807277813808) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3309881) (lf 1384583) (lf 1384583)) (node (lf 3959775243) (lf 6040485893) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386436) (lf 8265060178308352278580) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958125) (lf 6125012664882062114830) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 3424613) (lf 9731956877) (lf 9731956877)) (node (lf 3691405331) (lf 1008893184392282140) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579145) (lf 131953878499386) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085497268139327664) (lf 103364025614356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1253525) (lf 6040027141) (lf 1253525) (lf 1253525)) (node (lf 12416622745) (lf 10603560990) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 125359358771296) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164280) (lf 1044956070164627482) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11208532131) (lf 918833285130780677) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 112156226453548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 16845946950) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178773) (lf 7674692312553558081592) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 127555966140476) (lf 77978150488493595035746308)) (node (lf 1026919682362613892) (lf 136348368306230) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118211393151171) (lf 1135043453861691436) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 990873291277369356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3211591) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 131948912263173) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 12080332852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501029) (lf 103363622961166) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3441009) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 1008905279020367900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 131955086458956) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776331) (lf 98959536521221) (lf 102815008776331) (lf 102815008776331)) (node (lf 1126002723126591642) (lf 113260301500446) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16913244364) (lf 1130512367651176462) (lf 16913244364) (lf 16913244364)) (node (lf 1007675) (lf 7969840206738331500580) (lf 1007675) (lf 1007675)))) (node (node (node (lf 106501) (lf 3440941) (lf 114362497499206) (lf 106501)) (node (lf 1384489) (lf 1080966174076698682) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 8855401021365870575662) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 747674508118507532) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79174300680324) (lf 3424597) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384938639) (lf 1135032459483644004) (lf 131403384938639) (lf 131403384938639)) (node (lf 936862535504150670) (lf 6040485942) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927759) (lf 6936669407425293664276) (lf 7449927759) (lf 7449927759))) (node (node (lf 810731505810817156) (lf 3473785) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 13690830876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839052823) (lf 136347495645268) (lf 5839052823) (lf 5839052823)) (node (lf 7852564565) (lf 990906277297782806) (lf 7852564565) (lf 7852564565))) (node (node (lf 17044242358287) (lf 136348368306220) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091061) (lf 11677319212) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 16845586458) (lf 123709890961617) (lf 123709890961617)) (node (lf 9335178535360133824700) (lf 846767993571999782) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 204807) (lf 3424565) (lf 204807) (lf 204807)) (node (lf 12416524453) (lf 13691297868) (lf 12416524453) (lf 12416524453)) (node (lf 5302214667) (lf 12080037940) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579047833768) (lf 114358605185036) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6420178585566483398790) (lf 3490139) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 16644104312) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192721) (lf 113262180548666) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312604388730732592) (lf 7674638249566820237332) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963857191877664902) (lf 86863432089607) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1515577) (lf 15301640220) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 138552827412566) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 846761396502233114) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 1080959575597105157) (lf 1302673) (lf 1302673)) (node (lf 13356277955) (lf 136347495350316) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1130512370469748792) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 103365904662576) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384581) (lf 3473723) (lf 1384581) (lf 1384581)) (node (lf 11745452171) (lf 125351037140999) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 927840484922605620) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941675) (lf 84671925010446) (lf 1941675) (lf 1941675))) (node (node (lf 1187981) (lf 3359079) (lf 1187981) (lf 1187981)) (node (lf 12148170899) (lf 10603446300) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 113263388508236) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 1044916484390240276) (lf 958515) (lf 958515))) (node (node (lf 1777817) (lf 229381) (lf 1777817) (lf 1777817)) (node (lf 16711622809) (lf 810734797969588254) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043033) (lf 138553498501216) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496542763149099064) (lf 6936723459416915230756) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013854883) (lf 1008905279020367877) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 13825065004) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 1802339) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293461) (lf 120958627594296) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 120960238354494) (lf 1597573)) (node (lf 56628540203047) (lf 1105974) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 810743596075876398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 82472767504396) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624270987) (lf 3375437) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 737287) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 9298185932829023305780) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 7674728318260832927758) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 102258474139676) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544182333624451366932) (lf 8265105228598277226574) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859795) (lf 96767089967126) (lf 1859795) (lf 1859795))) (node (node (lf 102265185853578) (lf 102258474057733) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723570860085) (lf 1116979577060278302) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305311) (lf 1022407285298987028) (lf 6510305311) (lf 6510305311)) (node (lf 1711436586065756268) (lf 120957285416996) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1155205) (lf 3359023) (lf 118761215164496) (lf 1155205)) (node (lf 7046766631) (lf 1135009369739460666) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 123156980039726) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915945) (lf 96766418878476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 1071953480082866318) (lf 15301927012) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1071970524325265550) (lf 737334) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194319) (lf 6125057704176870785044) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447049751) (lf 3375485) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796967) (lf 6040485916) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 15301640276) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 127553416003606) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595983) (lf 1089580) (lf 2080595983) (lf 2080595983)) (node (lf 34638576082975) (lf 98961684070444) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709823844560) (lf 15235055652) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260675) (lf 936839987327385638) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335889) (lf 3359031) (lf 335889) (lf 335889)) (node (lf 15637881001) (lf 963883579015348302) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 837768492777685044) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 127552744914956) (lf 892971) (lf 892971))) (node (node (lf 7600842271574514024582) (lf 3318163) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686353) (lf 16912539772) (lf 16174686353) (lf 16174686353)) (node (lf 114912858317001) (lf 1026922976333479994) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856689) (lf 828743699457835028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 95666571690012) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136297) (lf 16912449564) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287332425) (lf 1035953265466703962) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781975) (lf 936833390257618970) (lf 16577781975) (lf 16577781975))) (node (node (lf 1843345) (lf 11677319173) (lf 1843345) (lf 1843345)) (node (lf 14161600707) (lf 927843783054671916) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644037) (lf 120958896332860) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260685) (lf 107763951239216) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646737) (lf 3309887) (lf 1646737) (lf 1646737)) (node (lf 26941055131685) (lf 688133) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 963869282075836468) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 90169483231246) (lf 1958059) (lf 1958059))) (node (node (lf 1712273) (lf 3539303) (lf 1712273) (lf 1712273)) (node (lf 1482805) (lf 112155286667292) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 13690896460) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811091) (lf 107762072190996) (lf 811091) (lf 811091))) (node (node (lf 50029859676187) (lf 783713205641134110) (lf 50029859676187) (lf 50029859676187)) (node (lf 32439015923739) (lf 9297969747952281223198) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008925627905540248) (lf 138553766936676) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238745) (lf 6936768495413189017636) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 55528894275619) (lf 1116991671687872519) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 136347495596076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777095) (lf 16846225512) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227927) (lf 118759604551736) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 8560172059089269456956) (lf 155655)) (node (lf 88253503491431971867082756) (lf 12080701492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1135030259721961516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 6936615359831718608908) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1006739467) (lf 3178821) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 14362001413) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 1116991671688134708) (lf 121510062301325) (lf 121510062301325)) (node (lf 1663147) (lf 7674638246268285353998) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 3441003) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 360476) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107603027) (lf 13690945612) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 1044956069761974292) (lf 2056437) (lf 2056437))) (node (node (lf 50029859659787) (lf 1134993976576671774) (lf 50029859659787) (lf 50029859659787)) (node (lf 94905178124557991190806554) (lf 10603642910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107521051) (lf 138554572243056) (lf 6107521051) (lf 6107521051)) (node (lf 1121531563521933496) (lf 828752495550857252) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1204363) (lf 3227943) (lf 7674737355146901635140) (lf 1204363)) (node (lf 127005338443943) (lf 102260621656069) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 1008901980485500974) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 990876589812301836) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42333143932939) (lf 3211601) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957880799342247591950) (lf 15033491552) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 43435743043599) (lf 138550545711156) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 114358739402766) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 1026922976333217820) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 125358150811726) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 101165136543766) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537050976269) (lf 9060384812) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 131951999451166) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107619359) (lf 16845537300) (lf 6107619359) (lf 6107619359)) (node (lf 1711436585663037500) (lf 6936768496512700645414) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 188423) (lf 3211569) (lf 15571058792) (lf 188423)) (node (lf 7046832169) (lf 112155823800325) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 136351119769646) (lf 14564335817) (lf 14564335817)) (node (lf 136904835899561) (lf 120955674804236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370723245044522893318) (lf 3277145) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695688749) (lf 15436144742) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523155985) (lf 16643981366) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 990882087907393556) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 3506557) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772698647) (lf 125351037190172) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068102) (lf 1026938369496268886) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135043461982748852) (lf 91269800181786) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 4228112399) (lf 837765197128482862) (lf 4228112399) (lf 4228112399)) (node (lf 1548465) (lf 1080962874132037676) (lf 1548465) (lf 1548465)) (node (lf 1876195) (lf 1130512369932877872) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 114360350015526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 3959791659) (lf 13825531982) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921925) (lf 7600977391653600460852) (lf 44535388921925) (lf 44535388921925)) (node (lf 811051) (lf 990873291411587086) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 3514795) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 918821190502694940) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353743) (lf 123157785346106) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 846758097967349780) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253527) (lf 102263507337244) (lf 1253527) (lf 1253527)) (node (lf 11511308765289750265880) (lf 86867458752542) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103971162662587912732344344) (lf 16107044954) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66528440164409) (lf 114359544709146) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3422855203) (lf 837768490630152197) (lf 3422855203) (lf 3422855203)) (node (lf 55531042054213) (lf 1116994970222805036) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 15235317828) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260687) (lf 14765391920) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3440925) (lf 114361826410556) (lf 548875)) (node (lf 1026913085091496068) (lf 9060433974) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393167559) (lf 15301640236) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885902347) (lf 3293509) (lf 2885902347) (lf 2885902347)) (node (lf 90673421238059478307651620) (lf 123151745499141) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 1008905279020679220) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389533805) (lf 101164599672846) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 918833285130780700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 125358016593996) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 6125057705276382412822) (lf 2056439) (lf 2056439))) (node (node (lf 85231410240267290920763402) (lf 10604306462) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126003273486450842) (lf 102265185058846) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15034196172) (lf 16845471756) (lf 15034196172) (lf 15034196172)) (node (lf 1121530463204868280) (lf 846766894060372004) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1597587) (lf 3162411) (lf 14765555780) (lf 1597587)) (node (lf 1035920284480454790) (lf 1026922978682372154) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 112161863598126) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 6936714439023520940044) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 3162451) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 1117018059967332357) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 13690830902) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 6789077440436839301140) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840614172431630340) (lf 3408249) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 112156226453532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 138552290541646) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 10066837526) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478020865789331144716) (lf 125353251864620) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685107381) (lf 95661135872044) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 138003474464790) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 7674674288259443916838) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1237127) (lf 3277107) (lf 1237127) (lf 1237127)) (node (lf 12416524455) (lf 1117004865827602437) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 98961684086836) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 990899679556829196) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124955787) (lf 3391835) (lf 113810124955787) (lf 113810124955787)) (node (lf 11216124826914795094032) (lf 16643981317) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 8265060181606887161914) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 6789194534027151147028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 711652314142883974) (lf 8926167047) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93694038668630720082395158) (lf 1080987063388209180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270018969750) (lf 126458199326806) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147447) (lf 828746997992718362) (lf 8121147447) (lf 8121147447))) (node (node (lf 87421510402190) (lf 963865986829303854) (lf 87421510402190) (lf 87421510402190)) (node (lf 4765294659) (lf 112155286749228) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 16845766704) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 7674674293757002055728) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3359035) (lf 1646727) (lf 1646727)) (node (lf 90067113590792198824411146) (lf 123151745449989) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12248998395249496195084) (lf 8486421107193269551156) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941731) (lf 6493947546356924235790) (lf 1941731) (lf 1941731))) (node (node (lf 1187983) (lf 3457381) (lf 1187983) (lf 1187983)) (node (lf 92484965266054652776169490) (lf 1080950779503951900) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132506252353741) (lf 9298276008120105762874) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 891794094777942036) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 123151744991237) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 8855220868584682405918) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 126458870415456) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466033208) (lf 14765211674) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476967587) (lf 98961684070405) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943860034904068) (lf 1035940071326973996) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 16846028880) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 990895284463042616) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3359011) (lf 120959432949822) (lf 1138821)) (node (lf 1368103) (lf 442373) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 16643981356) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 8559955859918876213260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3227975) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 136347495645189) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 8412724202890844700724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 120955809021966) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 1026919677798285340) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972369429) (lf 136353133035596) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 7674593214670058078230) (lf 2056419) (lf 2056419))) (node (node (lf 837756402512576650) (lf 98964972404780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1548349) (lf 1116979577060229150) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 15234875406) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 990895283120865316) (lf 2072827) (lf 2072827)))) (node (node (node (lf 172037) (lf 3457325) (lf 118760544075846) (lf 172037)) (node (lf 2751782949) (lf 1116994970222804997) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 117659421818926) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 792710504392294412) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918813498284261508) (lf 3473749) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 792729753094504590) (lf 15301640197) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781587041621250719886) (lf 123151745450038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 990876590349172756) (lf 7449927727) (lf 7449927727))) (node (node (lf 98966046916740) (lf 3539321) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857884217955877012) (lf 1008919572671741980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 737364) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852564533) (lf 114359276273686) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870935) (lf 136347495268359) (lf 34636696870935) (lf 34636696870935)) (node (lf 138551150198964) (lf 98959670804524) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101305049) (lf 1022408385884373028) (lf 15101305049) (lf 15101305049)) (node (lf 3162371) (lf 7674692302657953431590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598023) (lf 3473717) (lf 598023) (lf 598023)) (node (lf 15637749925) (lf 13690830855) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 7527109350565335220276) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052578913616040) (lf 990910674673270796) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7600770206283894702214) (lf 3539291) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686383) (lf 16912449541) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 102260621869114) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074449) (lf 990888684977258516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 2953019397) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 15435874332) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 1026943867054456922) (lf 66526426882133) (lf 66526426882133)) (node (lf 13798705064517816729654) (lf 990895282449776666) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 15100797073) (lf 1080959575597105159) (lf 15100797073) (lf 15100797073)) (node (lf 13624713411) (lf 138546787041324) (lf 13624713411) (lf 13624713411)) (node (lf 107598382910851810972958756) (lf 138003474743352) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178765) (lf 936845484885524528) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646725) (lf 3506491) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 131948912214021) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 8265069185507607035956) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958115) (lf 6125057700878335901710) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 3408231) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 95660598984732) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966728) (lf 112156226519116) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974947) (lf 9932619796) (lf 974947) (lf 974947))) (node (node (lf 14564139161) (lf 1089564) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424494424216) (lf 6862999530218191224862) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930377) (lf 126459138850916) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456473) (lf 747687702258040868) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8338730055520019054755) (lf 1026919677798285317) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 117653516222508) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 1859804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326229) (lf 12348538936) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 13959299134) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 918836583665713157) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 810743596478529582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 6125012663782550487052) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476885643) (lf 3440973) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 1106010) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 125356405981236) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 107761669537806) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 442396) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 117661569302606) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 6936804516513626652694) (lf 1859763) (lf 1859763))) (node (node (lf 102264984453258) (lf 102263507337260) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064438813) (lf 10603937822) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510272591) (lf 1022418280415428628) (lf 6510272591) (lf 6510272591)) (node (lf 14020088513050675347516) (lf 11006361636) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1220741) (lf 3408175) (lf 14765654096) (lf 1220741)) (node (lf 3288670245) (lf 12482723845) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 125356003328046) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803301) (lf 990893082486964236) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43433863667727) (lf 3424599) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 1080990363332509798) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1712209) (lf 15033172022) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 6493992585651732906004) (lf 16175194287) (lf 16175194287))) (node (node (lf 84022336846697872777953286) (lf 3391869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772796951) (lf 136347495596060) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441649815) (lf 15435874388) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 6125057707475405668378) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228112411) (lf 360455) (lf 4228112411) (lf 4228112411)) (node (lf 34638307647519) (lf 963869282075574316) (lf 34638307647519) (lf 34638307647519)) (node (lf 827491) (lf 16845668388) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 120957419634726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 3408183) (lf 598033) (lf 598033)) (node (lf 8560118009301034123428) (lf 1135020364855738446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 8264979113515059462196) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 5682263785514463297550) (lf 909411) (lf 909411))) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 1080961229026295952) (lf 86864371630108) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573325) (lf 1116994970223067194) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057660081) (lf 7674674278363839266836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410069) (lf 98959536390149) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136281) (lf 810734797835304990) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769429) (lf 1080989262411497562) (lf 66526963769429) (lf 66526963769429)) (node (lf 136356019618006) (lf 120956614328346) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 123155906756752) (lf 11678031918) (lf 123155906756752) (lf 123155906756752)) (node (lf 8338874188302428700867) (lf 102260621656108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 15235252284) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293453) (lf 108863462883376) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384601) (lf 3350935) (lf 1384601) (lf 1384601)) (node (lf 26941055131661) (lf 1089620) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 98962086985780) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859787) (lf 6936723447322287325198) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 3178857) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579237) (lf 5637505052) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906933904) (lf 117661435084876) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811059) (lf 990906277163565076) (lf 811059) (lf 811059))) (node (node (lf 32437539397651) (lf 86870478733342) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178124558541550665770) (lf 98966650126366) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 131956831289446) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238713) (lf 7674638258362913259556) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29140078370853) (lf 1135006071070359604) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878649892996) (lf 688172) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777063) (lf 5682236762817187397644) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277079) (lf 14765457464) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 548871) (lf 3244315) (lf 107764756545596) (lf 548871)) (node (lf 125906229436579) (lf 102258474139653) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 15033172012) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 639588117061419020) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812045835) (lf 3195205) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 14362386518) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 12080283700) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023323630321834) (lf 990888684574605326) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3422773267) (lf 3457387) (lf 3422773267) (lf 3422773267)) (node (lf 33538930286613) (lf 11677319196) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 123158993305676) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 14765162516) (lf 2007267) (lf 2007267))) (node (node (lf 50031738740763) (lf 10603446277) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 837756397747126302) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 138555109113976) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1121531563521802424) (lf 7674674287159932289060) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1335435) (lf 3260711) (lf 990900782826569796) (lf 1335435)) (node (lf 127005338427555) (lf 1008908577555300357) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1080959575597170734) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 8559982881516640485388) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 24740957921293) (lf 3244369) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 1035953267547095140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302181903) (lf 1135009369000722486) (lf 5302181903) (lf 5302181903)) (node (lf 15906676941) (lf 118756785979406) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 1080966172666970140) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401671) (lf 126457662455886) (lf 5973401671) (lf 5973401671)) (node (lf 8121131109) (lf 846759197478977558) (lf 8121131109) (lf 8121131109))) (node (node (lf 1279038238836817932) (lf 6040158213) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 68723570810909) (lf 136350046027806) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107553823) (lf 1130494776001740822) (lf 6107553823) (lf 6107553823)) (node (lf 139104664395965) (lf 990888686185218086) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (node (lf 7046897705) (lf 112156226453509) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 138550143057966) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 1044912086343729164) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124972175) (lf 3293529) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688745) (lf 16107044869) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192783) (lf 16912449590) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 90169885884436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879251) (lf 3539325) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307680295) (lf 136347495645212) (lf 34638307680295) (lf 34638307680295)) (node (lf 972895731106496662) (lf 14362034262) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023543) (lf 792718200973688858) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 837765197262700590) (lf 10671579287) (lf 10671579287)) (node (lf 1515697) (lf 1116991671687872556) (lf 1515697) (lf 1515697)) (node (lf 1892579) (lf 124809335144496) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 14765309990) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3227961) (lf 1187975) (lf 1187975)) (node (lf 3959808043) (lf 117653516222469) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 918833285667848244) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 81373390077966) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 3375461) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 927828389891653660) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573265) (lf 125356808634426) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919390896) (lf 7674692292762348781588) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416393367) (lf 112155286536197) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 1116979577059901470) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048106303450790821912) (lf 16643981402) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66527500640313) (lf 990910675612794906) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2886000675) (lf 837768495663366196) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 12482723884) (lf 55531042086981) (lf 55531042086981)) (node (lf 8707908163813707907236) (lf 13154345028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293455) (lf 127555160834096) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3473693) (lf 118759872987196) (lf 286739)) (node (lf 8412526037914533249156) (lf 125353251864630) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486189767) (lf 15435874348) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 6936642381429482881036) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3342661) (lf 9597722763) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 125351037190149) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132676) (lf 1035926877187555380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 846754799432466446) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3375473) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 927840484519739420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 9150621000632472748108) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 90170020102166) (lf 2023651) (lf 2023651))) (node (node (lf 85232590831888008332066826) (lf 95666437472300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126003273486385306) (lf 112160789856286) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16913268957) (lf 1130485979371716622) (lf 16913268957) (lf 16913268957)) (node (lf 1024123) (lf 7231970443788607258660) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597603) (lf 3375405) (lf 127556503011396) (lf 1597603)) (node (lf 1035923583082487942) (lf 1035930177802911802) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 113261375242286) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659657) (lf 90169349013516) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000833945388945089052676) (lf 3375445) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 1117018060839911524) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 113255335444534) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 675621312126959636) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 3424633) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 1008918473160097820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151127) (lf 14362001492) (lf 5839151127) (lf 5839151127)) (node (lf 8389566549) (lf 990900779739562006) (lf 8389566549) (lf 8389566549))) (node (node (lf 1279055281468375052) (lf 126452763508780) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 16980091067) (lf 95663149137964) (lf 16980091067) (lf 16980091067)) (node (lf 6510288977) (lf 16845553686) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054572732) (lf 990893084231794726) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 15637749927) (lf 1135019265344110668) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 98962086740020) (lf 6107537483) (lf 6107537483)) (node (lf 8855486620552901755048) (lf 8560172032700990390284) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198697611) (lf 3440987) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124826914660876304) (lf 16644087928) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418129) (lf 112162668904506) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992432) (lf 6936768486617095995412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7895918115861830975622) (lf 136348368306183) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 15033171996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 131955757547606) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798679) (lf 990893083426488346) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302681) (lf 95666572050478) (lf 1302681) (lf 1302681)) (node (lf 5570601027) (lf 5637586988) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 846777891659677752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 990893084902883376) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3391803) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 123151745449991) (lf 11745452195) (lf 11745452195)) (node (lf 100344827885064449117683724) (lf 8855355988668131672116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056429) (lf 693632412101591054) (lf 2056429) (lf 2056429))) (node (node (lf 11879456911) (lf 3506533) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 1116979577059786780) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 136351925076026) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 936830091722735636) (lf 958563) (lf 958563))) (node (node (lf 14563877013) (lf 125351036682245) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280873) (lf 9297942726354516951070) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509721) (lf 131956428636256) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643491687329514818043960) (lf 127553684439066) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013838499) (lf 98961684070407) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 1117004865827602476) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427989127207) (lf 14496325720) (lf 65427989127207) (lf 65427989127207)) (node (lf 3227925) (lf 103366441533496) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 13153894462) (lf 1204357)) (node (lf 30239321546787) (lf 1089590) (lf 30239321546787) (lf 30239321546787)) (node (lf 127008023044291) (lf 16912449580) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 81373255860236) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403045515) (lf 3260743) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 737285) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8855446060660679245876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 9529966606) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447603) (lf 1080962874132037660) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972254741) (lf 138552156323916) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 990883187553255446) (lf 2056403) (lf 2056403))) (node (node (lf 86871821664394) (lf 3624239109) (lf 86871821664394) (lf 86871821664394)) (node (lf 33539064504365) (lf 10603888670) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510305367) (lf 16845488142) (lf 6510305367) (lf 6510305367)) (node (lf 2056379) (lf 103365099356196) (lf 2056379) (lf 2056379)))) (node (node (node (lf 303109) (lf 3506477) (lf 14765572166) (lf 303109)) (node (lf 3288670247) (lf 1116994971095728186) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1026916379263713326) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 7231916387398939181068) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112159649513604) (lf 3490133) (lf 112159649513604) (lf 112159649513604)) (node (lf 1071953480082866342) (lf 15301910628) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1071971074416656526) (lf 688182) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449731119) (lf 8559982885914686996500) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966248267908) (lf 3187075) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857885867424645268) (lf 1080977167783411740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 15033172052) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 118757322850326) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080595991) (lf 138547525812268) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148527) (lf 837768490630152236) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305041) (lf 1022418281489170468) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 990895283255083046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 139269) (lf 3506485) (lf 139269) (lf 139269)) (node (lf 12416589993) (lf 13691314252) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 7600896326860307644468) (lf 6107521035) (lf 6107521035)) (node (lf 893027) (lf 118756651761676) (lf 893027) (lf 893027))) (node (node (lf 7600842263877932630150) (lf 3162463) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849681) (lf 16912523388) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901350691461298454544) (lf 12482936890) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074417) (lf 8560081965106489327636) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910037) (lf 8925839388) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 16107044892) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769431) (lf 1080987063388209242) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 103364428267546) (lf 16712130791) (lf 16712130791))) (node (node (lf 1843359) (lf 1116988374160179246) (lf 1843359) (lf 1843359)) (node (lf 14161584323) (lf 442412) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 15235219512) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 120958090723376) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253521) (lf 3522875) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 136347495596037) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 8855364995867386429492) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056431) (lf 6936714440123032567822) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 3424615) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 98959536521244) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 1026932871938080844) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974931) (lf 990899680093700116) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 229383) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 810734799982854174) (lf 1531963) (lf 1531963)) (node (lf 136904298930329) (lf 131956697071716) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775456441) (lf 91270471270436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 1026919677798285319) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 6040485932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214755541699262988326) (lf 2056412) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162391) (lf 990906279579484216) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 14496235582) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 918836587491065914) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 98967723868206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 6493947545257412608012) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624369291) (lf 3457357) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994319) (lf 1026943867054456837) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 126455917625396) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 990900779202691086) (lf 16175177957) (lf 16175177957))) (node (node (lf 46731190509587) (lf 3424627) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 918836583665713180) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974708232082422267924) (lf 13825163342) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 828744798969462806) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 112155286667269) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 123155906297886) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510272543) (lf 846758100450377748) (lf 6510272543) (lf 6510272543)) (node (lf 1711436586065756220) (lf 990899681167441956) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1351813) (lf 3457327) (lf 127557308317776) (lf 1351813)) (node (lf 3825541157) (lf 12483338298) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 8855473078959908634670) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388489) (lf 101164465455116) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81604190059559036492267526) (lf 3178841) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071952929991475342) (lf 15435874309) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 15301640246) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 6936714443421567451156) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 688156) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 16107044948) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 6936714446720102334490) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636696838159) (lf 1105964) (lf 34636696838159) (lf 34636696838159)) (node (lf 11732412989545260630046) (lf 98962086723628) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 843875) (lf 1130512369261789222) (lf 843875) (lf 843875)) (node (lf 3449251) (lf 11140579366) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598041) (lf 3424567) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 13825064965) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 8412553066105004310580) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 6124985643284297842702) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 3408225) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 810734797835190300) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 12482986042) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 7969822183543728963604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893717) (lf 98964972404764) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119913) (lf 86865042833438) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865737) (lf 1117018059967332442) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 10335272986) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 11678048302) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1008908577555300396) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 16845865020) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162383) (lf 990906279042613296) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646745) (lf 3547567) (lf 1646745) (lf 1646745)) (node (lf 24741897609229) (lf 688135) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1026919677798547508) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859755) (lf 990883187016384526) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 125351036813340) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609772716176) (lf 1008918473160212556) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 114359142055956) (lf 679987) (lf 679987))) (node (node (lf 32437539397643) (lf 837756401169678366) (lf 32437539397643) (lf 32437539397643)) (node (lf 94905178124558541550665754) (lf 86867056181278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 136354877866086) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 990888686051000356) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 55528357437477) (lf 12080021509) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 14362001452) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 6051171644292049518604) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293463) (lf 972880879511126076) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155659) (lf 3277083) (lf 108864268189756) (lf 155659)) (node (lf 125906229469349) (lf 102263507337270) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497987) (lf 1080989262411497516) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394278) (lf 990869992742436876) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2885787659) (lf 3227973) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 14362001415) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 9150548929844295155764) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 96766553096206) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3506539) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 98959670804508) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 8486529206778466173004) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 127553281785876) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707987) (lf 10604290078) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399583387) (lf 9150422816960100646942) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218701) (lf 120955675107340) (lf 139103322218701) (lf 139103322218701)) (node (lf 9187586568371679461560) (lf 990893084097576996) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597579) (lf 3309863) (lf 990906280384790596) (lf 1597579)) (node (lf 783718705347707014) (lf 1026922976333217797) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 11677384750) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 84671790792716) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217707533) (lf 3260753) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510375) (lf 1080989262411497477) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300615) (lf 12482723894) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484301) (lf 14765113358) (lf 16980484301) (lf 16980484301))) (node (node (lf 83417800140907063963435012) (lf 3309943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 12482723868) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986683991) (lf 131955220676686) (lf 7986683991) (lf 7986683991)) (node (lf 8121131093) (lf 103364159832086) (lf 8121131093) (lf 8121131093))) (node (node (lf 1279055281468424212) (lf 9060433964) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 68723570745373) (lf 138549069316126) (lf 68723570745373) (lf 68723570745373)) (node (lf 5839118367) (lf 1130500273559961622) (lf 5839118367) (lf 5839118367)) (node (lf 139104127525053) (lf 96768163708966) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 581639) (lf 3162419) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 1026932871938015237) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 837768490630168628) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 9395748876) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198713999) (lf 3342681) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688721) (lf 16107217008) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412305) (lf 7896125300132025040954) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856716849) (lf 747678906165018644) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 737308) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 123159664394326) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147495) (lf 990888685379911706) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671579279) (lf 927837189810274350) (lf 10671579279) (lf 10671579279)) (node (lf 12617973936) (lf 12080021548) (lf 12617973936) (lf 12617973936)) (node (lf 1859779) (lf 138003474677808) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3277113) (lf 1253511) (lf 1253511)) (node (lf 3959775267) (lf 117653516222471) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 918833286070501428) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 82472901722126) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 3391845) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 86867055984668) (lf 3691405347) (lf 3691405347)) (node (lf 132505178595473) (lf 126456320278586) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367650955440) (lf 990895282047123476) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14563877015) (lf 5637373957) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 1134993975837818910) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297584074776) (lf 16912449626) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 118757591285786) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87650737709102135901454371) (lf 837768495797583924) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926090784102505085681668) (lf 112155823800364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 16845930564) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326223) (lf 846777889176649784) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548899) (lf 3490077) (lf 14765490236) (lf 548899)) (node (lf 1026919682161262724) (lf 131950321729590) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 16107044908) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 7231790286609372577804) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403029131) (lf 3162439) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 126452897726554) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 1116991671688183860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 990895281644470286) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 3408241) (lf 10403111059) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 98961684070428) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 117661905731730) (lf 126457528238156) (lf 117661905731730) (lf 117661905731730)) (node (lf 2023635) (lf 6936723451720333836310) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 95666571690028) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224218816401005428890) (lf 8855364983772758523934) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295948) (lf 1130494775464869902) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007707) (lf 7674692301558441803812) (lf 1007707) (lf 1007707)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 990906280519008326) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1080966172666970117) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 11677630510) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659625) (lf 6494001588452941152268) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 1117018059967332359) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656582) (lf 13825065014) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584210991) (lf 82473304375316) (lf 7584210991) (lf 7584210991))) (node (node (lf 83572884127876) (lf 3449251) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759956) (lf 1026932871938015260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 125351037190228) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566517) (lf 108861718052886) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 136347495268357) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 95663551791148) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769360) (lf 10335576090) (lf 193520556769360) (lf 193520556769360)) (node (lf 1139548160517701820) (lf 101166210285606) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 11879653541) (lf 13690830853) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1035926877187260468) (lf 6107553867) (lf 6107553867)) (node (lf 9150634525732254580904) (lf 990906276626694156) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198828687) (lf 3473755) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702697) (lf 16643981319) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192777) (lf 8412643141396086767674) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 792714902438805524) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963853893275631750) (lf 1105925) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 1117018059967332380) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 136353804124246) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 101165404979226) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100797081) (lf 1026916381478387758) (lf 15100797081) (lf 15100797081)) (node (lf 97322144410151951708749891) (lf 6040240172) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 1022420481854636088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 101166881374256) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253509) (lf 3440955) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 125351037140997) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 112162266251316) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941707) (lf 990876589946519566) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 3539301) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 1134993975837704220) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353737) (lf 138550948364346) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 120956211675156) (lf 958547) (lf 958547))) (node (node (lf 1515673) (lf 131948911755269) (lf 1515673) (lf 1515673)) (node (lf 16711622825) (lf 95668115193886) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043081) (lf 136354475212896) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543862660726840) (lf 6789149506826970382372) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11476983971) (lf 98962086723589) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 13690830892) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 16846094424) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 936849882932035640) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 13288128574) (lf 1335429)) (node (lf 56628003282983) (lf 442375) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023109831) (lf 810743594062610478) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 675616914080448524) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 1089626) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 123157382692916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 7305793436785970806798) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3539313) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 12080021532) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308436063486623812) (lf 13825114190) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056371) (lf 91269531746326) (lf 2056371) (lf 2056371))) (node (node (lf 102265185853586) (lf 8925921324) (lf 102265185853586) (lf 102265185853586)) (node (lf 33539064504349) (lf 117658348077086) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510305359) (lf 675621314609987604) (lf 6510305359) (lf 6510305359)) (node (lf 2072701) (lf 972867685371592740) (lf 2072701) (lf 2072701)))) (node (node (node (lf 565253) (lf 3522861) (lf 127556637229126) (lf 565253)) (node (lf 3825541159) (lf 1116994971229945914) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 11677679662) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 990888684440387596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112159850864772) (lf 3539285) (lf 112159850864772) (lf 112159850864772)) (node (lf 8781442908838841073806) (lf 15301640199) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416623758) (lf 14362001462) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194343) (lf 84672327663636) (lf 16175194343) (lf 16175194343))) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638441930803) (lf 13825064988) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311441748119) (lf 1117018059967332436) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980582645) (lf 14765178902) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636696870927) (lf 360453) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576148511) (lf 918833285130780716) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272273) (lf 1022420480512458788) (lf 15101272273) (lf 15101272273)) (node (lf 3227907) (lf 103365233573926) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204817) (lf 3522869) (lf 204817) (lf 204817)) (node (lf 15637815465) (lf 113255335444485) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 837768492375031860) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 14765096972) (lf 893003) (lf 893003))) (node (node (lf 7600842271574581174406) (lf 3277151) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686377) (lf 16912449543) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461164236816) (lf 117660227125306) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507191877809) (lf 96766955749396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410071) (lf 9060057116) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 16643981340) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882073) (lf 15033172058) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 882790193923866650) (lf 16712130775) (lf 16712130775))) (node (node (lf 1843353) (lf 1135002772669693998) (lf 1843353) (lf 1843353)) (node (lf 13624729795) (lf 918836583665713196) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 16845832248) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244301) (lf 11811668016) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384593) (lf 3309885) (lf 1384593) (lf 1384593)) (node (lf 837765199679471754) (lf 136347495596039) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082829) (lf 113261777895476) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 990882087504740366) (lf 1958091) (lf 1958091))) (node (node (lf 1450129) (lf 3457383) (lf 1450129) (lf 1450129)) (node (lf 837768498751226002) (lf 102258474057756) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855378520966094717072) (lf 1117004865827668044) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974899) (lf 8560172037099036901396) (lf 974899) (lf 974899))) (node (node (lf 32437673631771) (lf 1105948) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638710399003) (lf 8412526032412612132894) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570696) (lf 136354743648356) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775325369) (lf 6789194542823244169252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 29140078338083) (lf 1116991671687872517) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 126450682986540) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563297027211302) (lf 15571116136) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211543) (lf 114361557975096) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1802302) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 927843783054671877) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 837765192095285294) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 693631312589963276) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 15033475168) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747535) (lf 131953475846196) (lf 7449747535) (lf 7449747535)) (node (lf 16980517101) (lf 108861181181966) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801122323) (lf 3473779) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 102260621656092) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 8855446074954330406990) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 7674674279463350894614) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025429) (lf 112159112134700) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 125354929586206) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510207007) (lf 1022420479438716948) (lf 6510207007) (lf 6510207007)) (node (lf 1711436586065690684) (lf 114360215797796) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1613957) (lf 3522863) (lf 14765719640) (lf 1613957)) (node (lf 7046766629) (lf 12482723847) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 126455514972206) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388457) (lf 990895281510252556) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81605370651179753903570950) (lf 3211609) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 15436128358) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 15435874358) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 738671706910261268) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 3441021) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 14362001436) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 16643981396) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 90170288537626) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080563215) (lf 95666437537838) (lf 2080563215) (lf 2080563215)) (node (lf 12685090993) (lf 1026919677798285356) (lf 12685090993) (lf 12685090993)) (node (lf 811075) (lf 15235072038) (lf 811075) (lf 811075)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598057) (lf 3473719) (lf 598057) (lf 598057)) (node (lf 3154485291) (lf 13825515598) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 8855274923874838855732) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 6493920524759159963662) (lf 909355) (lf 909355))) (node (node (lf 3288473615) (lf 3440993) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 86865042718748) (lf 3691421747) (lf 3691421747)) (node (lf 114912858316945) (lf 8412724206189379584058) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367919587536) (lf 990893083023835156) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5973155865) (lf 98965106622492) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 837756396002181150) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865689) (lf 15301640282) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528440295513) (lf 990899680496353306) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2617548835) (lf 98964972421172) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 1026922976333217836) (lf 55531042021443) (lf 55531042021443)) (node (lf 134705543946405) (lf 1859646) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211535) (lf 114361021104176) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646761) (lf 3359043) (lf 1646761) (lf 1646761)) (node (lf 33538124898317) (lf 1106004) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323589) (lf 1035926877187506228) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056395) (lf 91268994875406) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 3359083) (lf 1543675923) (lf 1543675923)) (node (lf 33538661834773) (lf 131948911886364) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 1026932871938129996) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 990910675210141716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 927828393717252126) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550600218) (lf 963857187447685150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 138553901154406) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904835801273) (lf 96768029491236) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 55528894308389) (lf 12080685108) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 136347495645228) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 6124958620587021942796) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326231) (lf 120958896029756) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p35614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272a6c8c8bf0fd724dc3f54d8f978e0e645f24d8d80c202ac3ea87c8938f271c278c4f109da44624e3c77f0dba191c3408675225a15d4271856b2236427c0258049009a0adc6c78d911b4e36346d4829b094a271a6c8c0491b4a36f46c84da59b1e36946dec5311511369602686750d02012415b8dc3226237426c7c04d0092012c6c78da51b7a14c42528a58a25b446426e912d0cea0124340804d056e012c6eb8dcb1b5a36546e0913186860a6c4e0512f81fe04f2896c0810ae244ae8939129a25216542cb8d1aa25334842d08d46a24f355c892cd450b363472891c1670295446e2ba910f89e202026fcccc519de0ed46224da38e9e331242ec92f10b93266399891d925e247437f484f927a213a460c92511811f7649a87dc981343f443847d5926e1f525efc171145703dc040471394562bf433a86e10dbe1c4c01e803f1bf236ec2e68de6977f0e741cc89928e2703ec381870b0f06095489187130cea0204853804f0c0e2b0c6fc8dc10bde37a2515cafd0e261c2c33a87031b4628ac31d86e10dbe17843c185e304aa03ec01f8081003e09541b5820895fb1c2c33a87030c8a1b7c2218780945728ac88787951af237741b58afd17be317257ec399177d2ac607c80809457368c887870b0e061e0c32386451bba28ac558839507323022515c6750f2a28ac514911b19320202558c7170cea1c0c5df832f00762bf455880812216326607c86e495fb0e741cf8afc977f2efc64c4da3a21e1c5c38587950e06448c31d8ddd06e21e146eb816d065e368c1828c9918ba2efe1ce8bbea2471c2c381878102e61e0a5efc3a317bd447e3ea89370fed44662c48df4a21f1c2c38191190f0a443c2ba858d1be9443e88787030e1644643c186470c8a44446af8ab9156a1e1433a911f221635a437284e72243165c691511f95722ad433a85752222442c27886e4a23b22b428d511b945628a4885485ba0ae216a88cc36b0f2a0eca3e6c0610f9a230a88ad1150f95445e4609115924a2292889c3bf0dc120664928818a2232ad455c8080a21f1c2c33a87030c761b841df8782a21b03bc040419982e602020cbc1990046065a885c2d905ae0202884c263073a0dfa883c6bb0571441617a82f321ad21d643a887d11a5440e1318267040522ee49788baa20303ec04050918f2205fc84850ff90fa21d287ec91511ed43ee3c882e5076e0dea87cc4f912710ffe1ff85f0a1ef02540ca47ab8d3e1eaa83ac69b015241d287ac0a907ca11c2879c4dd096543c622b848ca0db110404047ad8f2a1eb43d7870920d9200649a8800a1df1f340304865924a2192434c8d910d143b62ff864e8f8b1f1441650eb8d421b7a874c6bb0dc924164828666a1cf1aec15a493b8e5a320a3ddc7bb1275439626086cea1c71e54137838ca1c309bc34248e1819e12d2464c94711911f0603c807d03b515ee35c86de8aef1f04470454b8aee01f42bd43918f2a0e422a2c54b0e1e151286fc45f08ba00ba2fbc5bd0bed43762e286bd082e1d6430547a38e5a1e8a86dc24d048e178a86cc5c50b9208a247fc7c511fe199a468c7c111a1232e49e88caa1af116c22c802ea1ab00ac0ca50d38c1e17ca44ec915113943462c386a70f5d433e395879a921b1b3449d893d121d20e634790cb0d9a20e44a3890ca19b170c39e86a30bc521b60f8822e907f033c3dfc26f0571128e2de886d10e21eec3df883b11e6241415285f70946199a3e1c7c3107d23d649788f4a197097c16182a0a19319e433a83ad071124064808666a18f199c46789151209431613282e50705430e25d86caa18323244a38938907b245441e50bf844e1afc11550bd809a089c35f909aa1770d8c03088670f9b242c3e650b987a2106a2fdc04d0bf60ab41144335807a091c0f4820c86570cac3848334821b0434085871ea16f0bb41c450b58e221c742a150b3807605ac04050a18bfe10ec85050b18b8a180434250af83d2082c1048741065d42b60f4820aa1571af4854c4570d09428602690a0a14f01341258080825b042409650a584820d7a421c10902d604b2000c23b00120004140820310860b22851c07900ee0194850c22b005a107284fc04f08760202058c039016142761e28fd69087210c40bc937102d42660269098a137091c02681e90455426611580170101425e02682490459223e49a888ea12b1f14849c9390f4142461c086fd0b09423e10083a10f7942363c986a30e7a1eaa845c36f06e20202844c4450101421e84387a112721f14435891906f6198c37f50878caa196437f837b210b2474497886ea107041c09947bd87ca1cc405485bb0baa23a43de90819062226c83fd05520fb1994238507b80ea15e2483c89f0cce1f0448350798d8212e283bc7570ade150a27cc94710d513ce279807909f141d625f844b08dd41ce208802ea0ab1a6c82a504f8b761ccc34a904ea0e3049428d506f8f2a0eb43d5906d8ce20e22835c6a70b1541a61768332a0cf170c2f050658ff224943f05063874208040928ebca0c30dac197505f887e1e0282ec7930f59416e1f7802ea0b31cbc34c83a30f35415e49e886ca0ab02a4148505385c20dea828c7930f55413e10085d4a09b1f7449a88a0920324f4480504b8e461a5c3cd504985ca0e02823c2f3045541161e884350e720fda325c0a903511926324807f0c95) (ReplayFast.packedGroup 6 0x423dbc7b700211ed63da8010a1a71aac2de90d286f71e441bd43838f220e0a1bec79106f90e063c883808f331e343cc479f8f1a1e7a825c78d209516163c785848ba316ec2e845d38b76174a2eac5bb0ba9423e34d908e87af013c1eb5099809e4262725c5c71c95448e02591229b831cec6e04dc38b8a370a6dec4dd1b7923de35088f6a2771a8489d44f18f2613c23d5c7930f5521b6026886c8bf709242fd50bd848e42f285fc04d217d453e07980b0a1b7170c86d50b9809e42e241fc6c1107d43463c990d0a16f1e5485b50ad848e42b2421c03b1085428612690a0825b00ec096514d811e02c2113c04d044d08a6026822884570134115422f809a08ba20ec04f0839106e027841a8833013c20c422d809a08b2105c03d0415411e0269046816b00e405a41f38b9207ca1edc5c707b504ce01d8132825f00ec09740d58092035206cc04901b1182e2e2860aa10700ec841414d809605320a7c04b029d0546025815081af012406b40d180920342069c04901a502ce01c80b2816f00e405b4131807604c20a5c04b029504d601d81348bc7170c2f145e78b86179a304c5c50c11181e2e286068c0b17143024209807a0822108c03d0421083601e820c841f00f410743f5807e0fd21f9c03f07e50fe601f83f887ef00fc1fb43fb807e0fea1c4c79507110e2e3ca838a871b1e541c6438f8f2a0e3a82cc78d20b117962e185e48bd3170c2f447b18f261ec23d7c7930f5d1ea63c987a8895301242544f5f8f1a3d7a389c69d0e25436602690d8a08b00fc822514b850a0a0471647b38f6600428a4c0e708462bf28a3c0d1012e026604c8684a237018409387eb0f913f1e7e386c91f85433e7f28fe10eca3f3a1ecc41d0b8e0f6438f50bb8cfa09d4139871f212b142c286802e895303bc2549094a133129c1ebc3d70835425604c80d29ee7012402682b69ee31ce431d87809edf1a54100828a9ebf1e3c6b3478b8f163cee02785449ddb3a5414d8fbc8bc31ce482f85e09dd71d5c2a387070f091e2e3ab85450a8e0f6420d47898f121c043c54e4b887210fc1ed4a598ae62962714c16702ca1e126dec6b908ae12d2552ce611dda127477549cf87ca273a4f2c01b003a06524e7cef51ebe067472548f78d72137437247a18d72139c372406380e601c401e803b00da01bc56a80631b1618c447b87a1072627944dfc36b06551e860318d8b0c622b5401f8713137e1cec6e082dd13722ad434c872b139e098c3d0486b8f1a446a3d0c78d12e61e8449c894710d60e04516c17f152d273e039807100da01bc47b8a3c937f018c56a803f0e2626e455a8d8b0c1a1cac2dd86990f1a27fc1008dbc91ef0b4c35d826f21320ad2031cad5007e1c4c01d8063002e00f403889bf1c521cec1b58dc106560b74388822707261e0c89b860d11ee263451689db076a28524c6c997131a0ed44cd48f78f1a26b434c8a2d04c60dec4358871128e245449c88f7154a433c4e74aa59e7628345528deb8b7a37aa79dc78d219d37ae359874f1e7528b634c878d1452270c5038a2d0b761cac10c86b30e9e17cc84a88f0935b26b44cb898d133616f4359874f043209946f54e2993fe00fc3898ab515aa26fc4f28e29142a276c7b7803d04023e6a714ca15131a26fc7148f6f876a28f2714c9bf1c513cee10c85f293cb2efc4f283a313353c2e0ad90ba8f8b1f144354e298e5e1e3401f8713131a266c71489aa9d731c1c29b87849c53414c348911a937f26fc39d82ed1b8126fe0318071002e089c89b803f0e2626fc71489b9074627fa714c06300e2005c11389b9007600e401e89db13fe2ad455f820104323dcc7b88eb91c520eec4c38973033a3cec0e283c11e160cfc7b749bf941a277c4df89970d22080412f83a322920a2c4df806300e2005c113803d228e0a647ba51498f1a20dc43e894520b1451e01e8f9aa28b16ec472884d0ba20c2c30683510f05424e39586910f1a424a8a1c72b0d221e6e3c6879aa26f171489b5141857e1b8289fc85310672454419513d9f2a3ba41838feca27700e401f84eb092d44e635c84e3096d128e359874f0432128a3cec78d0f39414e1329052a26f18c43aa8dc2a26b08047ca51338d72138c37251318c6244b635b86e0a237425443551198a6a1c7a6e0c03b007a370288ac79104ca0ed41bd5085861623ae475891510a537be474892f106137ae2f98c0906f537a633c86e49bcf20f44384dd7a10a1bfa6e8c6b909c61b7a6e1c6b70c0d369e3ab856b0f01362e35d82d30dc11c4e2e187390c761782278c4f10e26362c6d34dc186d60cc26c5c6dd137200e401e8d8a9b7724544754d8b9b9636ec1418d8a9b4f13c401c803f0cfe12445288039007e37ac6f384671b151f2e49287cb00c12bf626a89c7a22a0182278c7030e162bf438986470cea13c437289c71b4d36f62e8879b1b5b23a4497893e9b5305940404da797be28ac3c24da5917a1fd649a87f494b315d40404a2b82de28aa4e3c6750cfe012402784b3138e1dfc6d28da714b1246e49e891b0dfd369e6f58de9093a365252cc7150096013c385854914b237bc2958de89b4b012c6d649c7809628646d689c70686375a4e3c04d1b8113c63898afd09e21c2c38189c70f0a1b748458def1b961c5438586810cea012c024804d009e36b46ca8dc1056e37a42a4829b0a56)) (q (ReplayFast.packedGroup 6 0x49a465087351a7d49a639387291909499e8bf879ca4cb42542a3519f8e5e467a497c435125d498e1d392618d321e7a92fc16d0269497605481ac83ef0b8c0fb8310a4b70bd41c752598aa2049492bc5010a35495607880b6a4a7058c0a8525181d6035a927c7eb0fed493635e8684a49703a405b524990a20c32923c73f075e0bb482892458ce20e3a921c1250619490616f91f0a47f08fc877523d8e461e7291dc3a722d71cb48b552118d26484291cc26f072148de2268470a46b049428f523391922022918c1170a1e009c0ca522f8e6e1e02916c6970f3d48ae0fa83dd0bd148a635e8759082e1812913c4470ca548960928b54a447080439985d0a4430b7c48e521f8e7217a290ec73f20a1486e3a3891ca43303dc0ed52178e7e0ec48285215830a0e02909c2010615301e3488699180d48461f285d498db31b425f8c74a1770bb485d90b6a41f0e1438f520d8176112c15287c30ccd482e85d838ea41315ac90051b189b6115c35e91b0a40f1d04833519b8e72466a902c6990f31480e3aa91f8a4031d5c8fc518f8e5e463a8ffc74b1b0147f616f872f23e1477e17291dea3f7154c28b51f98e760dac3c251f78cf246ba8fac161029547ce3ac8606a3e316f43a7891ca3df0bb41c551ed876e33a249ac6b5126947ae13a838ca3d309bc8d751e7874a1cbc3ce51e5908e24e28f1c7cb0fc1478603f807b0b01477e16f8c5ea0c31cec83051dd85ca0df28edc16702a1476642b86fea3af092c11651d580ee01ec0ed51d382ee0df28e8c2ed065d473e0b1814aa39b01d42c051cb8cae1e628e4c2e10701471e131837ea38b1b0434251c38a02145a8e0c2ed0e3d46fe1318380a37b1eec3cc51bb8d221cac3cc51b9812202c28dbc16f0101466e3aa919aa36b250c8d9c80f035146c620b84aea35f0eac85b51ad8e3e0f541f951ab8e6a24728d4c36b0f05469e43e88a4a33718ac86dc6050c1219a435f90db2336089a8d2c60d0a9e1d9a8d1c6bf0c0946860f68208a33f04941d2851f0f36467645a8942a33707a42f151998f3643e41be519787ca145c2349195913a22ca8b2c58722c945463959150a32715cc31b8780a323093411351518d2245428c7c3a50f3546363969154911b0f9c4468060a3171a8c39e87a8a31322e449445e18c8217821f8c6a507e2419a8c3c26f05794616468884aa2cf1a8c8b35183812a03428c0c737218a111c3c2517f8f7624aa8bec165029545ee0ec908aa2f31c943088768a2ef0ae415d826d045545d60b58130a2e709bc1c451718402249a8b7c7c9108a0b2a4c6c693131945b6860879aa2d71a643cd5169827e1fd43dc51678e7a419a4d6c75700f615c43c489ad0f09459635387a8a2c7025406951618b661e228afc4db08ae12ba168c2d1059e02028aec54f0f11456e2e791598a2e455e45a88eca2ab1a5c3cc514984ca45228a9c3ad211945468608798a2930e7c3cd90f906fd451e07780d6a28b1a9c828512f81f2076a884c60d07fa17c2881c2fd0a35432e1278210a18b1cdc3c150af84ae1932848c8b11199421e087814aa0a71c9c2ad8766a0931f2442282cc9d7315142a1850d029528ae30685ce935b1ce4326498d87ca173a4a3c5550ecd24f612b8650926f03b406b493584be236a258c677096124be1e8841c925b154c3b349278e664512492c98d1359248e023914892431e34843491f8092451a48cc44d212120e61618838922b00f485745e18b8617821ffc74d07fd1ef634d87bc92271c3c75c490b8f22414a484c043225d241612a8a2a920700d488148fd8f224422478c6af219523a61da90c48beb16f42fa437f8f220dfa2e7c5bb0b9d049e01981268be316f42f84203806a080a1f3c03707cd0fa601b83e8815f00c405740ab806202aa056c031015904fe021813e827b010c09e41438086050a0a0c043028104ee021813a825700cc09540bd808202f205fc041017d030e02080c281830104060421d808a087210dc04504350fae01b83ea843f011410f4129806604a2473c7912091100e02384028803011c2004405808e10122f9c5bd0be520be49e882e915f24f445748e3927a239a423c947108d204e4a3881283cf251c0f348b9928e23c2453c947117121664a388588023242c008488992162222412c90b1049206e485881a8fb3242c3ec47e392161f8a44ac90b114d224e48588948f6f24943db4887924a221a411c92510451fe649287f88fdb24943f6487d924a224a430c87d10c1215e43e8856906f21f441b481190fa20421e7c8e3079d22d647188b4913f238c44f480f91c6203a46dc9151209236648a891291ab24bc4964851925e2142458c92f1161231e49788e890f721ec46d488d90f62232455c87b118d22a643d88a8912f21ec44b475391b21d4a442c8d911f921e646c887890ef236443b484591b22112413c8d9104d207646c881c8f9f24dc3e747b5926e1ed2440c9371109200e49b88028a1324d428447d1926a1f42135c93504d51ece49a87b290ff24d446a481f926a207a3a9c9270ea51bfe49186fe9097248437f4849923e1bfa423c9190dfd199e48486669057240c3334509915614221e7c881079d204e43f83ce85d7212c17547d1908e0baa3e7c84905d509ae415826a83cf204c0f340618fa201823e4c7cf00c11f1e3e480608f731f1c03040118f72) (q (ReplayFast.packedGroup 6 0x5ac09a49f5887a03d424084fc93db03d427a494d84a208324a5c7330b9a0c2a4a4c0fb09f5222621d894c80a3010c0288e668f9b1f342b147f3885e16b424d8401234e134a3bdc7c910d24292300c6690ce20ae22efc8931185176618381311cc90fa60f882f68653059c943432182ce14ec18bc4390af9014618b80471d3e0c8429d8ea50c020ca473280511d3641141e886030e8217642ef8ea880a30ca47328601008e3a7c190853b1d4a148c18b80451cfe14544a5805113da1fcc1f485cb066a39e42e683071d523a2c3bd88288fe7012c2d68ea302c603e404090a7048e3a2c029c3071cf1014628a8523000a000c028805305f21cfc09587ef0fe6222445583e70ac611842d585931d4d0ca630080471d3e0c8429d8ea5062e011473f908306520c8c39d87411cf23a2c3018e9b12923aa44a6c24d21d925263b285cd155d180e1e883f68c03011c74f83210a763a9429180451cfe01fc207843b086e10d484d822b1d523a8c74d8e79005216b42e683e90a2a4aec73243e9800a0144029856307d222244614321862e011473f80471d3e428475486031d4a0c8403e807f086a05440a78e9b0052041c1158e650c02145453b8a670aaa075453643218c063a940238e9f008a39fc8508ea90642058c0a74321862e011c74f802b0052041c20e8e650c02177c3a083f71d36145453b8a710eca173474583211cf1177e18b80451cfe20a4745876514ee27e428a83071d3639e42ef83f68c03011c74f80451cfe1804380873b208a1ce49a68e9b1cf214542e68a708c07011c74f80451cfe4284754831702ce10e40a7857d020e1cec822877d0e72399474d8e8b066a39e418385cd13e90c5e0228e7f008e3a7c6ca8d93062e059c29d8439029e00ac968860308390c5e0228e7f062e092c12687891d163a947548765159d0c5e6c98d95008e3a7c0228e7f02c625347458317029e00a4968860304550c5e0228e7f02c6011c74f8d951b26150429f92d103e2052c11581c526a6103c738882903a20f0418b90a71d2239940cf8948929b058c0228e7f008e3a7c6ca8d93129a428c2a092d103a2052a851c14f2146180c968494d82c6011473f80471d3e36546c9894d045600a40f8853f029d253675280451cfe011c74f804b1b2a364c2ff860326a63aa49688765029e253420780808a7f14fc2a0871ea6af092c1155355820e05840a753538bfe180c3c0535183d208227d1c29f1f454d3e12482570c114d36106833504a6181a9a5c2f304e60e229a4c60b2322181279ec5e904a6419a75ecf3d1c56067475e534782da04b2973c72525cd4d1607980fb09210fb635084e907da12429a1c0eb23054d06025804903954cfe373933d878a1e2299dd08b0102191c3c4533987ca4c1a99bc75921754cd635b86310dbd48763f18806875f0ebc90e533392521daa374d10b0dcf1ba433486e6a6631a8427586de87ff16f41ff532f8e6e1eaa996c16302994cae3cc917f0ecd4ca616f8751108d4c9e2f8876707fa153c2a15325882e48a498d854d0c16448c12693238052089a990c3fd097612ba0b2c16502a14c7e45c8938a63b250446c86caa637105c3ac8542a633185c3b35317811e0e32855c5c521554c5697285d0a6274b943b3484f909e24aa289c85111aa247418685130ed54c463ac8604a61f18a435b86dea61b23fc416530b91b62122984cdbb119d4c1e2e78469260b227c476505f87f6110482f530384a60842980c44107f54bfe16f8846a5fb0d442a78784a5f70ec482e52f989961b2a97bc26306f54bd6353921695e7098c57952f389b643c2978c71106594bbe345879ea5db1c441c752eb91c6243a974c6170ba24b943b452e78c2e173a972c8e31255245e41b8916a5c70e7c3cf52e18c1e173a96fc68b0f314b7639783990f3542ee3ca90baa5b71cb43cc48619bd6086447c8861069d4b6627984fd01de12e2089c11102264b5e3bc87730e3d05160148023028a499296ac10d25754b4e0a792d18226044438f52cf811a03a405852cd88024b2e44b87e6a593009401684ad086e035420d92c784da089435f82b4a58b00a40e491cea5871454960c0ff0255125e33486770921123e24b866f091d4afe245847b0d094af61798273071d1fc6093835f10d21fc295dc169025d20a60b2824b06e508762f7821d080a225c41450a987ee0fcc35290a8a57300c407287b8a56f175c23f83f4a56b19c43418492a56700a4012819aa56305bc075906ca55f22041f585cb04214ab634e864ea5571d042f444b7912e1ffa258c4b1096d4aa603d857ea54f03ec27e52a580ea15fa951c0f509f54a8609d800d04354a7e334867709254a762988f34a53705c42bf529980fe01dc27d5297a4be04bc2c0873b02192436345890ca52b1cfc3d8447788ee12143425293895a03524c0c1bf13014a4687e8848a51f176c1fb4115822a1c7a946c0ff02514a2e123822680bb017402d805f040620743f887db2513049c00380aaa50f14ec0a752858a4615e2941c109025d4a0604780b2a4ff020c05f80ad24fb1f543ef527b824e493c09e5279811a03a40695073a12a49942a1814920e549de127820c921b24343cc524da1be4932836c03f20d949d62ed83faa4e7211c494527185ca2482937cdad0b9d49b604480be8c4f1f244428626a4d714142808d32a4d3) (ReplayFast.packedGroup 6 0x518c95e515b84ca1acc3c8915aa8d3097c7b754678c2237aaa32c7330c2e515aa31c02500520652a30c6af1a794c36161825f261a0a3a715c0a9074238aa98bc0b501224c5aa2fc3a304be0b0c82c945d9ede516e41b8944a21f13bc88754598c1e37aa97bc2e1072a4bdaa2bc3570e961da2906c6b524194e662de9398a49b1714926520b8f2a482a446c42111194fb60ab93ec8fe3056c3f8421d884e08721ecc04f07b150f603a9282a873057ca1c5425885e5092a11c4332845470e39691c2a70f06c49c3538981124e220a2c06f028947d608391f490c31d3c43049ad80fa26b241cc6af1071245612389148baf10f42eb485b8096216a9bfc15b26fd4f7607093dca6fb038c9be538b81c24e2a9c0c159270149fe06e927ea563096495852c981d64b22961c1592585464e3aa9192a2f31d1c8bc48138b7e204a0f3c5c103cd0f3e2df83cea85b10eca16447f888a11fa95bc445256d17e621d85f8a74b05c49d2538f88824e3a9e7c24d279d0fb622c83eca5cf1a2497343ff8d620ffa987c69d261d301e127820a959f1a2c603490982aa2422474c79111d10b2e06f82cb10832b3c42040e981d250f2a2ac1692505014602080508c0710d4301528781d24a1a84cc437213113c633684f0a17b07a485e50b9886a42e2856c03d2159514e36080cf05795076178941ca8a321cc46885849b2305746c8544fa1fe25143ce544d8c7a0fc2a25c4830dc951262238580833309540cc5447849e0822a22c4450dba510e12b8652a7cf0fcc9f383f6a88310bc07387b8a87f03d405b47b18d4e1ec2a1ec08d24f250ee36080d08bbf14942d6943b0bbe158aa1dc52509361002a1cc76506c550de03f807d044e00a40a75435808605643e554338412481c10554318e72178aa17c27105620262a16c5ff083550ae33784b4a85315ac2a254278d8212ca93ac44124e950962d684a109a5508e122815f0f954f469e8812ea84303cc8a6504da09a134a2fdc0250bf64e42844c6790d0612e22ebc03f01ea1204040802107e911fe23f85d707f5027612b90888137027404d8684a83f03e427e45f98bf212ac20d541d85de00ba945c1e92515506e07784f4a8331ae422b94178d421a12558c697089a11a242dc16315610d3e172834f10b60dea8e0c7952381505635084571b7a0aa615480ed123d504e2258468a8231cdc8b2540fa31e0b7c8f2540d8e0e1c3c3c249138a8a1d5c4898542a7ab4f545cb8b910b422e6a9ead3d51a3616946a253d58b4e168c68e5387a70e040c9ea52a58fba1fd405f800702750aee03c92a485670aec33c82b2a81716f435588fea8130bb41d59060a80f25046dd85d4a80b171c2e183f6a807058c84352e18d124b82a00c0eb22c54ffe169910686fb0e5c1be53fd81e245329fdc6a104ae1b74836848ca7f31a2c96e53f78162123a9fac70f0e0e1e029f9c18d10021fa29b1c0ff26c54eae21483cb09364eaa946c15525194fc687788c30acd4fbe1f993c507a612ba9f6c36126de04ea08ac11702294fae04180dd01594fa617c90eca7cf1a942f153e587964efa9f1c1df04354f8601b842921dd4f7e21c8080a7bb02249c5477d8eee1df408653db880a225c03051e3a3c649b29ecc5b327af05c42c053d5a0ca04ea9e9c17127094f4601180b0a79f17fc11553c1833a4f029e6c44107ed4f2e21d841ca79303c424380b2a78f03c405853c587a210d41f953c3887e15e29e0c08501594efe2118400a77b096404053bb82ae091409d93b986c64dbe43487fca6c705549b79362a76f19bc25c53b581ba119c250927ea767020c06e80bea76318ec34e86e0a75f10e420c53ad821e053a9d5c53108014ea6129909ea74f41949c3498b9316261c04053a5888616dc2bf53a382124dca9d0c013003602029cfc10d025d4e76211849b09a54e6e1e983f4a733246c47985f6911b011c1e5888ca72f139452c53958d7a181a9c9c31d10854e4604880930d094e3e2ed83f4a51f1104947538d853e02f29a8c24726a14e2e24e80bea71306c414d80bca70f06c4936535f80664d7a9c2c03901e202029c1c7230f350abe34e8dd085530aa41578684a70314ac09e537f82020c1c093537d850602ba9b0c07b00fa17fc3284293846e4d82144c2890cb20a4a9bdc04526f31f24434835ea47f00d40ac8043086648fa6c8c1291b22158a9bbc33f06bd4dd601380d4a6e705b4097507b80f241ea9b8c25904a2178a9b7d24f02514db627d84f526d71a8424a508981f642229b4c037085643ba6e7c43d08fa0fca6dac08901790c8e19189f89b371cfc39e820c9b3336646da8dcf0612366a9b3c30502b6049a9b2c15526c703fc09d5361867a0d7a686c60f1a194d7e87787ef02514d76074808d01a14d6e877876510ce0d929acc085015549de2e185c924ed4d4e0b685809b3f0584083812e9b334d4c6cf83031b314d4e18283071b6d1fce1e587f2a69b03bc046848301654a263e587c70fae1fac9445287811a03528d3c7fb0279456e46d8871070143b60b48134a147069c752c80f10e53a6e09e8da50ac51fce29287f29b2b04240994d9381ba43ba567c7dd017925362e185c912992abe27c884c94ef008c05947198e1a1c642a34a71870229b6332858494cf170c2e482530419257e34983e522b5221644287c892bb25744af808093f3)))) (q (q (ReplayFast.packedGroup 6 0x332aadec6b909ba55ac301848c955f0b84131820107022abc18855bb81520f9434a8dbb113a20cc4c684731e8a1834a37c4bb28dd56e616990e89d4b3a940d5511d8e921c9c2808553108e4472adbc2c30d990bee2e882fb0ed156d606786c111c21a0c15c55b38d3e1ebaad8c4f911c9431e86394bcab5f18a437055ad8d6a112c47f48fd873a23f48b5551f889e547aad5c503024a1c9c170817f072e212c2c286650cc2375c1c055a985a60acaad3c69d20cd569649f88b10a35469691491a52635568e3089222ab4305fc5a651cb91961eec8e5948eab3f47842a3477b84821dea425c2e10e4e233446988d11162214487f851b061a0e043b18663109556761cf879cab370e748b5544f8732513a90ac4f924295226a44955d0101456e2de915aab3303ac069559784920b6a567cacf0f3131ce6398c68ab2b403480887651fd9564e39e85e2ab2322d441a558f815238e2639cc95098231caac6c69f0f5143ee13190fa91fb43e447e558b887a12ba0b0c03d00760cca0a6c1610299562620b87590d7a4d22ac3d08f1aa556163149228ab07033c159558187ca531aabfcf05207e1454815557d8d72137437155398f22415ca9c556b89ba550cab5557b973a355c2d28d20aaf3163480f544fa89e242a870c6bb21c155de80690050a2a3ba2abac08301ba02baab9c43f0b0155c621d8544a82b505447b556f824a3ba2289c513127d55b674881bf1e4d51fe26e947eaa7354e448d556b8d421374a5d556989ba559e22b8490aacb10f41fd5563830a52da08ac09b0229105620a9348a9b7512422394daa5ff1d2c97f55618e9249cc4965413887e0fea483c9072825557e39e86a30bd1557601f803d0bd1556e1ee9552aab31c9c1f2915929c5555e075891eaaab183491455539162145aaa8c74b194d553e2de86b1089e236aaa6cd1329c22d5a90dc5bd2435552e2a99549925a54b6a968516aa8f22c4396878d0b7626341f2891d0ebe145aaa2c8571289550e96784b2aa83013c84a853f0231531e49c88c9296e140c49f88b112822274a63923692430b943968920aa7f10cc9f85221a4420e02a9ec17f0b0954ee396878d0a025312a9cc6630df60dea490c501124154de0c28177168d54d639c9482aa6710c43e5553187ca504aa97c12513fd54b630683dd20cd54ae21884d2a95f136ca57552987fa183c3a785f0aa4f1d54302552582b6146aa91c54f0a35548630686a52861547e35a88da92431d44490551d82fe52f2a8dc7670a224b9aa73c4f91192140c0bf94e6aa330134027860aaa2f086c41287fa9c6f1aac71b52718e9649c2a8ac8030315544e226846eaa231aac30987470be5543e32e846eaa1b0404093550b806600dc28f55098c261d1c3b455078d4a1792a62c5bd29894c2e3a6930aaa0b04340995503916a2152a80d1570ba953fe398868d29662632362c3e50e6216ec226868d1b76227446d898d0d8a11a2a7ec11b0a3553ee34a85cea9f31d1c2f854f79e8a2d62a7ad305246d52162dd9484a9e722c428f54f18a2e53be45a884aa9db16f435888da922b245419554eb82fe538443a837ea9d32324a5b43ef805a0fbca41492d8e4e24b2a73c5850cca0dfa7a6c7271e9947ee28091faa9871c9ca6154e58cca0e02a71c3e525cd53860bf94b694e3232427c8a70a9bf1b04257492d8e9224b248bc9170d9d045608a819aa9bb01f4a6dc07b0ca5536634782010c2e4ba42e886f72109383676694ad1c1948cea5b92330355535e34486170d95535643c87fca9a7130436552eb8d5a185c34483e509824b9c97586caa9a3203c41a54cf91921612a66c86f29971614330891ca99305fc5cd54c7833a147aa62c74d1239530e2de874720b553063c888cd11a6247487f86630705144e3938512a97f10fc1f954bd8a06113c2c24ecf889a3b3aa5dc4570925488637d88daa1cb1d2c9104f4581521a6c1474ecfa18e52da719cecf1e8a06747194f478d36236a491c49b124505ae0b592829da71ab48724e378c261b32102c741040912267698f47033a38da23cc47909121a12a5cc08f09214c2639883e5261252de28194b4a5d31a2497454b5889a1612a59d2eb0d9952c642388e4a6134c242ea54af88ae2382a56c0f3016d0fe6334867709190f4e1e983f8a95710fc1fb52f38d4e4bcaa54c6af0d99529e31594a58eaa181a102c6a520ce08142f154a3a90652241f950d5804e4352a50c3d307e5527e03088a909a5527639c862b2336178c2f3843507a21a941f9549b96ae2cfc7a6c7490aa61daa71dcedf1e9a067471d549982da04c220ac04f082a00baa4bc0f5229952563078d7ea2c70ad415986c122c5524e3098d72a9232d5c8478d12a91f140c2c25225a44a327aa46d0b522461532a45c2f328c60e42a44d48300fe110410485e2a90f1a3c14754859256416e3c7850312350816102905aa90717a479e8208a9031a8435c84571b7a12bc96786030921238636088e0a8ff115c3508dbd259e124a333c44d0cce236c87f88cf123141be39f82ed20dd51f604780b48f63161c3d8485f84ca0b9410c834d054220f442f547b9f360a1c72352f18e024bc2a3cccb5076e2e52a3bc60d0d9951d613790b6a8e70314258414d820e053267bcb3b19ee02a45fc54718c1a51be15f86e6a8db1a4439585d0a1f71e6c87c90faa8d7) (ReplayFast.packedGroup 6 0x57b4939963514da05fc1da952d187558d63538793160a57445a987590b2e58d459b55ed8e960b946208b552bbb0ed453651218ab6140c39387912bda05fcafb892b20a654b48908ba324e62e7a890d645224154b6281952d119a161439e86612c7144866ba86131ae6577489056458c2e18446bd95dd0b2e349aaf6c55b0a061c9c5aa8af124e62d4439e96390b7a2d4c2cb95dd166d332e66596428cb7360c5ac8d1502fe1134a7088cf119a234c48e90ff0cb657b2b21c74b0e4e140c1c182e51b5f07546d756418d46485a6d7c5030f220dd40cb8af1171a05fca708daf230954e63c88b512b56326a665cccb076a1d2c3938503070654e45d38d8316b2588e622879102fe52bc69586ad089e547446788d321fe57b69108c14aa731d2c393850307060b943c886a70b0e485c6f8918b20b6211c495884d2a7257f4a2b8b550c2e2d42a9cc1d516f5332e28187270e960b943c88a6d16b22d54b2096230e7a1a8c846921707262c5ca9c8357125657b43b48b530c1a332ab20c587203d36860bf85030f22567449f89391b422472b1fc86f070145fe8bf9052ac7b46ec98f9466aba31d2c30995d12c77462482947c38f860a92a96c6a30e7a156c39388b111aa54b2b1cc55b0a061c9c82d962ea4cf1d2c1ab839924ce1daa903d2070b7616f46bc8d7f2b0a58ce2cb8d2aa40f1d2c39385030ab60b943c8905b108e24acb1990531afe18446bc869d240d58de3b5835719450e0e1db8382ac6b105c35e90ab2b1207bc30556338e9624a4829860d0b2e48a469554858e960b94a4286a5240d44561729114a40f140c393874b05ca1e4482d8847125622b43b3876b0a2e18341ab83dd240e328ab18c79922aa1a2c68854858e4e360c6bc9485263158be423892b115a54b6a969052ac5b326c2e08c6eac5718343098ccb1ac14be6393962b20a624c449588d920b616ec32a865b1aea4be4685562b8a06156c30696291aea184c2cb8d732452348ab14c7270c2e17046885627993e326c939c5bb24e64c6293dc0ff24f55896132837aabdb1c9caf64ed38d1a3b4aa6bc6ad098a535ab11cb512bd22cc2b05c7592c150fd61e883f4ac4318348294e9b82b23a6a1bec17f06f9587e33b8494ac3b1cfc82e561b8e52515a915d22b20a958663c882630d1e236a536c17f14d94c663929318ac2f132c631561587362c4a536c7910e4e140c5364bc38e4a1a4c2e84affac2a2f0c1cb8afeac2b0e541cd8b14ac0713acb0156138d060adab08c69f2265583e37c8584ac1b05fca5a560b882e1532875c6b921d5582634f8d8aa99705fca6555fd8e4e0b94afe56078cde19dc37051b3a36621cab02c07700ea0dcab01c6a12b71580636686cb28821d9aa78c4eb0dcd4a462de92911bd5526e31987590d6e103c30245c18b760f94a7842e78b820b9c42354658e4e1d7458b835729354b96a7192e528c9552e393954aabff05e4a5b55e98e4e16ecaf4531191aa1c9c2dd93109073184c10c8838ab7b115cade54cd873e49c2835c3b10e7e485c835905c94db5304a668a6cabeb046c195551b8e4e57d2988d51b123946660bb9198a1b7097c161828c99bf1afc9884ccb8eb2436a590cb211996337aafec3572b9f04941cb830ca82b1ae4a0a438385ca1e3c0c295cf299a0e0aafdc86b06f543ee1ce90faab5f1adcad751e59bda4792989c72707ca4c4aaf7c85106150d161a28cbaab430e9c8074da18cc22324a474345abde325c16f83572b420d141d68727180a2d34aeb8125074236841868d9d109a4bfc2818d56abef232c28185850cc2416aaf7d5a120de0d126ecc69b1d9d0d166ab85030f1e1d2cad087271ae257dc2c68b4d2bde0eac602934b074e48ec7ff8dd9127e247419b83451fd63ed41b38226abf316ec8f291baabef56848f495eeabeb0d5c16f83a5248557ce20883daabe305bc0ed55ef8e4e35c45a68c9706ae0b7c8f38125074a4926924893eabd716042a455a1ab4232eaaa4c5530e4e5522ad0d5a11ada355c67185030e961e443938b4d02fe57ac330865b0b0a233c46990ff24423012af5c50305ca1e44af555eda98624aca8450dba0ce4f1486d55eb923a21bc4668503169a05fc2c2866511ce0e6c60255e9a962538aaf3c1252b7d217630886952b7d0d3610c886f10ba0d32ad0d5a10d3e485c67187911976325c3a58d572b562d32af2c0290325575609288472ba95786309874b11ea2354a88833d0ed14efe44793beabbb033caee55a199c632ec393874b1ae2355caf0850305ca1e4449f8939123a232433095a1291d578e34e86291b155786ace8b4cabbf07d414850eb89ba43aaaeec6c12452105c83c90890962115c15c844505a64a9a604c147289123a64748c091bd5576e6c595d9856609348bb5333a5fe4cca8ded1bd125556be34e95ae94db05fc1c1ca6d0705546e39386172a35566e131839d2b3643e41bd53138c2e4c4c97355d79b2a04cc17a838aabab21341864f4788963d1aae9c24d0459574610c9510ab9f0edc17281852981573630985f0ab9722d428d55c985a623da425c17f0a061e3c092884aa9031374a4052218736098c3479220aac31c9c2809560ab8f17143248df6ab8b1a2416192231bde3dbaaa5c5012a95570e1708310aa93211c45689292a9157061079062ab7f080491188eb91d60c42665cbdd211e)) (q (ReplayFast.packedGroup 6 0x47619095dd07061b0c393874b05ca1e444998da10b6257e49338629127e24e445888d5123a47c427c82e72a16146c28b876b0ece198c2df83dd085a0d64306862311f6212c34e90670e822c5c500811c90972d4455b811d873e04741c0817d0f6518a68aa959d166116c66d0893307061c9c3a582e50f2236bc2d88b591a2a29b442785c10cc616f46518d791afe1d0434e86290bc6419c60a81f507ba0e6c82a95910a2d16c66d0893307060c843a5875d0d3e485c82d85bb0b7a37b46f8854b0b624484846930f0726358464e8d0f16a6212ca705121aa72357a82dc3830d3e485c6d0893306421c9c3a582e50f22246c42395611256213430694652bfa530cac2962c9b5f0c8459f8d51109e1a7caf44da187060c84393874b05ca1e442a98b3f1b423544afc959d073e352449f927123e20ed46a595e3186536861c183210aa62cfc3a587910d3e485c64495ab1a89337e8ca847094db0e0c393874b0f22154c17289331a2a17046bc869d1236552449587412c6d24ce1c183210e4e1d2c3ae82e50f221a845368daf1266499c66f854b20b61c9cafc8b1716a21d04aa485bd0caa2d4c96d8629127e556c8334cdf8e4e24cc3a582e50706580c8908da119bd44861728b05076a566c5814933926636bc8908345299b16546b353138b8a1adc37191e5a722453a890c3832242359a499cdaf14da0e0c35083210e4e1d2c3ae82e50f22485c8f283450a9637b448d892b28ca165449951e587061a8490b83210e4e1d2c17287912c0643442c383931be2247448d884710de24ac426911528ca57f460e4daf94da0e0c35083210e4e1d2c3ae82e50f222cfc4278c891b5e152c90b8d5120b74794ace4daf8d42580c90b8c331aa20ed4a664a6d87060c843a582e50ab6154c1a28b3f2c0630cc1da8a6d1a890e0e19095dd0705237e353905a87071c9c3a582e50f220e0c48e88df127e36ba1c1c383068a156c3ae83210a9637b246fd52d07060d142ad87270e960b943c8891d1236211cab08831125622b4306876b0a2e0d5c1ee88df1b06328c9398d7926261a943a095de91bf0e0c1a2855b0e4e1d2c3c882e5123a237ca9695612a9658a4af6873d0d46577aaf6cd0b1aea132c2d7554b85ca1c9c3c8874b108e22b448d892b2a5a0e0c1a286a72bda1cf4aa555ed8ab61c9c3a582e50f2257b493985951abd57b62ca8d62aa5b0e0c1a2855b0eba0c842a587270e960b943c88d4d167e54b46a891e51b5d54b63c887270ab649cc6a4952d1a89577e2ad8727123658baa96c6a30f2205fca9653139b062d6468a8d7919461a343a08c150bce098c054839b2bbd4bee39f92fa9b5f1e64ace868b16a9196e02380430a650e0e19087270e960b943c895dd07061e5c32d96310b2224fc6f8891c8cb71c9c3a583212bba1e4417295f91b5e35145a38d5f0aa6567442786a5127e32443a088b111aa552a1c1c3212bba1c9c3a582e50f220e0c989865b1acd4c4e190874b2c8635146b18d03168e154c989884f1abe590464855e9a42e32221c1c3212bba1c9c3a582e52bd2359c6c18b59070629b45d383b52c4557a619095dd0e4e1d2c17287910b0e1a9c8c5905b1be2246c423892b109a5194afe8c890aa6589aaeec5030a023512a42d4852375564e351955c8bcb18a42f255858d3e485c5e38263211a0e4c6c59593183a07d488a94d98f8a4152a61c69f242e31baa42c61122fd46661cf83b72331515e3d99600a39b01e48e65295819e41e282dc3b12529241e2258906999743e488a432199962d1c393874b0642337c1a2855b1266359c1cf959d128224fc49c8943113a235427c857720a644548e9860d186e2e6c16986bb0b5e12ec371866f0d4230044708d0320ea347266fc7271266359c1cf948492671c9c34f921719220e5cafe884d10ae13e4499911528ae30dc30696088643332c5a387270e961d746b1905b1ace0e7cace893f1272235427c9115186e530c1a2858d0ab6414c81f901f0ed61834309833f1ac23cdc1908cdea987332c5a3905b1ace0e7c3939485ab3a24e427c91d303aa2e6a8e9c2e5076e474a82dd05b19962d1c1a2855b109e4be68358c90909f1c9c3a583572bfa213c3b552eb8d5a131436552e58d561b2a82dcccb1ac62d1c393874b0eba0b943c8905b1a064be43518d5f180257a497293130c2e4bac1cd84ff1922153c68e83b120224c6c32452f999961c9c82d8d03168e485c64895fd25ca215c6af89330e7a58aca2b505b8d4e161c868921723160e4c6488d5f18020d5ca6c4ccb8e4e1d2c17287910a06332cafc8da107062d445788daf0d3a07541a2905b0e8258e42de8b532b0a481e2cb8b369b5f0b943a587271b42140c1c18af10f221e5c5aa868b0f3224fc48e81d50b1a37c2665cccb1b5e0d14903869f0e4e1d2c1728791242e416c536817f2b560ed4afb8c1d125658846c5505b8ab61c9c3a58b1706ae1dac495905b2986165c2dd8b53166e56145a84daf8e961c9c281838319960b948908daea30b0ed460e51218e960b94b0186a122422d64aee8c44a243140c393874b05ca1e442c390d1242e37c41c9891d10de445458295ab1839332e28187270e960b943c88ccb068a44842c592f923162d6468a94e11be24612890cccb068a156c890858d1be25212890c3450ab61d2c393850307060b943c886a72242) (q (ReplayFast.packedGroup 6 0x53de2268d66a3f70e4ca7b4de587ca3794b398d2b245247ec6a8567384be1a4c2dd844b2b5a2264b38d0f516b154c655c873f20fa185c6c184eb1a2a1a4c2718d2b09761d0438090fb0c0635042dd96712a6222646f29673188a097cad656738e7e350483e8cc5023a47a46774de587ca3792b38c73f182943ee30886171b0635fc35b90faa803071ca00566f8b3e34728e1ccf920fa470c666811d1955470e39f8d1523861cfc5f78b310b220e9c1d58ffea38733e4b378ab914aa340c5288b8d237624e4464967102ea063c0c8948f297a112467891c3005e09cc8d756718e1258d2b37d66f23d230aab37c3bb1955430e86188e0a3871af43a087070e02104c1ed93010c0946762a983e5231a46748e1566d8d2602a4ac2566bacc20d7ab34d4e32ccf36b48c654d38c2e534ab32c6b9095d598e14880e30515598630f823d28d957deafb892aacbb0ce448e564b8ab60d12b17c93f23752f4e1cd8bd2abef1eec8dd51cba3d22c125b6cb8923d22db283ed64b0e7634fc55c869125b6472c39d962f1a261a8483e85ab0e7e59741ee8d650b2e34a426e84572bed495e2a89256acbf098c473565d8e761c8483e964b128236ec55c86910b9e18348e5962f1a2643ac69485971ac9596e1dc837eac5f1cec69f8ab920fa592c390964d1ac941f639d8c130e762d5cb25873b2c5e344c1d3907cac5f1cec609873b1ade472cb018c4304be59646948d3f1572592c348878d0b7658bc4a0951f1ac959663a09480acaf16442dc5655850e4012442c6651109531e1f28691246e531c3cd81a1034652dc8489648aca7097c480507d9572592c348873b1a7e1c843cd8941113a472c1f28c132b7602a483e5651857e0ae2b27c599172559368dd893f1162250444e850307ca2ac42d68516a9eb0f9434994f4ac971cec39f8d84ac93140c1f2851eaa9b1c1c380854ca9eb12fc48353bf87ca53d4908481b9036219a1ffc60f07fd472eaa6873b0e7e34fc6c28ba51aca472c68996492181472e39d93bf19da47a46218721157234fc39f8d852a9a2e946b285991ade36046618b5702f246ec8e5893911e62324a2c94bd1afa34a48d885a31a9d59260bc8b56a77f1cec39f8d85277e1cec6c0954d0e762e9439d872115721cfc6c286890f3624e427c8cc323a62d5ab23c98d1b5a1e6a972c60f25c9590e2a88fe0ac631e342dd951f128246eaaa6c73b0e7e361455c873b1aca360469f91bb128224e4464963119da553439d8d651b0234fc55c91bb128258c467689391192590c694951d16ad590e39d8d651b0234fc55c91bb128258c4676850319862ae48dd893f0f1a1cec390870705ca57e48f887511afa353c8d88c08ac6343f439d8ad1159a2ae4348878d0b761c2438091e907560e249a5838b1886097433c8275031e330ca8f802f28b234a46be8413269158be5ab923b18254efe1cf8b5695731cec3a08d7715721d0469c51a58e421c1c8d253258d164b6a604d22926363024b0552058d7a4c92860d4b72182463255ccab92c621d04380920519ca46bc33c8b9f07564d2c9df8d5ea40b1d048fbc3752c592ae63a0962d23ee1d04b16962f0e8258c43908c0b240a24e4464874115722ad4384870123d20eac8d7934b071609d49a48175031e357ca5e802f0826348a9dfd1e92692168c6a485a5082e348a8dec6b30e8e16f4281878d0d16184c98f932b0f3224348de8045042e157c4a0893f052e43f446c951f11b622c446a85f10d96114ca8593bf2c0158e601980370a4158c6b1c83ab2c620a54b1787412696590c1178cbd181608647db83a716a15916208854cac871d046b956398e8258b2b1bcd9f065558d61d5838aac631d0461d874123d258b2995c7470d16184c995531f8d16544498f8798ac5f1d0439f8d78ac5b32f408e8ce4ac571ab43578c2cac5301f403d864d0f11589e31d86e6910b09f42384625910a1892b11c4af2c4310e420e55fd84da0ad23c3c7570f0d4ef622293bca9e753cc46655f78b1a1232af7c171010210e422184b0abdb1eec3cf55e98d7a1c0438186072156578e12481ef054e089a8dec7270d1646f449652a18ff2208c95055cb810602f2ae3c461278905460a8814b0eae4b42ad5c7370f51568e7f08ed70a2a3f62acec2f50721566e29c84b0ab230afc1445585931a0f94a7a508181521a6c84055698a063372ab0d5cb10a9556e2cb8c76aa9702d4a3e8275071d177e21285deaa930044403818aaa731a8491c871b220a4382a96d05907460804af7893ea38b09bc8e2550faa1e1b2aa61d46d1b5a46eaa45c17f035129b63508a6ca8cb113446d54398d2a568aa12c5c32b8d43863ca90e087df1a941f7540f84e6522a9fdc0e128494e261229438a6f7037c9c4414580ce0512908c73124214c3e3509568931b1cc44c652238d2a488a958c049256149c634f9216a4cf427c040804909614656397940ea24300d49bd484b86ce212a87dc60d0c2218146bf50858c1a18443028d7aa0b71a549118201210937c635086e09b5f18446ba4da1872e0e6c5e3434d85ca0d3488a4af3876e2dba55bc26515e511662758493091e4a7c22c93cd266129b627586e492672334469891d21fe198c1c048fb8d421b7c9fd86e4909f1374257484b84a60caa314c69921f5188e1ca8c148b63163481f4383857e3d12190c73f22c9) (ReplayFast.packedGroup 6 0x65486b94b8820b09f483e8721020a1da22bbc73f0aed24561a287d1174e16646b347d1ac960d1434892db128224fc6dd88b111aa51b4829877103ea1bd41a895f50a35187e2cc8344864f1cfc193857781162e9c38287032832131e69583798b4a359a19dc5a5174d0cde1d58196864f41f41938cb9023a0eac66e43278e421e3455c907d04fa022c3488393228625046dd85cf0e0a1c0ca0c8379127e23543b385112bf21da428a832706760cdc779433b867632ba1bcd07d01161d2c6578cb9067716945c142d59a4a35842d28ba0812319e43508091229e512a045cab904fa0b54348907d03aa0d1496d89411b7651b4390964b127e23543b888b10ece1bd428d815b0e96173c1f1823d2c7226344a1857701161d0417c835f10ce0cec657948119550cee50b90ef098e16ba16ad07d03aa592c1a2808b04fa2ae43a0873f0e42359c281895f1a2a1a842c695bd2c65051eb33898c811709f483e8ab90e7e022c16a8cc10e96414c0ea83448117051c55c95f71572051cb178ab9028e022c8dd41058e9632e2045c721157209f40a38691118e17440fa907d25ce0f7c01b88f50676187cb34878d0b761c1c38089411272236446489150ece4c443b4854f0abe078c1a896610a8e041408e82e9067254441bc8ce7199a28fc8d88cd119ba1ab422794bd2c02236c04587b286f30eacb1b41058c3e0cec55c907d028e59a4348878d04fa16ec17c8721142e32ac65c8105195e46c4a578cbf237a309a082c7670abe2364356844f297a580446d810506f21f4248ac94111b21e343a3874b197e32ac8d88caf19721ab422786cd11b609e45ea461f86762ae40a3869104fa41f439d87210e0e0d14b2592db128224fc99588d911aa4bac98c874b197e3024657433b9572051c348833b04fa41f465b874b03aa0d148bf92da85ab24ac3dd82d4828f41f439f931315721cfc6c186890676354413e81471222187a0a3cab90d1209f483e873f0e421c2446388d50ba207d4662874b26321da4b2583510756051c195928307150cee13e907d15721cfc4968931125623643dd82d50d120cec662811d19de187e30f91e91889187e35786cd0586305219dcab920fa09f4afb892c85ab46ec6c1427da0fa2ae430b833b0e420be46f282d51a2218446bd8d3d04fa358a19dc72105f22ae483e8de506760b547a691c304fa29ec22687010d6e183430295191b861a443c685bb2376250430f85a11a5a103c2d28b950b2e34d40a396550446074c040461f95720b54390907d1bca0cec7a691c305f209f43068d17245234b42ca85a31a6a18760ea8b9484fb1a443c6861f0c3a18342dd850307ca46348ce90c1128224fcac08dbb113a22c49089547156248dcb2485172a160414072808502ba24540938a870fde48a43ec8a610156127c13e8f469e9b187c308861d05f2343c5608abd1a7624561f285030d2246348608941127e56046dd889d1162551c55892372c92145c08280e502ba446a19dcab920fa18446b0907d1a660cec66e88bb823a32e219dcd3305aa470c6f2860d20fa2ae419d9229233a351219dc33b1bca0b548e18ab90e0218346e182130d221e342dd91e91972075461b8d1d17360eec906825f18011b8e08e8cae86770b543a087010d6e183430286031b862ae439f8593205617348568fa085ab2ae46f2869120fa1844306833b05aa34cc6b086b7122a4b6a16ac33b0d422ae483e86110c1a1d043808f4d1a761adc3028603117613ac37182d51a2e115c29942d586761a843068ab920fa18447a68d3b0d6e22ec27586e31bca46ec4a085a11a5a0b542d28b94a10b1a0c2464f4d86762ae46f2907d0c223d3435c86b70d76349461f86912c62097c6064f4d9bca0cec55c907d0c1a46ec48ac9430aee3d3245dc33b122a47ec45d4f4d8d424cc436f83452c9612ec2d748bb957241f43088cbe8a674d14b39433b957241f430b8d3d2a622ae483e86171a7a37946b187090676349c29994bd02ea46ec4a0844f0d221e342dd9239181e24d46204533957245446f2433ba0fa2ae430b87010c2235ec35e908507fa18349148d4d0e9234f42a98de51ac6140c3c68721237657e449f88bb11aa14cc7a6833b198159e62ca8d4c922b2ae483e86110c1a245469d8d350b2a34b491495e98b2e345a48ad07d0e962ae46f286910c22183439087090e020d14b258503023a4b6c4a0893f106622c446a85170a361dac2cb83dd0b9a046c1a895e91a4a33446e183ab122957a635087050e061ae426e9419261e1b8c12e80a1057e57a41468c0ca3f71d04380860d0d6e1814301907d0e0632d41a2859723f632ba863c44f218d59de2d28d26aceb05fc5aa56738e0a1c0c2489671a72202c216aca7b0e0218346e182490d6e54643028ab91bca1a443c685bb2452103c68b844f028e020416a9654828f1c1c380856d028e151ab2acbfb126a30baa98ccc1023a33a2a7bccd7023a32da989ccef023a33128fdc6a109ba4c4c9874de5a0fa1cfc6a08de5068a2ae43088d7f0c1a359cb1990fba45216546a84de58e021cfc83e8ab90c2e360c3068d412a621b9c15f8c150e8243ec301872105a6311430b8d830c2235fc35b860d266234543498de511da227ca7b96709bcb097c30b8d830c2235fc35b860d266234541f2869324223794459889d106647eca7b965508e1))))) (q (q (q (ReplayFast.packedGroup 6 0x16b43b342eb8e92251a13ccab90e421cfc0018d4122aa250444e869104f2544c69942798e7e09f40d2846104f2164c7f190430dba40ea13cd07d04fa2ae4390873f000635048aa89411b762f0c1418bfa834b1cfc0018d411a7a2ae4348827d2376250444e88d9034a133436880e32a1d069655c873f00063504348827d0e4241f469e91bb128236ec2e783e114fa24fc46a88d9034a345c13c86ab1a76060469687490ed2598453c82eb0f9221a4a308c2f157241f439f80031a8246ec4a08dbb127e235413e87210e921da4b3082eb0f1a0be48f4835f19aa0b9493595f884f3000c55c907d0e7e350434888d9034a345c13e87211b76173c1f08bc321fa1e3453e8a790b760be436686cb01ce08ec23188db04f2205440b888f0f8e0bac69693e5030253e469d42eb8e92155c3b341a58d5a534a0c1c7bb22a90606001907d234a02463a58cb481171adc9a4400381161cfc0018ba706f21cfc001907d0306154c6a8855f0aba153c0c085ab157202446c1868915a62b5c13e87210e0e1c04695931b0a8635fc1fe87470d5617c447988f521fa238c488893129c6174436686cb22f208f4073949e830706042d580030e7e359c2818f5f01162e9c5698ad70122360c13e907d15720be43908b5902f2556468a83791a5606940c18931125a4c646a88747236235fa0c1c6890b7636ec2e785d107c6060a0d2c5030cba1aac2c28d7f119a46c446a892d1aa1060e46c81790a061b34365823b01ce134c45288a310321f2c3ea82790242236c28d8455116e4df440881a48303000c39f83271acd000e55c91bb012241f4001874b198241f4001874b0dea06042998ab90d2209f439089411b76173c1f1946d006a24fc46a892d1162024404587410e761c040c186a90d5a078c17583452c961dc450b9661067213442288cb689a335842cc8ba088a3105c914860b049a194c26c8447207240cc26893da86731ab46574183a0fa250446c827d15721a440c186cd0d96039c6dd946d0476000c3a586f50e42173c1f18035127e235449c88b10f1a022c2dd82f903c617d43e4881d04f223fc2278cb884f308ec13c81e10405060e83e80030e961bd413e893f11aa22c44a088d91b762ae417c872103c6285c34886cd0d96039ca36823b0b9e0f8c01a81470f962294269855b03061dc20f1c55f2a4a1dc20c1c6910d9a1b2c073946d04761f3c2e74003830214cc55c869104fa1c844a08dbb0b9e0f7c1f1946d006a41f449f88d5125a236449c81470f1a022c2dd82f90ece1da4829964b0abe1444b3095f903c6060c19c890d0d96039c001845109a615dc4528a870f95000e34886cb2cc2000c17487cfa7c2219cb35457789a615dc45291b115821f2a228c7670abe1e3422885f5953216944c444518d96039c01a96010f921ecc40e8451040609e447f457789a629844e343398306060449f88d50aee0ce20c1d07d127e235413e8181125a02440458ba31a9a35ec8d281828aef41f408e827d125a1abc2bb85f5234a53dc30fd1e9186517d667391e9187d15de356962b23d2334219cc09104fa1c840c0907d127e23543b3964b0a6624b466082eb8d5a32bc65b91b1197d060eb3b8d62830314cc55c869104fa1c844a08dbb0b9e0f7ca36803520fa24fc46a8939119243f43c6809101160be43a382d522f21d9c1a285112bf2078c2bb865d0d521aac3588ac91746349c22b84db1ac612bc2c283fd030606140c085f500220ce417545778e421e3455c907d127e235413e89411b761a443a385cf0ece1444afc855f0a9e45e41f1892d11b243f404887070e0217cc2f8833907fa15dc36585431a9915de83e874704fa250487e85f3127e23543908ab91b7645e4b30946d05f24484073890d198114ce55c869104fa1c844a08dbb0b9e0f8ca36893f11aa236487e81470f1a024483e82f91a22470c68787470d56434c8bc876726221b3436583390466157c073912085ab1d1ca42409185aa1e34048808b04fa41f455c82f90e421c1c38091bb128224fc49c8dbb21fa2354464898d28da24b45c691c31a0633ec68785030e8e45e490d87672cc2078c2a7854307fa17c42fa865d0d660ce410d8585104206140c087ce85ab0244045827d15721cfc5d38d15131a23944648d67296e05e45ac410582ee0e02048c27d15721cfc39082d51ace1a4430f873f05aa359c08286830cf21a84045827d20fa2ae439083dd01221f4427585330dc902461ee8b9b1ace1a0c33c8393228624fc46a892d1a8a02441a290530e8e3584b3784dd261e105caa140918d061a84275809085ab041434186a1011609f483e8ab90e4259642bb84eb05aa1c0c1ee8091891a024424842d58e7e0b5469547038d22187e93791ba8aef0d142cb859917210c9e0458ba70c3e41f216ac73f01160cea082c6a1011609f483e8ab90e421c2438387050e061c04a0c83270aee041468e8b912376250449f893921fa2354464892d1a362454a4784490cba1a1435b82d50e8e4c9a48ac175030a0e3c6684105957215dc04583270e1204145cd91bb089e24e4464948f02ea0e3c5c5951d15e104162bb83270e1204141c785a5168e33741cf81771ea9041655c85770d221c8439f907d04fa022c193891509d61a848dd8941127e36ec46a946d0b9e16940fa83dd152e28fc084832b06a2041251fc9e528c6) (ReplayFast.packedGroup 6 0x4c3c33e871b0b8a0e246f18399120633926f1cddb1b13299c6fb93271b120efc53391131bc637266df8dc91bbd460e9878d829bc7170c2e28c3f1882183c61d45d794ce1c3438287810bae4df26c4c6730cfa36226dcc6730cfa1c6c8b98d89877e0ad22ebc5c90b86299c33586730dc20b5c105871b222619f41c487050f561b7c38687811b7237dc8e493111bb60a1c6c4931323060da42eb8de2a6fb36bc6fb53459ad2183c6b65337893242e26d7d1470b8617146c08daf1af54cae348872b280e46ea993c5c50b924d5a989d62d1aed4c462e185c5234a34e2561ca19158608644ee530f8b8617148ce52e7863a27e26f1cdf71bc617346dc51c38e62470a892cd75224a327a8c2d18518c146662e18ca3233233ba96ecd3b043232d26e4c2991b91299e96e836b14ce19f438d85c30cd61c141e090510712376c8c18db8a5bb17142e1864904b212f4339866b078a1b92937ccab19f2344c08e8ccca4d7496c60a8b03073e2f9292dd25b19de0e9c593525b873a0e6c5ac5249906e0a42912d2232b624bda90dca0322422902906c0f323f74e8405851e7937226f451f51c98b8617148d98c0aa22719cc3359112a307363c8c18ca29b1f363c8e3c3a3073a31828e1c6912c8d46fe1268228a36b17142e491b4a37b223c20051b585ae0b4c11451b39826184460651aba0b24b745f24ad19586184456851a59a76184469f519da92a35e28ccd183182a0e546db518d858631128c1cd79040230528bcc5c30b8a45e28bfc3070fe145e664d860f193945561708399061545461708846a1b3093486c51478b8a451a8a7c43f2809451e8a386170c1e35f28a3c5c30b8a524c6bb51258402303a890c2e10e66098c1008f6f227e0c2a88dc611284944363c28447215d43ce8e690d3888613ea1a2c3451add431ea978972a183489469e50bb84be571225ec445097941f65ab8ca1024a34fa7afcca11936184464e4f4d96ae2d443088b529e8f328c5ac81251a813bd633886790dc13a9600181612175379e69e8d3f0c2e34e26f2cb5316ae184c5aa4345868a34d2692cef31dae0a7473246b18b7a1ac4863483b88864432417c82f10752f0e09282011d892b5e334942a958301bc036803b007a01cc4b989ff2222418c53d495d87460e9c4ae4ab988824fba54cd64b0ed52a1e924879a94c31a5c3918613263a455251fc6450c8e02024e3c669276d262626d84b0928f3a8c2529030925b1c8c99549178d72013c024845721e524567288f63033a3bf2481c60f19cd238e21c8443095d222e1d2846291070e948f3886baa8a0c42427c6992ca5208601e93a8903b10e4194853b0056106240ac71129191f466f58ce68f9f049417587c99286203c0d3476787ca3bd23a4c66505211d06250927e8e7f013c9ef473b8b322e92390c2ed2c691bd61cd80a923661b422e0c7310b810df6170837c8da30e6c8e3465fa17215121f1c6b307c518763c785030e6a57522fac0d1230647aa2e7c939119252d22bbc68d0d5e0b0c48b8f448abf0b8409285579d4a0e02299c4f922290d363a7834c8a23140c8d543e98b8a1d6420b86bd2c161c7c30592d107d1142622f80cb0971141e1cb817f239113464358380898743fc4a2879e88e70994b2d446b88e6195c23544bd8b8a170c32744638d161e6a228c17f237d0f8e1da91150432379c15043e180064a2c113824b06590f36129820a86f30bcc139839086271cbc1d0923b024a24fc428831286b746d482c43398e6a049418843278266365492d42eb8d2e463a13ed64b1ade15446a7427980060bb40b0933684d344a489242678b7653d20d2c457109d060e3a586112c76519a0c0c39f2bf5024687c91428007000c65a8ab90e7e000c6a0869104fa1c8483e809119f22cf40c08183228625046dd85cf28da24e427c893f11aa1e342dd82f90e961da43b396610856069461791e92c06335469a82e505d624741e683e71116220c40e890311ce05ec0bf8508834b000c5fd825f15721cfc0018d41012233e459e81810306450c4a086910f1a16ec699951f2cb2345a0c0c003167a1cfc6a0818103070e9c5fd4181800632d40018d33157209f439f8d41228625046dd86910e42173c49c84f9127e235446c8d3d167a1e3453e8a7920fa16ec3a587692cc2060c66a91e9030230ba0c1c8d50e961da41ad817f05ca0e0448e865f04d2099c28383cd28ad060669e8bfb28c256da048c73f000635043908091030624aa048c73f000609f4390907d012234b43a487670a9e09e40d284611a6616442d08d1709c616e2048c2790b562ae439f80031a821a4413e907d05f21c8429180911a761d1c8bc876702be46ec4a08dbb0b9e0f842b188c510d259ac0c0963d185d060655c873f0006350434887210671024613c800301222ae439f8d410d221c840c08cb5064e30bc19cd1e903aa33545ca8b3d05ca4662193c003196a345c30e8295035e02ec1dd901b228e3a52048c27908c2000c13e907d0e7e1c8425d80911a2e060469d87470ece153cb2b40918006148c13c85ab14fa29e413e907d0e4212f426183270006024483e43278ece1da40af87cd06b232d213cc73f0006350413e907d0e761c843838d3522aa24fc46a8279097e345c1758d2d1a6616645ca8c091a761d1c001872120fa09f469a873f1a82455449f88d504f2)) (q (ReplayFast.packedGroup 6 0x4e99a801280333c0c726941114a21a4c71a8a9712e629ec037806d0c1a561405491e6802700540368013003200fc03980d514be106c74bd0231d32126c74b4e3594f63c0c7269411002a01b403889db14a22b1c4b989b905b60b0c71a4e4d9c9a3c0e038806f00da01cc9ed91109def00544ed4e4d9c9a2b3271ac039007e38d2726ca7b12e63934938913b13fe4f7c5284e4d92e64f6c01d8039007e01c40398653158e185c78194f51dee393486381a30762400a781c03b25ea161c8638f028ccf1e3c33354f594a20f9453d54d987360804a6c92f6a277161c89d54e3833a3d22a3bc03d007e55742f3868728ed41a60019068a9a700f401f9506977f132c81d446587461a5c2dd8201177e413c82c89411066119446d4bbf918e24fc82c446588ca0a422f2c69d0bc926fe01d803d072626fc5df54c9807600f400183ab20d1179601e803f0bc952e616f8c98a92b0f94a3054938e725212a46c7350d2a579a8d4c003235140a62659028a90b00f401f86a50bd151b634f95aaa8c341646d6904ea1eb1a6c87a4eab807600f47555457abda243a917c60d245d144e82c83a306ae0b7c2894e1181520494708544b87ca08047ce542b808645a2a12c039007e396481684672079501e10094c29297252c8274edf86ae54b276ec69d0bd12a1654284949d570ec44df4c998b76326270ac2011c552b0653d90c712e64f6c55a89ff0e6a01c45608a97145a0eb451e4a2d874205fc557401592e626e45168a7b002a27fc092806f00da00ec01c8017007a00fc03880731786385488880a92a6a1a945284a2d94f6005401d803d142a0dac8f4832b147a0e4c1d8897315aa26e491d8263127213e451688e69c6b0f940548e34950b115c27d4015802a501a4c3c0cf2112514a2a9c6910d3226aa00acacd14f601bc01d807100e628548f4837313fe0d5c00a8a850afa154c8638edc802b28545668a7b23d227fc1ab82df00e201bc1b9872704de00544c3942513fe431c7558393075a50ac56a4eab838a0e324c3d1e91dbe29ea00aca15159a29ec8f489ff06ae01c40378373007600540a58987218e3b640e08eaa9dbf00ec8638edea84b28545668a7b23d227fc1ab82df0e4e01cca128393075a2b54863942b93721a645435425a2e61c4438e93d90a8d501e50a8a7b159a047451e4ad18d322b424afc73112bd4fbe1f2904ea7bf423c4dc53db8e7a564a942c3cb00c2225c9428400a76f03b4acb43f5886a0fd29d6c18f05ea48e29bac0ef086e12b49ba841a9b2700c40208d92a7531b24218916ea74306dc6da537d81c24f8299cd25f00064e7a948c74f25214c9e25d85b8a6271a4c99c5023894a128481153118a6204f293dc16903b52c661bb8b1880af015c02d927b02794c3e1e58400a60f545c09d527b8ff6224c2005277884e43ba90ed06526c9486e080935ea393096483651c78e6656fa88bc42f09a6445c2b151b582063a6a8ccc39b188d42ce12c90b2a307055493d517981060b2a8a3c6730cf612d288dc7d90155444e2db8ddaa21b0e743cd50d98a02147a6fbd06512111c0e39587029bc7058c9d64ddf81f2376e0b881da9bab03c40ed4dbf80fa04ba6dcc1c503b536de90e818c9b330d1c4e04d89853a0b2a382c66b0e0920960ab83430bae0d8c41288668e0b1c143d44a6781ea120c05b4a198906162a40dc5632c96159a38dc693260d1c361b0881b040519f62508157270d175e11b8343043512f6339866b236a12f486c86e0897b175c3358d8b2b72093425e45d78e1a1c149938a670f0517263068782857b012402682bc82c305846ea871b1bbe0cf42e285c90bae05846c48df70b8719cc33e85c30b8a299c15a82d31b6e192238dca1907861c6a50cc5c50b9228641178dc9184d28660b0870d0ce619f43358705056a299c3c186e11b711c6e50a8a1902c21c3438d85c30b921c146df87830f0a36dc12b864505b20204105816d065a36646284dbf8e0a19ac8288cc50b86058438d85c91bb636e416b8bd504160e8c1968c509b73171465f85c3197a446c6614db78e1a170c2e28705221a1e0a6d9c17f1ac536be5938b8b02f233726c7d53729922bc26c4c1610e1a19ac382860d1b161e0c6d74ad184c657ea533c5c50b922536126822a9207240c1d2839719dd240e5ac8399164d188e6c78cef0c46328a42fd1431afd175e1178dbe841b496c581416194ce37dc9938a670ce6170c33585c5120608340b086e11b5e35ec660836b043225348928db282c308344818d8906a219f438d85c5057e0e240b085d71af63304674874f0d660ed442f45d784aa175c0b983730e36362433e8389057e1c14335905114ce0d4433985c30dbe0b6403184432216444456c89bd238e486a0b0c2551b12175c0b98a670ce61c6c2e1866b0b8a1c141b581611b5e1b7c16c844322162b44888420d920636242eb817314ce19cc38d866b0e0a083412a8db706d605846d786df1b160b6422189dd010136de38d8d890cfa0e2412a82bf0e0a19ac82885d702e60d442e1927723320dcc6db8d7519d2327c1cc9121181d36de382866b1b1241442eb8a670ce61b7c6c582d900c6110c4ee908a841b240c382866b1b1241449938a670ce6170c2e486e11b5e460c620836f06d636e41068c9f19d20e648928db69207451c1b591790b861c143358d8920a2) (q (ReplayFast.packedGroup 6 0x1a9c8554a318e6a4962239c17708e528a679b81b11d4d287639b8067009e012c03587010e0e57aa50ac6690cde12ca508c3e5204d283e00f8069041201b226dcaa31536165c53140e989b6457c25880e9253d28360b69353141a1d5c2bc4a0d82da4a5a503c19f26cd0cc6001833093ff18d489640d38026422a04bc4a901ae034c27d84f5012e1aeca0b49fb893255ec2cb8b9a93bf004c9de49db8f8215fa4e1ce3d1cb21d9472a400b8fc6224c05f800b080126fe0ad830706bd26e601880dd0f7126c625680d2935704eca6a83bc933f1a6c0bf82631d9d266e03c80770ca1265e009870f0f02503412c91b69327004c0eb910a92c71a9c39b8789077e4142305c0cf0d82461a284c0130d821d6420b860b252a142411290df212a05242a6493b8e461cbc49d495582da4ce2493c555263124961b186e1a6de05022e4c29d05363eea2a9ce851cfa0a6474945338d1e097c161828a8a5f34e410087330d2a0b8413183950a5e488cadf88e511de13e441b83810522067459e452f8a5e34e434a8d4106ea29f48d5839504c60b8410087330d2a250449f89391b7620cc42884f9209e0a2cb31829122aa0c441c0842d048206740ad921a8a5f18341ca826305c234e4100873305f205843c9852f1bce469434f86b70dc20afc16b8f6f042220c4416885109f247941888381167a0674716452f8f2618341ca826305c21e4469c82010d2a1cdc65a85330aa61d143ab87551a5a34ec3078d3d2c1230bc88a83b525ba1acc438886f069e43f464c852f0bed154e17087910e6616ec0b089270f021c7c27c84ff222a211c617874f0ea234ec69686bf0a6a1812299ccb5072a0b8469c82010d2a1c442a989270a6630ba2a9c0130c1a0e5469c82010d2a1c4416e87090aa6582469e8de70c1e34ec49387830f021afc303860509f20dc421c92f7214e0744a3c45539a721ccc16e8d410aa634fc76f8cb48aa71834399871105ba1c243c183512a59006616f835700311486013802b033514660779292819b056409e409f84e2033404f44c38e6e183430787810eaa339a20ecfe3295a395a048c5210dde1462039c26f056901c600980810332095c3c1406f8d7e529c9a8949c80db1a7431d943080c7057429481bf10363694484403f8026012c6d4403d8a760ca4015841c80770cfc9b24017a032390c2339012802b1cb48b6948e8027285400b801300760e7400a403b802a005c4928012802b005c00a8013228624e427c91151ded00e60489114802f264c51e4015932600ec001801500da00e400b803d007e01c403189c314524aaca4285e70d3a089c5038a1d13360b6c51882c300de28d4315896319ce02a410c8e2e80df264c00a8063138600fc01d8a29133600f4955869d14620b0c35780030bce183400987231219018e77b8013007600f401f855300de4aac4d5839d141a445443890ff11b225140398aad00c62aa435782c3098501ce9c1801280df3bdc009803b000601bc4d59485132e267c03989b10b9224961cf89548b93445487c904a80e700ec4cb82e5007a00fc00185e70c1a264c009878d002a26fc315892480df154c77b8013073a01bc03986af0586515c261c03b1b821c441b580030b921b32039c013073a3bdc03984c3222901be009839d1dee276c487806f00e60ed488a90ff128a1e6c39189b9155901ce506869d141d01be01d800300de01b403880730d5e0b0ca3b911093b7004c82b87bb222a1e6c3918a108aa7004c01d803d007e1a1c9558552937300f401f803b0006179c30692ab0d3a004c37887232c4a3604438862b21fa283c6f58aba9327532401d4973906625043cf401380262b52031c01300c5222e341849088cb0b0ca34403b93fe1194563899314be222c4a08a7b11b2004c56a868b00de01b401d803d00e201cc4dc89fb159a276c528949322222a5c4b990c70a06467c2e68ec493b700544ef89da93f700544ed860d0c2e2ad4a698a5113bf277c76949b980262b54397801513b61abc4fd890c91171194563801315aa27fc397888b12e5264e2328ac713fe27ec4c98a9f1372004c56a868b002a276c357905928be250455a88d90d9e1b34265860d29a629424fdc01513b6277e16189b89327004c56a801513b627fc037806d007200fc03880731326294426d8457092226e435283a304be4164a2e91109327119400a806d007201c416d89b92b1e25ca4aec5050b09179697b820109f2249a232c5e50026018c350803f0e2627fc00a806f00da005c0388073044e44dc4ed8ad5137244445288465157d17964ff85e50726004c56a8acd142a26e44b9926914f61a6416f8357024a2a1a483d45b20a917962f289ff0026241c56a83a3137111963c6825f0d661192483c9b900e200fc389806f00da01cc888803d22691796566806f00e217941b989df1326004c4fd806f00da01c4039895d00e2005400b82271fda3edc19e90008bcb26e40098ad5074600544ed806f00da005c01e807100e6089c50a837306ae3e047d48201043244442f28abe8d6b3f4471c82871efd194e13283e280331ccc909401380321ad4566801327b62ad4036807100e649c497a865309fa2b1c528861728491ad67558019958226e2009c0151c9a504478185bb1c6a1a7c4ed8a5129ea2a5c349878f0032374452f86b5002612ec483825f1371) (ReplayFast.packedGroup 6 0x259c4d08a2104c605fc1708556905f00dc01a80330a061cd428f88b710ae0c4417082df140911b623693050f7b00c401b920a8af718ec2bd46f1806a00cc8e346ef8a9e3dc22e9c031006e11343468cdf23a115d6018803302fe1bbc37881aa8a3b00c401b8a4915221a6c91b446d8d12174a187c73125c1073e0e781d301010a3655e87bd15a62b2c4b681d5051a2af42368ab3130a1ce41878da715050c3e3458a130a3a1d3c2de8a790a020c3a28ec8df13b20eec10c89b721b620bc478430f8e5a1e3401b8033108e2134456830f22ba1472236c28d156611b452e89850b4a2a52236c6410c1a2af43558575129e276453c872d152a474445990fd08d9253e4a788f3115e25c24a7c985129e22b44b8ca790e5a474454a430f806a00cc1a8836b13fa1cbc187494f8d821ce455e84f9129e1e144b8875710622a0c50988df2a7629e24a7c94f226925c63c287110e8a17cc5098213133a28ec51e8970933b00c401a826f22e60ad41c99591136d237e16f82e511bd15d64a786430c82183435580370066153c2ba856b14b245ec53c8a830e5a140428e874d116643f42f985f104260ff423689d90d820b440639613284d11b66f58a12851b2af42de878d006200d401b8ab3129e2b1431d869d133a362c4cf89b714ba2764527869904be112cad6882d11320a34a37846c807f1ce42b587570f021e14320864306e200fc0279134807f1d5c2b594291d72074c01f499f8e7218eca78944d221615d48e2499d8c760aba4c9c69d1ba244cc31e899292db2af43de8ad3006a00dc99548df93fa47a451d47bd806200d401b87bd12da2aac4ce8a4b0b0e237c86889f707260eb44d7904f14661a544778263249126763de8a9312da2aac01880351e0629d24b6c73d2c8245944fb8a4b14ea291c54947bd806a00dc01987bd133a25b44b489a5151a4234b208393075a27bc534908114461cd442895c292db1ef44ce87370b7a1e3c8ab89f324e2590483789a9154e25b45378a270d56267a4f9c031006627cc4ad89eb211a0e4c1d6923302fe278a8abca47006200dc4d0896714de1a6c1d0908d246e0eb444c8a21119213e41318918948f113401880370e6a474445988ad113a232423886870d3641444a983ad29c226624ced411006a00cc5228a47211a59041c983ad13d2290c50d82e124091ef6a0887bd0d261a544ce47bd806200d48ab87bd134a3c0c4d047bda2ae00d4909839307620eb490d87bd14d200d401b9081118e47942ea86ef13c5486e01880352435484e8ab8031006a4cbc909921b92d23c0c4b35213806a484c53487bd211e0e6c4f7906f1445484e0188035006e48dc781889b14e6231c2e95157a8222594522899d24264cbc5248a430ba61cc48ab91d0a42700cc1d883ad13d228b450d48eb806a00cc4c889a913321ccc17088eb23c925be019896f12c2256c4b6860f05c2416a2e9c035006e183c2e9520b899611aa902c5030e6a542ca818310a3cb00d401b87330ba91bc640585031162542a377c6f10dde00c4019817f035629c440451d18a06542a89fc311227e0a428e3c8b110a2542c37e8310a38b0dc43c450db806200d486d497392e60a428e0c1b302ae0cfc872936f214920ee116822f00fe00b420d4013802620ea51fc013147d1cfe009873e8dd3004c37451b7802654e28d5c0132bdd469e0099266882b004c20a519580265502102c0130409443e009910e90b7004c42d5187802650720ccc013033145ee0099396813b004c04e516d80264cea8aac013249941ce0099072a277004c90551378026499284ac01321290b4600982d0a26b004c8bd4a59802629625efc01317bd24160098904a20b004c882510b8026442a86fc01321bd435e00990d6a14f004c853509f8026427a017c013005d02060098080a25b00c414290489bfb0a141408dfca2431084942510d879a1e22880ce4105063e52494d61b153e24a26cdcd9b20a143e60098443220143960ab813a86b70e941ad50c78e62531a854c7312c9938b63578e2c80c710bc03145118f1e14424edc17113b528b63998a2c9d4b098ca6c4825846e2092442c2ed1d49213e3c6884e902b1c7440a42698b5609a232cc6591109422e397952c9b531cac6d4505b8d2a471a591c6b91645412e38a8954a04f1e548e2502380824df280cc3952241404e39791549b73058c6dc50038d3244327ddc7312c913e0634995849e071a4c9df4ef78e464c7a1a6c3b506992aee39a8aba955f0e545574edf8d264c22093c155024d281e0808a06936303bc4d84ed388424c3a04fc45f013d00f621c803c9d9f0aac9db423384664f8a755c50b2be53a662c392f29d270374ae54e858006474273ec00323810cb6001832c8667000c199432f80060cba3a1c0030e8539360e393429c6b1cc4add4e2f8f224882716c68f261937063c6919488b31a8422c4da98f1a57e242ec72910b92c8e22b956a95ab1a84ade4acd8f1e3b3a563d40521512b063ac9204957f1ccc82d4abb85c2573a55ac73524852abe3998aae955b1cbca274aa98f1e547a54fc72925fd2a5e39490e48d8b1e3c3624a878e4a4ba2446c0371119087611c821c94fb004c223825717bd049e07f8126801706fc0aa80ff0a62002c8d340638b5a018a53dc24f078d297e62e83a1164529461d383a3162d28f61cf91d2946b)))) (q (q (ReplayFast.packedGroup 6 0x2e0a2e0c3570e961daa236c3ad08da1cdc8a285c10dde30046818d33211e2d1a377c6ef0b8211b45fd8201075a1cdc8a28cf905f24d2c98b884916791bbe2e083ad08da1cdc82886710d0e41748a2932f0dde162c0ea82f9064e51ac107899d134a05d41c7871120be243c100878f0b7611341f2908f24223c0c7c68b55160a239413f885c933b140c5f78b0316d2113409281791f7642442c2485d8d5e23fa377c46d05f20eb49a5820f21c605d428185c10e661cdc82e91450b1626a45f78b0307ca52dc09294f28b830eb4236873720a219c48a2932f05f2357c6058d751a161e3c2268d3916a20c9c1d08125015236749198e2d02ea438c61d446d875a17042368d5f1aca080434a8b470742267c6b1869f0f561c248b98d33186e049412f8cb905be0d5c00c8abf10ba214c3068d6110661adc8a0828a88db170437782df08da35dc1ab874b075a2d441d08b5105f234e4092861d1b3a27e46e64849841e38aa236c5c10e6616ec377878f1092140c4ce846d2c960d5c3a5933288db1704424878f0dde140c4ce846d06892766281844d07ca48444d788ed0b5a227c234446d8a06080439985bb05be1e3c17c8b5720fa0e84188905b10a6213430688470b2e1d443a78d2908da48a46be499d91be524410085bb153e2394426921100320e8459848498b82080437783ad1a7e0d5c3a5884922e61c243d5899c90931bbc69f874b0b821a5439985bb05be1e3c617825f13c62a7c42488e5155227649118d171a5a18346f3882f09c627a62ca8d3493c71704617825f0dde34fc2dd85051a5a2764429801907422cf2377c6ef0a0632d24ecc6951b762aa49118d170c1a48a48d246ef996a17041d68cbd0dde237c655908f16351bbe65e820119861cd43c782f902c21e4c65d964b0dde32fc4d78cab0d4e2c6c1d08597195e115c855902704e65624107854b1f2126be1f2915924211bbe34a82010b761cd43a3861128721bbc47288ed108e22d488149a985f20eb446f95d7134a342c5a883a1024a02a491949a584023b7c487d063166117066058c13180216ec3c785c1180a237c5f78bfb1606140c0928fbb115a2a7c5ea45c197aa30043c78c0b0b76170460786171252140c5fd45c198161d2c16f85ab18021e3c5fd85032c9617045f7859729022fc2465c68f0f1e097c35782c30d9e243c465960f1201268682e87af0e1249124cfc617244623bc42b8019197126765438d3c93331a9c720943f201526561a785310bed264612982590661261650a86e490830b8464c43d58b2a359218dc31b04110b2622083d507ed0a0604281a10315000614080df04760a741648001108125ce080917e92e30cb4177822692df00c407190ee92db05642b38da5019925ae07293c0910b0eac442496984864ea2003c23525421f8405e800700124c1a060c4a10181259e1e3824f065925963aa862b0e721e0a4b0c437095a506a4adc17f0da1253e997869f129d254e1d683b118bd253e3aa863122620efc86248f1915a213439a812515764bf428d48eb8b760c2417f94b10ba903a674c860301d1237e1d690d09107057c9bc4835aa2a1f7a417c6b910171a7c36f47bd8d3e1b923b6d06527651bc622284fc8ddf1c9498a876c8bfb17f484d461f81522274419922b08d515d664482e117fa098c1ca8b3f1a5a04942ba8d448af707440e680808aeb05fc85183808a3b1a6c419889d015241fa236c46d1a9636ec6a4851d1a9a1a7c93886b71912488c8278d2d0c1a0f9436f8cfb09d643ac1348d468aaf0b0ca54451d9b76155c911851d19121abc30f455788da352c1d68dbb0c1a185c6a787370eaa414486286a706d633ec6448201242234b228ec6950b7636ec9118c8923d24bd46198cfb04be0fbc6a2446d875a23646dd846d1a9a1a3c35591531a92183c9118c8923d256dc619446da4e21eac9978c890e7a353ca1c8d4887df1e3ca32428d826200a410441ad8d4a1e54342827507de00ba0d5cabd051a06ac1c9846d07562b4c01a8033035a1a644a989910e5e265416f8882835b1e7c4a1880f127e06b44ad89670e5e1bc2236cabd03560e4c56989b708da098c51d446d8d3200c401a897283570e4c018803500660ec41d685570aea15eca3695ab23161a1c475896f08da098c1488831106a231c407889f035605fc377851d14891bbe01b89f1209e2a7228ec7bd0a3911b650d8a25145e11b4513457b87261e9c0188035006e29ac5218967134227ac51090810d36098c46391e520aa29bc41a889f0f7a11ac83a8a73097615ec52b4575806a00dc2ba8a1b12c2278c4cc87350de242022bac031006a15d439a86f110621bbc4b289530d36098c14846ef901606b60188033035915d60188035006627a44ad899104c6415441a880f0359155e2ab89ef13d6256c2ba89e28aaf00c401a80330aae1bbc4178a7312ce2684510868f04c605fc14894d103551bbe0188035134a288c5348a910d1e098c39a82910de220c22abc8df0b7a155c4788969144629a43778a810f220b8439a874514621404a7748f191e2165453248f1806200d401b80330a061cd428f86f1116e20c442b859706220b8450f89992b2223da46fca2512d629ac2ba8a8a8aaf1d5c2ab86ef806a00dc01989a5144629a417087350622214c42a8dbb116a413c04886ef1519155e0188033105e) (ReplayFast.packedGroup 6 0x36ec42883511295170e2dd8791176e2f2c57c8beb17ce2fa417087330e9e140c6eb837c8a3b203c511444b8d2a112ca768c9c894749c4152932f133e178c1c9837b05ca31221bfd46d054a0d562d9858a855f0a942c5946c854b0a2c2e59481055e504434f894f0f26170c4a792710bc6267c1459411055e18341aa82a517e2165c6024355a44a0a94aad8c96855f504499782af078243143ab9128858301fc03d8578855f1a7c6c587372822267c9978393129e449c3ab90c506a20dbc1df86e709da0abc3c0837108860202157c9cd14160d3454742a58f22300461b8c911ac232e468e82630d2a128c97b428b933e178c4a7946d24e21a7c39b8a250c76459c6c582c1054a0d541459411289a43ac23e8a0f2c4e442c4b1857122510a2e4cf828b05ca0a942f182c1129e49c4997946d144a1a7c31d8d8b06aa256c43988d110de21441c9916707ba01b40fa88710a3a33e4a8e83390b160abc631428b854a267c2f182c1129e49c4997946d144a1a7c31d8d8b06aa256c43988d10726459c1ee806d03ea21c428e883302fe098c1bf951d0a06161432b828b057e589c9d8847d0d7232a21bfc2a5133e178c160894f24e24cbc512869f0c76362c1aa895b0726459c1ee806d03ea21c428e8cab282243ac659859719590d5603681f5265e0e4c1aa8c4d05c24bdc4378851067232c21aac2630c76459c1ee806d03ea51b4997839305ca0dec438886f0a3a21441aa8c1b191a319c329847d14410d5617283391a650a964cf85e3265e0e4c938835506fe2ef45e782a512150dfe4cf835504ca0b042f1932f072605fc1bf82a517a90d5651282c10d3e18ec6c5899f0bc649c45d48bab175e0df4152c99f144a18ec34f8d8b054a09945d842a590e243f441e8a250c761a7c6c5899f0bc61d74997894f03560e4c93886c3178e30344dd8bb10e9e1acc10c834d0ca637ac15285f706a60d5406f842720910b06581869f144a18ec6c5932f133e2adc2f1839324e20b041bd92f705ca2c1a160ca250c761a7c6c5899f0eba4cbc4a781ab072649c4361887121fa2c6c5a98975160a2c5c3a786b304320d3432982c11bd617dc1a98355084e189a512cb511816267c2f18d5f12b621cc4078263265e0e4c39b8a251ad2459468594eb1a7128962cb8d23144652046854a238152522a333c2630d36199a50fd16518a659b462c499f943e4cbc1d6894f19ce16f41c9927119ba28546538be518c22c9c4cf878f0a061d3c39a812519ca211c100884d0621288615f9626943f4cbc50dc3ad19a9237e46f8cdc942b329c16f8c609427077c4124a0597b231549118cce93ef0ee460e49f3824a28b22e1c6450d760b4cadc95d92b9213b40248a3f01a6170c0e6809693e3183482d45e3a65e0eb41c992710bc62f946308b27194e335409282df133e3394847905b199a1834a0890eb19c627be66e89e38b2e33424cfc735024a4cbc1c9806d0c76459c0fa83dd0622215445a95690a3d178e997839324e21a7c39b899f17aa314458d8cb504c60494170873513c627bc65e85e303ea0c4442684f9070205fc65c49ef824a28b465c49e38c1a18ec82d8cbc933f4cbc1d6839324e21a7c4a782e5076a0edc4cf860d0c76278c35d82d32b72576402480ef147e07345cf8af116d251e4a468b7a93c730bc5d88b05230a523461d499f876a0b9499783ad072649c434f894f1b1630bc5d88b05230a30fc13185bd0e9e30dc4cec17f0a2258fa498cbe517aa0ed45d848df8b2a335a465c161282922660e681d1147d20de7c58fe7060e3b8a415cf0524be40fa3b5c2ef041515ce0ec81d70ed628fc2b985b70dd11dae0ec81d722da28fc277933e88db058438f44159ad218340458ce3180a098c17083950d2a0804911905b11ca23bc27c883707020a440ce8b4c87b7183c911418387422f92045d06f011611b4628408b811641bc46f915308da32446378c9b190a07545bd844d178e2c5c87a817929d22262045c18301150ebe2c595b2835b104c1ed418388c20eb42c587ac811711b41d6808b20de32844ce8c6e811741bc3a5875d075a0ebc424934b08da32445018c9718de321493485032c9606b464d876b22e60e248648c1d04ea20ac0c1802f193e32743d58701082a022c20982688ed711b4648878f075a1c2416e87ab24e6327a0d6c46d19220eb4642850310924d2c50190d70d4e1e3c0b0873d0ed606b464e90c90b7a0b74aef484985ea063c1c5482b8c2e4c64344893111b2155c5e3476b9406435c0b0873d035a1af4aad43af8ed6267c1d6908d13c647a41769271075e491c34381752a9627bc3a588491056355c6008d631abe30dc5a380a90996185c1618e511cb2511471c48499a1634446158bef0c2e2124488855690571e3c176844d119635b46b48c39180a185c2dd86af04be212441548cb889a16645d18b6916de132c46549ef9aca1cec6b749eb8e4e2a624f1c46d16f611b464889a98b32325a4cfc46d075a51ac4cf8c91192e26962cc8b7a933f0eb484682ed248e0dac83093a3221a0cb23b5c3ad0ed6267639b914490bb23642ab476b8ed60eb41a2846d28d621745bd8b95174a47a49388b6f174657445d083450b2e2e44ac4890f8b2a2e5a42ec76b0b320d12424c725118e23542e8876903ea0d44196476ba5f211b61d6908d08d91bbe1a28cb90b32)) (q (ReplayFast.packedGroup 6 0xe4c39b90c523021e14306857120b6357c32185f783a202022f2c1772146474a1ffc757064e0e4c39b83ff160617942618c008bcb0c9c1d68be48b87476419c44c385c2140c0bf8a7111e10ffe19383b1178d0fee1fa958b07f50e3e3aa90c4864f1cdc846905105160e3c1ff84c30b860c9c4ad8d531ab6132c5a183a101522662193c5c309860ffc1c786530c9a07b439b90510ce219ac84691450f260c9c3ab856b2a0a287c2f285f70de9287e5a18d2f074255ba193c7370b86130c1ff838f0ca619340f690510ce242348a2828b12b62d0c6a18d2f1ab60e8405485010e6a04941938cd90f220b8497b886f09f2531447887551ab10c9e8718327186a0b0c706495b8e6e170c26183ff071e194c32681ed20a219c484691450402179459c921111ca13e497b86f581162c7a2f2cea5211e334c95e8327041e290a2e1c4c31801139628094ef21b1130e045908d0986339426184e5071e07b48468b5102fe1bd2261c4e50f1e0ffc1c781ed0e6e414434384c305c24bdc75285e510de1d143ab8c990a0a2cfa261cb2709ca0ffc329864d0516243c1d08201211a130c80893031f29130e39b90510cd242348a2860d0986183c92f8ce714861d54856860689cb2f94329864d03da28cc581817f1ea10ffe3268bc70c9a3244045838f0c9a07b414583ff1902317c1318b1515fe53aa1ffc38f0c9a07b484684e507fe098c2e18c7d1626289ca7545c38c9a42344cf82630c9a07b4362887112b62c5a1ffc44d0c9a1cdc8468c5b18ba315c281873107ca2c2450f90f50986226c2a79552871f0ffc32681ed0e6e42348a2838f16162be459785f701162c721c7c64d0e6e451463787930e6e0a2c84690510cd619341ff8a47147a28bc32981ed0ce245145228c0b17ce140c1c7808b17ae0e5ca7388f0871f1c443aa838f0b862f5a523d50513f204d43aa9628948b0e845218cf5024a3b8a521c3a10402495475e4a3d84224c0c1b78788945f0ffc329864d03da1cdc8288671211a45146338cff17d217dc6648cf316564af419395c087ff193439b9145145e319c679925f165604941ff8ee8945f28bc0458737228a33340bf8b30945f193439b908d228a022c6378d0b17de33342978b31024a2aba4cfc08b0a5d17961ca85e489cb1cdc8a285ab133d138627284e10101269e39887351935194e4d381d50ca528968a2858a8bef0e542fb4a05899612fc59a477596962cb42608b328c9b0dac39b90510cd6423482e828b0f2607f4502832f0eea480c3c483cd04a619340148dbe940b1c4417783cd21891dd60fe937312aa05b40148757041601fc2d9857883fb0dac978832b12aa47e20f6c73720a219ac3c981ed03fa0dac978832b12aa1e121ffcbe90742319a1b8c3e5119e233444e88b1246e068c7dd41fd86e207b439b914520a219ac846905d0f26269c1ff90ed03fa0f140ea81d7227a05445bb81c11e4d07f68768ee91f2a00d492a8e410eea07f41e285b303aa16d40eb8fed201a0544805815b1e4e10bc0728529008603fc19f91688eeb43b41e2913d178d0ffe1458a2f121e423451783ff1816022c52f43ff8e6e269c82e85b30e6e451492a81ed134e0a2c828908d06e228bc51e86870ce219bc334933d07fe0f143c243ff857e1c443ab87550eea0e248578ce7088a10ec3558a25095e1b3448888c711ea28141ff84c1198d28f639b905d20a219c430685b30f02130c51dc711071128be5178a339b422c0a517c39507362c5a513cc0b072a5852512ce511f3e402c7fb828706062ed2511d185188d288603c807f05b50dc639b914520ba0dc4507c1d50b150dc61b886538116065a1b8c37103da1cdc8a29051211a194a505c52912d9194e338838d24aa2f946308ccd19ca3854593450f96be2f6c0bc8af686e30f1c39b905120ba0a2c3c98375134e16cc0ea85b5032e0dc46c78f5486e30dd40ea81970cd2178c335837102a20dbc338837715fe194c15e82b5226a464c3c5822b005a00a40f8850f0e3e1dd44e6cf491ec61b247b649a78e6e268e8a2899f8b1641724b1cdfd1cea0a0c7014957819e18024a7c19b268107b684681ed04220dbc53d41eda11a0dac1e3824f041600a40f692bb065d199e1cd86668a5f32145fd852f19a9243e0458ce88b3b243c2ce85991a89243e4878b9a92970704784478b8eae1e2a485cea31d2639423c5d5710f010af633886690579195e6718cbb076a30e2313c5e30c4e178c65346538ca62bcc6144653982e2eac1ca8c1e8c4f0eec5c545e3876a0ee45c144a3a6a2084416782b488971a548b84383992e0dfe644837d8b2a3242157c59717e10a962ca8bfc85170abc1bf828b0b76267c3c885e3265e0e4c938869f129e1cdc15286930706112c170873309462bec4d18bf7179a2fd43a7844d06fa05fc437915b123a2eb4282960905a656e45f986470c8a584488787571c521e2a251c4a312ae15ca251c1250946269c2b944a3a9ce22b47dd444b97722ef457a8bc117661cc428194e102fe0b943a794c087071e4413185f7070621c4467837b05ca312c58394e118990e0e419844b094631c458783832265128e6dd898d1c6a18346e88b0c854b0dfc152828b0b76267c3c885e3265e0e4c938894f0b86098c2fb8c6b18ca312463384a30e620b943a785031bad17de170922525ee1834438886f0f12) (q (ReplayFast.packedGroup 6 0xec42ba85f306fa243c4a98327072620240bd81f71ad61d340be41f78eaa259420a90c482fb098c17085bd133a355a0bdc80904c6243c280816106fa0b843c885f3024a1cd44a9806f064e0ec41c9855124ae22b445b84f9114e215c2ca92f707022aec19c81f702fa05ec01a81fb13e2211c32d85bd0b7e1ecc4318a110eaa3582508c7370eba1e4c3c291812a0a15e40a9816706c60cfc6cb49f192a601bc39b874513e120264048c0493d307d42f483dd09c917ce2f98327075a01bc4a9828b121e0df44f48b270e6a1cdc5818b3f16a2140437f8b530eaa27c63c29181123705c42bc46ff8b760b843c8874d29620f6a2f9c37d064e0eb403789530516243c4f48b2705c21e4439a83930e6e1a8c4b28b03167e2d345a982630a0215442de86ab0e9a531448d86ff108e21bc4798857115a0dec28b83dd0bd2459c0fa860d061617cc19e8b1a93d30c9c1d68b2716060df417087910e6e459448787350516254c037868f04c61cdc5988b3f2bba2d1c22689e916a61d544b28785218a2d442a7860d12bd27a62de86ab261517de1008f6f1bde48421bec90f051601bc19383b1075a0e4c39b8bc718c232242fb837d192d17de58b91650bee31ba4d6c5cb133d26667cc8ff1060e3bba487cb3d064e0eb466a828b12a601bc19383b1075a2fec2978d2d12ca34ec2de86ab1a66199c4cc428b85163304145890f064e0ec41458c9f051601bc6a6828b064e0e4c4a983ad0762477c69e8b55181e430413189ad1af61d544b290c513e235d24d6c7510b7a26746b141218d8204824ccccf9282227a24adc12504023b0a4a9c3c1064d0bde01282f691e307c411548dd876a2c6a44dc17f170121766c78b8a90131654600457784be132c2bb477bacf2358a3a7c16125a11bd660282a5854a3002329cf571eb2119c70f45e5876a32aa133c267186516762ca8cdc889751cc8d343ff8b3a2e746a385a31aad0c3e2ed930284cf165461b406f861e0754133846100de0c9c1d886f5133d0c3e0378327075a33540378b9507fe098c187826700de0c9c1d8839302ee192c40484f907020b8464243ff80de2fea187c06f1679099e0378b3d04ce0c3c0378cf887c74d040e580eb01010bde01182f6861f0c3c17086a72b5601bc19383b1075a0e4c145879307fe14bc5fd8d3302c234f4131817f070221c4419844b196a179461782c30a660f8c0fa949d1a75179622b85e4889701bc69994111a6a16645ca43ffa82201bc69a806f2bd234ca187c06f14360c9a133c06f064e0ec4642406f864e0ec4037874f18de1d3c19383b10516327c145832707620ffc037844b0e9e1d5c39b865320be1dec13383e50e62132c42e80a908d6226c46394fb061e18349148c9c90bb0c9c1d8874f162d099e1f285ab09e640a42d584f307ca05843c98b1512a631d4054879104c612fc1338e4914221aa405a87a727211dee3a783270762326a3a7c44b00de0ffc3ab87370ca6417c3bd874f10ba16ac2c5944b16a121763a7806f1661215642a880f24b91dee19383b104224c0c1b790c48e9f112c2d5806f0eae0c9c1d887370f2604942c587a90cd654147824653889616ac03786f4889701bc19383b1075a112c3298c5b16421bd62c5918a8ca715ac19387570e6e194a225c757064e1cdc225856b0ca70f043c245f79922130e054868f04c61134a70817f119e234c44e883321fe11bc7a286c71c5d112e1ff826300de0c9c1d8844b098631a4588858b1916462ca708c930d8a233a261c3ff00de1d5c2618327165a1cd41d887370b162d048c585031692417c10083e5135e3e742a78a3c898701bc1ff8757064e0e4c39b858b2316130cac38cfc88971d5c19383b107260a2c39b8c951696130c6aa406f864e0eb4a08806f19c601bca088d57089601bca088757064e0ec41c987370986325a2f2c6c111c2194c342444b80de50445a6406f851601bc5aa806f064e0eb4593806f0896133e2cc8b46889701bc5a3806f15e2140c267873500de0ffc90382e10f221a9cad58757064e0ec41c987370f26115c58d85f721ba2d4c2de874f0bca211c10c844b160a2d4447094530ca711f413695348bef25dc58d8457042617945a986bd0a1242ac20b81ef269117963c886ab23e21d3c9cc886f07fa445494a8b048bc307bcac445af809a093404044cf80de0c9c1d88b1680df0c9c1e0806e8243033c8bb406f80de1cdc19383b10eae1784a0883ff075a0a2c86287850ae2327c0908b7b192218341c98c61099e1d5c3c2854f0b5e237482b85e4899f12ec2628c770d1e115c47085e5183a21744384121835e065c090859918b104860d781771d6e3d3c01981210786076c07580f91eba3d2406d80511ec60edc267877a8bcb05fc13188e718a1178692f92e70f0901be19383b1075a179450a85e5064e0eb40378b8b077f166466e406f824a1cd4353873707fe1d5c19383b1075a0e4c145879302c2337452095050f1e140c329860d20b60efc6728c290bc201bc3218ce70dea26b42fb46f58b7a0d4430e874f194d194e09287350e6e43143c083510a9e558455a43bf8516243c1618757064e0eb41c990bb19ca194c86283bf1da9194e3158ce72522329a2f2c7370eae0c9c1c984c30bca32e2326c177214604122f2c737064e0e4c3ab84c307fe0b8409285e517360f0454d8757064e) (ReplayFast.packedGroup 6 0x2f9e6868d0894ef29dc95d494797ce40ba32dc65b128d307e22185b7254529c65388ea320623ccc7ef80df00152a5607080e71d0d001e54a80069837109c4b74c179d0e070c7eb4bf781c603947ef4a6f81c629ba5fac23d046e3dd25f9c06f07652fae226801497d31b0c2798b4097cf12947504bdb9ed63c140ce8e5695f7110c2474abd95f62af2259d18706650fd61fa939b09652f5e9b18ed695cf0644179802e95bf2bb45738adf023a2b825e7cb4b16912f360f78226979705540ad8f229783115ca134bbf8b1a2caa5dec58d07f12bee57d8ecb06063aea56dc5db15b52ede0ce819f1c812ebe75a81a31c492eb679c8f190d923cca5d4c6c920412e06334961e800f3f7c7e18ff71e66001c7514b779eea3b247de8faf1e2e0c1c01d4b159fba2c5406f8ea0800f037c0ab800696970d1c1a18ff296933cac78b833d1e45284e2a98fa11ff63f145098f3696870c147f94b418b122caa59cd27f1cad2b8e5718a2994523daa59ad00f1ed6068472b4b15962a3f72571cae3177e2ba2599ce391cb21b247284b2f80d6019c2bf4b2d9dae3c1c3648efc965740ec7f186c920852ca66f989549643110c27e407181da01c2586c9652135172631c80808aa717242a98b0d1fa92c7e77d8e4f033a3d8218cc31923412c7624792b508ae10fc56383d1095d2c567988ff51f823a8457bc15715ed222e338888a9627426c47883309623010c796466b8cd619ec24a476b8ed60cba45bd34b109222da587c275005d1dae3b5832a961b0a7c7d24b0ba30e0cba57dcabd06120c147bb4af980d6019c2bc4af78686001a57ac2ef0661297652e848e95df05cc1b94a0595c22b741cc8aee8eeb01fc95445c98b92154a3b8c6170c26341a3b7c6c30eea28142628b288dd71dbc375877095a707ac1074acb8d121c9498a9318957b3de47e483071d992aee61084cb18452ade17a802e95673c6c7f383471f511c7e17b871e95532acc5548ee5060e3e3a559caa9060a0c0c7604aab9da23f2c1838f7a95533e1476d83091fd12a9e01295e4953b00cc01b80311c1d2a663618c73098a585a01ac033006a00c47054a5d8886297254aca951fde3ca41a18fb8952b2a5478f833d1e252a5619f83471f552a4e19f83471f592a463389084951f14c40818056951b07c40174a8580862a12545c5ef189d2a1602380451e212a0e026824901012a069d9926d1c39291e1228a4694f701340404a278206289a53acaf3184d29ce1a1836094e329c481e8427206129c62188423206d29be06e80e51d0529ae1278255065529a674393dd1fb5299686f907894bf111c2bf4a5d950a13f204cc27101320ada240c481271d10d602784350101292e0268a4a94af03fc09f4a4ba30e00bc0f483329493011c93b4a4788664d6a522c299053a3972521c0f509f9175e08191c0801b00342eb4a3d9b160b4c3004a3388c24f02517c909249e4a32515c1712785259e1b38966944f0cfc9f64a1f8086039c8b4470b8e2a1c2c0b181710a8d17362e68d4894371664b37449d893a4f749658ed2942b03943dc87cb0fba1f5c9d984bf015928465088fcd04763e1a508c23d04823df24f8cfaf046a3f3a4f4c30506123e0a4efd4ad01621a949c8499d848a54ca4a9c73f088e468a493c52b270212dc202490f8492089a01dc155067e00ec466d36f06bd22de8f5802e91670bd440a40078536001a005c4a50015229e7008e5f033a39aa404c4230936002a3a6d03b1cae119c81546b59d0e12747ed465b8942126c74f45f3847a09047bf45db8d6a452c88045bfa9c638e22bac595168d07b62ba81ed062a25dc2df87110e1207340e885db16aa1a3451f87828bb72c6c0f6831507622d642df81cd03a2196c1e18b030d320e4c2f98b4d076a2c1438887090f36250449f88d90bb62d443a68b570f061e14306844725d616bcac18b368e9b23544bb874b29ae249caf08b370e9a2cfa2edcb1b03da0c542df81cd03a225dc40485da90ab10f427e48098e221c243c186410c8602020f6cb03163607b42ed46ff8b1e403a0f6cb1b0dfe2d542f98b4d03da2d64176925b0d1e098c1da8b050f220b743cf893909f20e042df89770f3e24e45a385970b2a160c59b8b3f28161d362848b528dff2c6c1da8b0505a61a341b583c68d1b176c58d465b8e5a2cf22f9c1d50b7d176e5ab811d167916fe2ba8af10b3b0edc58d457585da2c9a28fc735246913960b780f913bd004e0248012882b07ac104438f820610bc8da964b12d90df60199288864f1204a1f428b890e4a020fdc5db215907de968932c82fb0f94605417b99820d5c6c0406f80de243c0bd837d0be6049419383ad07262f946668cdd211e02a46729233231605e4507885c80df01bc0bd8327075a50442ce8ce280df05ec0378327075a335a0bdc73702f645941be82e10f22243c2f981250e6a0a2c4a9806f02fa2ff45f785010d1a07dc60585bb07ca139428f8745116643146dd8a2a83ef140439b916517de1e444b28c0d1802531446694e082fb1cdc0bd916506fa0b842f9890f0516254c193839304c605f40fb81fb0d4625941c78d031a1e16f43a6899c871f0b843c881250e6a130c42a8d61067216f43a689e883f71cdc8b28d0b0986357a0fbc50105c2049439a908f20b61bfc306838f1a1d05f60378327076215d20bdc06f064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c55a4cf58b1a20aa679c06f018a0e4c2a78d831a7a1cb467983ab2182327c6079059127e22c442880910a360f7437e831103ea4494352921e99e701bc0628d831a7a2d541c98ce91b66303c131916b127213e44738cc099e32fbc8e18c0a863301b439c8713063246b266fcce917460ee46204cd9804e52ac1fc4cb1a7d649f47494071809201c222dc45b01a9284e6588a13098a33c2669c33f1dc1331e39b8580818b0f0c0b080c497eb34946468fcf17ea32ce1838f7e9963132c5094c8d9dda0a6414e8e7e92173bf44858df71e65305e0e081c31ccd2fd660b8fcf17ea2f9e7e78f191dae00ec7eb40c5818a05c45f3944899033bcc723819d1eb916fe2df8ed698af1c7c62b81b3036e399a62bce71037a3c2238fce951e5606c47ae4403879610842014337a1be537a062c337088603145f393d8866f0cdc2c580c4866f0cdc0628c570a7a14dc5f391cd0b1a0ec41d687930f4a1c7c0584c57866e367c5968b33190207140e489cd19a6315a640cbe718e92fa681890370d923f6a537c19d13990cde537833717ce4734538d2cf229a072a537cbe718ea06bc0628b33175a148c9ec8439087e222c24b8c812746071c5968a6f0cb624245388be90ff61b243f193b31d0d320606289cd177e1e4c1d887a724be1a14596845718ad31d68e68dda98af06746384c4b837e32025f4ce59206e40b47548ed301064b2c05f4be7818a1216037858c818b37cc0628cb109092b8e2678af0866f03c46ed412d866e04b2242cb2b035603162428c4b0ef215c40628df502a119b680f8f37037a3a9a242c0c50eae19b4625857103b603c407585231bea25545718779090a14d45f34ae397d22f6c5714be988c228a45f48e571fc631d47534c4b8cda307e0378bbe97d33c144848f36899f133c5a649fb93f62e425d4d1d718ad2b9e0c78ae696831e3caa74af3876a2bca060c0e10181155e3478556937301044dc49bf847a26fa59cc155258129de0788a7694af055452b4b2982d237520d2c6b903490c6e128831a96231c3c825445d88ba3aaa530c0292329078e39381e294bb1c94939496981ce25a2521c78f1bb11c3611e870c8d631e3c3584a1b8d562982509cd21098234124facf6b0376407a3cfce2705063cfa3b7cfd703763d22336c571018a44ba247cba92035121664681968593286cabd40c5878203120b6c4990ed90316062816d059251242c0844316550b263b780c5818a0b2465981ab88864f5a062c0c5259e03141648a1301e215c42b7875d035e06ac5df85af0aa640ec7828ffb1fc63dac753901f1f8a2a540ad82411b6a0cf43f0886506c506ae0628a130ae215bc3ae86c313ea290c60f848509324d040e593850a7608c48448675215606ac3368f051ff63f8c7539035091e40aa336c04700823a72247c15b01be4482164c7050f26031403791cd02e21604221843f237202c492a83f908b61a9c34240c5891e0b24062816d0cda2d04a24876f8eae37d45944741808e2c42336c0c50762497a247c2c9018a05b40d78523091e10fca0285810eae19b2164c6c308860b24a0f46758cea19fc25c42c9818a110c0b681af0a4616043ab82c90cdb1d740b68d9f24be04bc17c80fd189625546d58dd302ae04f4120936f06c919ae3cf872d2b490b268a7866a818b2974062817128922caa062c2c90ede03140248a5d0cda284c2b7857101020724037874116811dbe52e82c9093206bc29184b10a761db2164ca5d16720b243b78be9196305c4a24476f891e10fc9eb42c994ba284c164876e8e83094c63142c98ae215bc3a08a5d1426123c0e482c907c51d0652e8a130ede29745098461035e40ec7538e5717b61d02654c7390c861e0a59cca5d0d86462c0378b388edf40ec5ed876e9673536c5954a5d94261b0c2218ca9268205c407c858101022c843ab8b390392032c25682c90a9a2974383871d212a19c43c185af04a607ca59cca1319521b0c07c8b2108c212640d78bdb16710b263ab8cb10f06190c1648cc699a712c429d81ca999f52ac301850b0a99332607c84fa9427071c5094cc39d4e128481d4a13942647348a68a13239a330c0b8858100d601fc8d54cc78c061532661c6c31426330c8c594db21e62caa661d3a3035e148c6618499038a1db2661ca130d8643cc659c17128922efa509d3fd1426071424c93a3035e148c3b6ce571e0a3a9c79b876d121132c63ab8707208a1532509c1c500de32a42b8856f0eba4e8c0e88bbf0b5e284c4108be6995b3f5c78c833f1f9d32a636180f921a532561618930992712c48a39118991b1e549074c8b986e165c6164c81921231d63fb87fb0faa1f8caba82c31d2531c65a68b370b2e2d1a58ec33f067a3c52336d4bb253e19b458e4c6b853638c2634c45707f212ba633c4470ee615f2632c49b1fb5318e7828ffb1fc63cdc80f8f6b1f42040418391c098bb30141618c3896732ce47534be7a0763c1475390351fc63cdc06f88088ee3310c67683b5198519ee59f8b470b422cda339c77117cd171e2e385c50cf619ccb1142b58cd219c415a4575969a15d459f4c5ba3720e4262bd28b045e0bbc1964c55849e311a55bd18707660de455b4c5380663c2a546c04f272a104c5464c4b9b8e37144aa4c4990921c840984c478ed6084261fce631c0e06747374c35804a02c2611d1b90719) (ReplayFast.packedGroup 6 0x44ac037851b03a2246c1608a2b0b1a10e48d58c69019e032c0598d050cae005a68fc003065e3466388878297d34a6c21c865b1a32347c5d6853117d1354e11082b29a871c1c38787829a5f3f5c7958e951fe62bdc7de4d238c0243a268ecef103463912687d3451ad52cce6ab817f19c5123e2478fd68917122cb384af98f06246c57c87091c960462537cb2d14de2cca686c4850a95342e80f8f371ff63f8c2eb8f6a9a0f0e441d94cfd92b638ca643c6c123720ae2641c0dd270d31e611b82411f4d31ae21d93610b5d2b3e6358ace8ab731e42ad8551190d31e663c8555190533d687185f499e718fc31e80808db710f4a5046d7810a022470442a989521b6c36b82a899e302240db8d8899c3038c06f8e048de303ec36e86f098bf04049f9950c92930cfc872447f80de0d120d6c94908fe06b2601cc03074e0e7c5ee4c0398060e6c67040f581ea317a667c1ed065d0c6e18d8b589783095c84f8bc105b5317ea1f91b908ed2c9681f8f370a5640d257fcaff16492f8657f8be10742317a548ca911b012fce5f98b0499532d645288b029207240c63e4a13920631841cf8ca2897f284c25f4c9b96d22f541db8be4992733048f68ba2985f0b0c6174a7594ea30a263ed18518a1291e0af8a4698d71cb4395872f18f930ee51092a697e72bc41dd8b1a979b09bc9ff4bbda3f21c448304b8192062c5a18dc31b16792c3e34c8d0c856f089415b4afb84962f32420c791108109f613e8d2d0aaa154469f4277942635b20f5d09b03d60acc13b44ed89da13a40404ac3848643ba552d47f22552a46a988d3c94ff2e945c58b83023a2e5252ac76716ad291633786770dc9290696780b5287e024c25a4a039dde3d6c0ce8e42939f34140548c04897f344425f8d2692b7256c4e78299053a37fa4e7cc6b1c09256e4ad819d139e0a6414e8e68939f39b414d8f4092b72914763829b1cc123f6acd8c928ecf1d9c59e47cf8d421a0c13a8a91092a13b4058411982320de458783908ecf2c9c08e8b1a812f03bc04b47499e5e3ce42f78f168dfb1aecaed44d18d32098c268464b884610a481246298d7212e22f1d0351d4e12943b6459f888e110c373451d887e2bea18cc6a10631024603780910b1a37ca28dc049009e12c224bc4970dbd136e5d185991ac502461e1809088d71a84abe4319892e1b9206cc29d22f102463ab8cf309e22554037856f0726153c28e83ab0b3e02442c980d90dce12eca1f8319282611ac5fd8b3d190a33e469c869920b202a41008941113a20cc3a4846e88d70c6c2358bef178e302c3e78175139d11ae396923b128224fc44e88b110a2136c64d8c6f07ca02a423544db9c22136c685431b96062c5c598949516a10c6627887390d3a0c649b88ca881b301bc2c9831b17f6321482c8dad01b10c6e31d93030c1a0c6c67e8cf12476250c407812512b64974685431b8c962cc2048c06f19e614741d5859f0d4223dc898809117f6321469d8d170d3241644a08dbb01b2362c617825f168234ca06cc60d0c76488c69c409199e623dc28e87570ade02443738df11dea13b406c806d0e721e0c069801f063503662b880d9225d136e09282010a361bf419c40d980de1d5c2b784db01a616343c187090722525c0e28ccf17010246679806f0a3a0eac2cf88f70c7618a40488ddb0d420eac27686e52b722ef460e8bb118760f74a30409199e614741d588f70ade15c4314863b2606191c3509131052a08b40488a3f23ce035c4c591111406298c56180bb040239ca048c2950a9e33cc28e83ab11ee01bc2cf85e30c5218ec30686a122621d5c278895509da1b945de83dd217252ac01380d901222f1c5f88bd516d204941dd8aa481231cb491d8941127e36ec45894fb0122049464d462989b622622f1c8f718e1167e3ab84f112aa35045ac8ca31e8e30542cf85931a2a1d9c708943f2c4d167e6b888f71a56165c6b3451d8eae33cc27889550ae215bc1c9859f17e6000c1b587830c76341c31485e319aa2fec67c8d392286250c28e8d328bc71d5c001836b0f0618ec31886470c1a0e4c52a806511fa22642f18cf516260ad489795b891fb33348e18ce48c530e4c2b88cf30eae167c5f9800306d61e0c31d86310c1a1a843148a7f1a7634e451f914309da2504adc90fd185e37ac65a462999e615c45f98d1d225e0e4c2b88cf30b3e2fcc3ab800306d61e0c6838a411a3a1cb4350863b2b72178c5d88b6f0c52309a2f1c72d0bc623f40bb8b691a1e2e0a520c75700060dac52087829a3b23dc3ab800306d61e0c0e884db147d343e1728ad091fb1cb447e91491a1b1a446054a418d4218c43068a4117ca339c6538a3f247613b44a095b921fa37ac6144d078c62183459e897716062d4c3258a3f22d62cc427689410d4256e487e8b051bd62c6a67ecc6f2386326a67acc2b238630ea52ac63b0c8e183451f911123862952406ccb90b2e32ba325c60d0c76470c5a8459f99e601bc3ab83931a8235c45ac8cef19ea000c1b58783182a18ec1318d7919fa2e9c0bb859f1a2a38d4406864a8b3f23dc2cf8d2a99fb01bc3ab800306d61e0c56c889899eb01bc2a78f4719e91d9e68a8d4128261d9c6bc4cf399e633f267fd2551cad33f603780c50726153c6c18d3d1a222d5439686970f3624fc49c88b11192358ca70850319d2146c1d590c0956b)) (q (ReplayFast.packedGroup 6 0x104e63f8ce7023a313a1c1cc7b18b20474626427d85a609a61d983c6831f063c13482ba835b0ed413282e50301069639485c0831f06940c781ad057616ac1c182bb0b562ff46a7808b03061ca466b82e104c635140bf838110de22c413e8d2d2bba41c20d6c1a5057616ac13e81ac831f069415d85ab08260e0c15d85950576022c1ea85550b5633743c8854b031e34ca209c2bb034a16ac1ea855503590dfe69e8c2f17f5060e6d08182835b152c2d8418f9bda063a0d2c16100de06b4278837f09ba1a8499a81a486ff1bb41bf8d51191235145fe8cfb11761a6422680a9128236ec44e883308de11c425d83dd0e2614cc6a4437f8dda0aec1bf84510b2a33746b38c011a06098c45d8413120d114622894cc8a67080491194710511114645d8941106616546008d03125e104c82a828904be0afc41f8c36882707d4100806d1abd06b603786ed057605842d585770d4a1bec6a88c891a8a2a245fe8d4d20b2250449c883311b213e42998c33035a335c1708450835b1b0422b90e3107e182c8b99027059e1c74573904708261034a6f81ad2a4d1bee03785951ace30045188c908d4b115c03786ed057605842d583b3148235446448bfd1a9a41644a0883311b214cc619860b204e4d443528d49040216347d04533a8be14cc2ab86fb1a91290615d859500de0aec6b38c0119223514518d059127e22c45188d328aef01bc37682bb0b56163c52085770b2a358c681892f099638fca1f9008925f24bc6004577857601bc5208577076529066a88c891a8a2ff46a68cfb0d1622ec05484cb12822274a8946ed8dda29441d28bc68aef15dc1e1883e8aef0e4c15d8595186e30046b185771a0528866598fce939f24e427c8595054733741518cb892bb35748478d00926b072425a49338d724b3c6de8a40925f02a4681491d8b7a1acc1f745cf8b9e0baa48cc7512971238639192de917741641758bee8e6b1a6449a46fb83ea54822e1c7350742170a37cc4eb0d42124a379d261247a48b45f646ed99460e8460a46e38d7e0ae2367c39b0586199e1318f45105a232427c8918856f1134333839b056d19de03786611a65198e30b8aca8cc322ec6b245c38b7608042e144c38736130a31cd1892a1112566098d77194241f455742b78dda1252136c26d056d17c672b900f03463c12206c6bd081a18dca9343fb844618e4a5241a5834a36f4a0c892f259e222a1e9c3d307f5084e35586132a2217c410983fd130d16164608566892b1be437986fb126616120c7c2e1031d11e669486e31a2d0bee040910b13fd0aee0ea80168547445461b428f9272232449f878d0a0a532a102c8d50e521a2430b82fb1931063e092911c814b1c443c240178aea0aec04582bb092a1c8415d8d47002e12545528191031e05d46ab8d71180a0e9c34c8461154606bc6b692ef08f216844a0893908ae2884419883d11b223244ae86650cba0a3c36786cd014a12ec21884d30c1a2384450820518721f746b48d0f2766185c35e82a31ade084ca5244959ae2301434c80171a8e0aec64b8d570a0a16846908661092a2a946b646618cc632ec3a88dc0892b115c6b88c050d32463c4a08833074e2884a438f6f014235a4352858d1a6a12541ee919e883b1cbc1d2879b1b8224e433094ce802f0aec0458d71180a0e9c4e7841d1a0a351c15d80171aae163c48e8c97075619dc390491d8a0a0e9c3c6872f05d624fc49c89432256232440786b9296a29040ba8d871c7e394c293925d123a0f0408d82fd1c75107615d808b0576163c4e78d6d2256288420e4b2f84de1aec1698f73236d2be61d6838b0e121eaa552c58d15492bde070904d24d9297e30b922292af40342948f26857711fc15d49338f2224ca490c0cf12ae1bf215dcce31ae2351c1cf82bb19760b943a883451a6a14044908da90cae35a4246c6bb05a64ec215dcc0319c635b465d82e516660aea23cc5a11a4103d605b80b101ea4afc23c86a101261232515c75105ca2472510c2bf107e31723d1c025217e0ae23bac71125a51dce1cf868b0f4519de4e7947d1c7d14b687f894525dd0d3e2de821910de2474296834e83e709cc17981f2857735c4977893909f20e041318c04802f19dc00b8773078a1dd40b882bb11c71c841b947738cee005c1e282bb0cee4e940b88a5f002e0f143738a2a857705c452f93a50dce0aec5978775038e378c8d58be88cef005c0e883c50cee167c55180d28cef005c1e2806f0efe246c2218bbf1ad9005e00b84431235171e7238fd701c634ba1ecc01b003a253a1c2c0df15ed005e0b881d1002e44ac0658a5f088e191c8d340cb8d72146c01e88e30dd100f633786770dbd005e0e88171035e005c52f87790ee6111c2d7803d0f2a44ac2e3851b234e182c9698a7d0462094c31c83c712aa29c406581c7070a0f6425840cb969a2ddc2df8c81053230e201ec017088e05c452f81d12256469c31c803d038e12c42909620807b005c223912b02e2146c53e95b514be07448d386390b8e1dcc2ba80cb039600f425840cb8cae37844aa92cf1901005e2a58d6d002e0f0c60f4017802e44ac28d81d110924d2c86f8c691a8621240b8838b1892053c3888af8802f44ac28d81d1002e1dd48d581c7019e15d46b68a210786032a510d29b14420f1a634c1c7058246aa515c5751ada032e59989cc802f) (q (ReplayFast.packedGroup 6 0x197c20d84e906310bee1598b7717ea2f3c613416d82da0f5c027843905f60b5c5ef43d783aa00840e3816d05f60084a109347031e148c0d7858d0bc50ebe7798e470346400217dc16d031e0f1c2a481d5039a167c2c0427d991a3f5c7d3829f1d0d05b60108d9503aa09f4a3e859302da0f0c2f8416d831e3bac0108d950a8a07540e881c704fa4f142c9947d17b2148c0d78269179a0bec9458edd11121b9cb03843702da4db217dc021038e075413e859318fd09f60c78545004207340e8804f0d4209f416b8435213e13b49fe849684fb00840c78545039a071c6de86a103aa013c1348bcd0b1a34a4659883b13fe13b206acb4b1f7903262b58eea80a702447754021831e014c16b82d305b2008402492cf078607540e681c90af60354a4d90ed05f61a7c84695b30f56162ca40954d09da0f5a010c05305b20b4c0c781cd0192014c0ea83c300420ebc0298021295a07340ea83c304fa31242c785f084fb075450986fe8043014c169802115f208b41e1908d219643b4800913d18f908b60c18da118c1008602981cd03aa0f0c16b827d045a0bec1bc838d0716511c384858d256a1f3c36e84e909da00849f342fb942616c2116c05303aa0f0c16c82d31846284c6de858d120e2fa2064d09729362a0a029c18f03aa0734064869f00a6072408587a90b16032434f818f03aa073402981c902161ea402481d111ee153436984e905f616bc6c5822c8da756e4659454d831e348406481d515f201bc02981c9039a23dc8768049259e0f1c34f87a50cbe0c6455b84ed0a8a08c479e92c9041e06bc64085c116ee0cf4244c52f17aa31445e18cbc80a71b0c0d7805324aa153487684888a9b014c50744bd989e309a249cfdb1d0e3f6424e8f4884fb420c0e5405381921a7c0e881cd04fa124c029918b193232cc016802509d24f1c2d783f72c0e4daa249d6091a4613a42d74053831e032434f80532c121aec62e86fc80a70744064869f04fa124c0ea8af921da4d4447b8c810b8216fc5f48c7d1a4a0a74029449398e6120c659427d819243b40c7879303aa07440e686c3035e09f4ac687052316287424491b9278e03d40138025041e343c9e686d307f109f615990ed11ee07544ad80c903aa2be4037834521da23dc0e693c70906009437387a328920acc5554119823a3182085cbd90b3e331a064c1d1039a07540c783c7097a01240e48d43021609f424983b306f224cc91c80c90e221c7408c8bdd0a9a101c2c04933845e4644a4d958909ea1b9a249c3c70d4234ba085c18f03aa12f40248d43078e2f9c0e6849324960ecc5ed8131275a0de4098810b07223bd43d18932965f3e647ea82831c8524ce80f8fc51ff63f8c72b8fa1067a0a641418baa8927063c69088f712660ecc35081c9009207340ea8b2f09264dd427485810a8924ce62c9286897b0f1c0e88933097a341c6398d549a0f0734499827d17ce1b0c0d7848884fb0f1c098827d021619c46834d2f87660de45978c9884fb04c469793ad04f912262448e3a9aab0ecc8dc879506f203d435b822e9a5f04c40148c999932089a499cbe71a5e072c841893317b535163388de89a5f2f9c0ea8d2e9a1f343c3734d43878e024444c87889a5f0acc694c55317d1348635b8c5d23e5343e12d84ec8a9307543ab8091281a15243c4804f1131341635c8ad70dc92f9e0ea858c92b716fc4ad8be895572fa46468aab0b5a3f82510cbe714423b5a659c6e50dce1adcae94c9993fe08ba63fc1af070b3cdc7e28ffb1fc60e147534275a5da09d25d7cbaf033e06847094c7b95660cfc19e8f0e987317fc8df4b1d8ff20332549ca93163a3c825f4cc8b1871036612080d8924b1d9449242758a8e2f6438e913a828b1d5c0a240d587161c441c6827521c64d040e58be901a912265018489187e09046788d890106388a249d2b5092644141c84c73a372441a636c33f0eca4eea635c759045531a63a38cbe98bb1d64a4d95190c6a15ea520c2991481197eab9865e98b34b3c1594c4f86ae4612555cfd3155631f2626c33d137d30be0ab8924983f48e413782b30dc623c25f4d34b10922fa2601d341116e0e34208908897d300bc84a964497bb151402791368b8b07142e2854697b31c043838546978b1284936460b9c7e182c7a94925867e24922e2c71d0a1a17125dfc33f28552ee629c9118928f2ee44a34a1f8862287a5dcc49b09423a725dac0ef15452b9e8a68c22933731ac2ff899a88b70a6419e83bc87af42e422d849100f20f5a116c22f045a009403b80d487070d1463b8ca10b2e0e0a565ca91098a11e623c8cd0956f110c9ec4aa5976a2ee45e2811d17651a9651886a488b7559c22d84909447288c4984aa3895a1ca2511c39b0742288a54cd28b217a1efa31bc5710ade02022e4c6370b9129461cb83a1179104661d98ab7023128c61cb83a1146127a64f48ebf06063b62520c29d1cf528c65ee8be1098a2f623d1c253041112fe15980f1278e46e43d14277897e09da483cfb51ffe0a7c74745c5811e0e240cd41158b8a04523e6c42f0f99051609a813324be051245dc42f0acd1a963528c728e5310dc27d4713a3c21cfa37dcfa31d011a962d58a9918d9122e079848a8c17067477345c19dc23d3c0ce8e3c8b633d545db8ee88aef10dca0f45338fc64eca237c2010d2a0a42228c19d1dfd) (ReplayFast.packedGroup 6 0xbe468545e39ece3cd480e8ff90bae3f822e3c029025d17169e58635213d16c69278b388b272a4c80f454d96920cfc1074549867e3cda29fd28b15ea4642299c0030ee90b6616c86790ce2442c67986df087a569a274c47d0b2512fe37090a488a3394c2288f64897b31e44f843a187422de2255c0f705b5129e5c1874b1749125e1d283a716b50e1621b8384891305fc5c3445b9f7a2d2c79543af80fa01fc1b94385890627b215ac6e7255a1b920c7c0250411060e3368384828b2e1c0bf8b98813f03c4af8409b8eae15145ec8547009e1e2c4cb4007831e027c0a28007078201bc0ea858d013617c208cd3f520ed026e04f806f03aa074400383c1229a026a04fc0070782027c08c87ad05690466003809f078204640c1884922ea17c20c1c0071426027c1e0900e813f2f9c00381d5078205bc0c7837323c20ad40c1858b038a027c8a242b5831e001c1e083c502de0dcc03f824b056a27e412881190bb624c41d742b5856a0acc0e48268832322dc0c8802e87e3290437d411981e2001c1e0811907e21ebc35380b687ef1cfc2a343f1800e0f040788ae7000e04641e084968233001c0b7837300fe49549ec818f000e0f0408c8be702de0dcc03f86a7090609a40e2800702de0dcc12c83c50dce07541a289f907822a4459689cd033e0fc208cc0f10232071461143f1a01a0f5e2d6900a8707198466e42fb89d240e217bc2391491060e5ec90510ce2060a15ecc8f1a6225745ff42758e9631a2134c7af20a24f645ec422d8b5a3fda108c033006e3be2107c3471f5d07ae37386e508761adc20d4119a372046451d85c4830704640c8934b07121c445ee41198a8a013c13a409f8e120e2a049cc7b15663c941a18fb0804316a429988d6800f0754003818f039a07441e18021012601bc3d6858b228a1c240c181c50715024e87680070786024c2c681c51e6e3c148078ffb203e0cfc1828c50804343b400383c303a20734010818f0a4606bc04f81c5038e07ac0378183228a414482e9421075e04645118295059e0af42bd82110a8a271c55b820e8423063c29181af0aee102c107c6a5121507ae8768007078607ac2c685f083d7001ca10809f831e07340e88007078643b4049806f1346060c0e487070e0242349a08021068a027c2d88c8103d647842c0844323562b2c48a41eb831e150c51182cf05a2427c207840b086e2ebc48a8a311ebd027e0c78007078643b4049806f068a07340e889a3030607248469341004231540f5809f23c24f4c22191ab07062b2c55441eb8f5e1a9c92a409f831e001c1e190ed0126268c03781cd03a2060c0e4908d0042162c241809f070632845e0822d2b29060e5ec87132a9904667f68e911e4e390477480dd01060cfc48487fd0ff621a43f189bf271a3e549a88fb6822b402c72881a11ec5042e80e85ad2035027e86581832279026e87680938b1a096a003c26900de0754003818f078e03141d6854c800f07540c7826900de0f1c1d683450f2643b40108523035e178c049810b013e07140e392b317b21514027840b082e15ec11880070e3212ac2bb84a708c21a9c3d4809b0d0a11f40f585e9144204541078119194230bc75783071e19083e7708e8b1e46312c71e4119891214bc1ab8118822b3cac74a8ef31896391a003c1af2b6a08bc2e382fb000e1dc43d1845a813f063c01082690126042c2f181d500de0f1c1d6834521da07449a08c810b7e170408a8915041e05240e48211013e14240908d5320e61504532421192621dc416184bc841f151455181ca822b16b47b38e55033a3c02085c3c7075a01bc3c981d127fa29c49679255278e46e464393410d4e009417b90ab045e042c53384d92316083c2bd410b8d4e1e4c25891470a7e1e9439e860321e1024e0ea818f04d201bc1e383ad068a43b40e880210a4606bc049810b038a071c2a287291596406c4858fdf053a3a8a085c3450b822b2c48a8cc9253211145ed87a50b160fc4108838307ae33b4297810b02290f5e1ab84888127178c0ea826900de0f1c1d690ed03a2008453891b9278e0bdc0498025004e495496793fd031e06bc1eb82b3097e1b8c9a8894d253243345968383024a14ba1ebc6a7259e1e4c2918be90a924d44113822f2322433403f92992162123c1fb8c9507ad15263c985230a91178e13483c7075a01bc2a6c021152115262a98dc9191a1e9450c84870a7e0f5a134d0ed03a207340ea818f078e09a43ab809100a6244c3c487850392411484f8821090a093415985532afe3e847828ffb060e3062134d0ed035e09a40e281c717ce407c7828fe31ff63cdc1c2824100760c1c9a88fa088b713b4867426983aa0084876826917ce116c41f901f17b63f8c7b58ffb259e09041598c1f1d4e093494c8b2b19e1116e5f3818f04d20dd40ea90ed03a206bc80f8bdb1fc63dac7fd8c5b259e1c7475380df053a4e845f487e5181221e4436845b1f8913b62d684e98d92410224bca13201d096e7828f6b033e403a107c20f0c92096a24ac157177d0f5e2498fde82db008c9e34115892a33b2085c17f0cc1008601081c5031e05b408582d705b207341e187ab17b21cfcaa6410b80420f1c0b6869f031e07540e6810b0f5201bc1d681d1229a162c34f810b0f52071c6de8521022a197c1eb8319156e151208ac69f0f261d6435b811487af)))) (q (q (ReplayFast.packedGroup 6 0x3ac0e4808517ee00c44a886150fae2014056818b08c20dd452096568c2b10bc0468f19009616ac43e88c10f9622ec118843520da3f6c7f2849b0c2a1012010c4a10372008229bcf490b6a3f7c2d592cf1d0e2a542508089037202fc3f3887b0b51023e0468f190b6a3f7c21785ab0a6e03c49678e870942023c7a480b783722bdc23080b6811f043c04781c5032914de0468f1907a616fc1eec10f038a473a1e9c08d1b3e3c62046c5ab0df23f7c1e98f4902063f8c2d98fe1036a14a40ac842f1d3603344b687f70ff61fd43ea88030fc60f7476b95a30a6e38e49e48487011a4f14534453782063f7c0218bf7010a067495c93590316460c1ca835d1fa20f047e743dd9fc616cc7f0852907a63d2408181b5019a1fec3f185ab0df23f7c0b4848b0e0a38e45fb83dd01d62f1474343dd885e05640218529019a1fd495c82310ff622544b683dd08ce3f6421a906d1fb63f9424d86150ee90f76118939d09ae3f6c310909f1fc90f4e7f194551dae0f747ec86f91fbe16ac2d98fe10a5210bc1e98e87152a06fc00589091fb61fec9e2889508c24fea1e9d4551dae3f7c0e392cf1c9a500471c86c109322fdc29b846107a6065c8a985908a6f10bc29480ff09a622943fc80cd07d707047eb43dd87ba51541f595a30b663f8a1f5d4551dae055437c8fdf0c9616ac3a083eb259e38e45fb8fe30b6614dc7f043eb8df23f7ca2a8ed702aa1d043258429006e010c2d58a9509a6527c45288a304621fb44438b3907d60be40ff92af1efd1d0624c94010e2b1284743464b88c2119c32546f98b6a3f8a325d47d1c71191608481c721ed18462168fe48b13118423392751fb1063e59c82f9031e02c229bc529222d143612c909e85930b244fd450b8c22257a25ac1d903ae020223dc56b096903265c880c9173d073e28586470c8a11ec286856b1226073a286c8eb08f711ec29b84b5922615ca23dc4eb0b12143423d92cf096a4f522c4c4eb0b7214de286850b0c8e19149e9856b122e4f52286c50d0ae514d66168caf07762e42286c50d0b56245c4898a148a1b142c31d85b308b1142e2b994f109d600f428586f900ce01a4035920c8a1753c41e2916086db02443c340718a6e14d4285850d0e2a15bc3ab857100e202442b58523093212bc337868308ae4144563858920763f8c81a902b1e6e1d0432580e71da600dc44b8adf046201840aa81571e0a3fec1b6949895bf0124075863695a7426c0f490bf2a4d2b460de8347243a4e32565c447109602024f6ce7f0686399a3a7c74f224525c612489708b6316c448447358f1a1cd2489c04b1e75218e69a856b1a7d081e390800680db081c036464f979a56e425489ec820b0b84131810487f345942c384eb14da1cf422c83f90dce1adc9e68441004e193c03b80b085270ee4593400d867e055c149829f10c61fd440f800d21c9242e485891292e34a2c4b8486b991a3f5a1ccc72f07324fe4170886a8d5b1ab447f4abb80061d5c1b591f90f0615c451f4ab79b1e36ba25ac6b9096926264c4943b22bd2ace1259162955725945d04aa99a9a2e8c2d18d629547168c65b48dd960a23745934a938c4e29d2546c23f1f2929ce1ce8b688dbf1a7467986de844b1434112833694c34d541974665830a1cb417083990f36005449c8665242929060378ade94772d7c5b08b5d023a28c60378b64944701bc937448982f2122250ec3831a651d260bc817f170904e609c8748943704745ea4a1585764f520b0c5a5166d03ce0b080f2941f0584aab453382c214ca506c161177103d60b080f48553058415449df82c2277a04cc161013107de0b081f683fb05840fe49ff82c2409a04bc161012d27e60b08b1093e30584506495582c225520a8c16102a127b60b090e093b3058453045fb82c217ea4e3c161285d26be0b08e7c934705849cf477d82c21df24cbc16125a9044e0b08112932b058496b447782c211da48fc161123d04360b0810c8d0b05843424915922a2e9a4b9c0a9181d25764b382da92b72c0c82c8b16892f05e45bd43a191ae2bc215bc17f056d04ce09983a116cd04ce003849680fb04cc09a802b00f9254e6b185a31a9901f603e83f292670eac7424927874e249a0c8d34b0321249e1cf8b5e922b35442d18d66922733ac1cd8c10920f0e9c5b446fb8df62c0a266c72325be24fc46a894111b21a2c4968ef7143638dca848045046a1334483490b874e0e7c5f146398c721d1c45b490782be1f3242ec17910b923ae2d582ba91af2cfc2d18b46916f1aacae646718ce250ca3c5c24d162516765bd8ba506ae2e0a28dc59d164d029638480a481930f9474b40538192014a19bc51b066d1ca603e878a8e33055c39446db8ade1c62136c6bf04d90fee35f83fa88eb11d436d483b806e4a12020c04114291f963a889948f9f1ccc47545138f1a144a251cad3094503a62c380e88f5b1cc44ec47a98e222a323c5c07f12a51dd621289268e5308dc53943718d260dc238ccbd90f151c4e39889ae833308f44b940fb81f6110c0cc470582d203c49e846fd839247d237dc39d15a102462b580908dcb094c19646dd8a561272095c515025505ae0b587848ccf0e6c33346d395763092245c01d00ce04ba079c0f3091602da2bfc59f0afd1a9e9458af5044d1a9630086fc8cc317cc9bc465f9c8e3e6c1418fd68c6b) (ReplayFast.packedGroup 6 0xc8c7d380290efa04349ab87590a95018e02d81b70172072a02dc0571fc2016c0e38e8700c63f7c54a80571fc206dc78c800d10123f6c02784390af5018e7eb81c71d0e015c7f08171036e3c6400680f9088629ec0408fa705660a7c6cc4057836e3c6429481af0042015c7a48103019a1fdc401807b1fbe018c7eb81cb07823f447f1837705024d3471c406380c63f3a03dc5290b5a0e3a031c1b71e3214a402b81cd035e3d2408180cd0ffe22ac0ac800d0042074403d8fd707c616b46368fdf088a3f9202bc1b71e32071c743805700b2017c031816902de3b5c7e784bd001609142f98fdb1fca04ae0f493ce80af06dc78c852900ae3f3c0b78063a8aa018a03dc54f002e206c489841f0101018e7eb81c71d0e06dc78c85290a9e00340108ed701fe018c7ef80f90256020453d89131f4e0acc14f89ca80af3f5c0db8f1902b206bc010833f185e0504b2587fd10d20d7c17c80071b2a2f5a006c1af046208cc1a880571fc2057c0068fd7036e3c642948a21124a074a006c23300ae3f840af800d1e920d4411881af036e365478c8cad05f214a4370835e80b74e8c76b405780f601fc0108581001a3d2411993a31dae015c78c80ff046206bc02d4057801a3d2402b810f065100360db800d02ea4b3c0e5405b8eba3c640ab83511fae32b49dc8948801b003471c808500b6118402b823306a208c40d78021036e3c647eb8cad02ae040c4a487fd0fee21a43ea835f05f2001c0568bf7095a31c2006ce3900b608cc11881af1d0e06dc78c8157020600346c987fb058100360db8f1902ae037403d807700fe00347ef84311fca16bc7d3834309424e1a006c00d1fb211f47f1400d801a184202dc05b1d0e01440ba83e724aa38e21f3c233036e3c640ab80770042015c118807f035e00c406e83e71fbe13d424c93c527663f643f0800d0c221f2a1f3c0dd014200c411981b71e32055c02b8231035e0f9c3dc87dd09422a021f3c429278a3f6202dc05704660d44118807b035e008492589611c723f7c0188bf7036e3c647eb8cad0086055c08189490ffa1fec43493e121de0d8c7ec842f0eba55cc7f04057835e3f6c02b83e71e9208cc0db8f1902060fd43fd87e300b638e47f1924b14ce3a1c9ee8fde80b70f9c7a4803104663f6c0db8f1902060fd43fd889302ae015c03b807f0042108402d8bf709ea126429884011da60f241f98fd88843011c118807700fe008452490ef1fca109421084231fc23f647ef94130c7e13f21fac1b71e32055c0d7931087cf015c7ed807b00ee00849408e39090a109421084271fc23f647f295730c86504a02bcfe31fb6011c1198231035e0fd471c8031036e3c640ab80571fbe2fdc21190ef090a1fec7a48103058325247eb4057846606dc78c815707ea38e401884611fb60d44118807b00fe06bc010847d1fb210841e584851e92040c2498fd70a62252402b87f70932220466483e705823f84ad1964b026a0be451342c180f601fc16085812a9a191c3ab8782892710840238231004243bc3fd9381027a3f8429182c0890b08cc0db8f1902ae0d4411881af038e3a1c65680dd1372129495243f588c2120c2438fdf1fb23f6c1e58233035e06dc78c815718ca0fd454a81c7151e3d221fac047085200dc11887b9111e223403d807f00424f94a4f883b2c8508ce7e781b71e3209447bf807700fe01ec8538fa7078242741b38fd1068e001c58383091dae210c7a48c491631003603d8021225e01ec03f80f90b5e3e9c0db8f19035e08cc08180ff1e923b5c0e38d951d0e3f5c17c800c846706bc0db8f1900f601fc07c85af1f4e0d0c1298f7f03be00c40ab8231008604ec3fe87f7104e21a411989bf06be0a5476b82f91b2a04c47a48023010a3f5c3da829f07963a1c28c8fda836f008402581631b3e3b5c0db8fdf01f236e48978f49039204040288e870256020411883f51fc612142c043f59dae3d24080812b1fae3f8c7f083f51e92022476b8101035e00845338e3901ba124cad184c988fa162a249c15d02524d7c3f484330fba3f949c685af1f4d0fd62df8a671fc504ae76b841f088610f421b8fe11fb2568c7ed815d07961294292840111221fac094812b07a70be400341d384a63f920dbcd9f1dae074c1e08fcf02b63f5c1ee8f490066058c0258021036e076c0d781c900a23a1c54a84a124da1f84432899d1fca0f4c12682531f4e31347bf43d3810241b484f844709263f6c2928fe0836f367c76b81d307823f3c0ad8fd707ba3d2425d8033004201e407580f103a21c5474386d71c7216fc0db927f15d22b942308467099613247ec8aeb00821e8435c85f30bba0fd20e9cd9f1dae0f747a48fd1033e04047eb837703a606bc0e48e87152a0224250883524d9074e7e883dd1e92058c0a5811107163f5c1bb8d9f1dae067c59340b79b6e02fa047c4450b5d00860108fe2811b09145244021804216cc7f04021811a3c642da80210a4614947ed9355011a3c646f18f491fbe10bc2d58ed702ba023c71c80f1259e3a1c25080b6811f00cc0468f191bc63d247ef816317ee067404781af03a607240288e87094249b49da87e11fb21f2c1188434811f02349298f188043023478c8163004207148434021811e16d429b83d31e9238e43b7808d1e32058c2d58fdf085e3b5c0ae81011b22153cad180211d0e)) (q (ReplayFast.packedGroup 6 0x6e391868b0f3224fc46a894111b243f42de86ab0c263bdc49687471c6e542400d81b70d96057c224944111b6207c14b81e50435006e3558613116e4c84365400d8092013c00684b114c602ec006c00d0035007698e9382801b075400683d900350036006806500d613ec4bb806700ca013c02481db000e42248d7401b8036019c032806900d6262a00dc04f0096006c2a28a890b462a6a00dc1af00ce01940ed85b70b66012402784b1128e298a006c00d0036012405c85ab08f60aec025801d0b6e16d479b811313010076027800d009244e402780490cb6298a00dc01d00ca019c00d800d009e0124034806b1512262c89c85a714c50076006801b009e0124025806b0a8a44e49ec85b70cb619b44bf401b83aa00364bb806700ca076c003801d003600341d5894e801b019c03281db009a012400f83c50566003464689dc803f007c4bb8071031e0e9c4de418f809601340248093138202e4800829f1f6d02ee02780490cb5007e00f8ad9075a49c43d5870912ee001c1d689e50715007e00f806f15b1007e00f89b5003a006c0cd801f268201c44eb8977003628e41cd8265003a01240c9898302ee0ee423988711066063c526891714b602ec736418f92ee019400d80b1009a01240548f451bf60a6c70d401f80e226f4938806900ce0dcc4bb801d0036001c0c9813100ca013400f8049016208240c7839b049a27044bd89e1077220dc1e18cfc849b25dc9388065003602c40c7839b00d2019c1b9801d000e064c098804d0092012c04983c3049a33f44ea811d139109361db83b512f1063e034806706e625dc00e801b000e064c024804b12fa27145048a3713ce0eec1ab818e82cf3edc1a18fec82a31a4c1464113809e012c592407582ae01d2076c25f123901c602680492b51004e3ac86bd21ba48a4a8c824d088e004c2b6837b09c2020489c84af01da2912009c0712c16059c91494490eb21af4a8c9229088e437412680712c16059c04086310ef20c940a884df0026417c96c867508ba117c0898995065200bc17983e882a312bca39867f02a101c6914844721ba09343ac86bd2a3205c4a2480810c6201c426f941e80e31c1c03884b086f748a422390dd049a1d6435e95190ad6457c2b6922709c2112c04084af09622ae433780c715824a2c38385e886bf332c3ce43298006461c2364325882e466a191c39f19964b8a160c263073a14b41bd4213842623d448880cf058238dc12e9650858316f43558613042623cc47a890112221124861428d8a0611348cb4281890e29da119c0eb01ee139c35c807700f20ad420b898483a71b043df41b784820914366418f9e963c740d88e8882c31d3c29e91da8287548c3c441418d2e2faa086c2f1065d02e605c806700d601a403291fa8173382405c8e8b009a00740868e6522ea0c7c18e8e791d220a1c1e28021056632344c7410d81723a2c02683c1078a3a4401082b3034632344ac40b98172122c732804b1cce043402689ed14ae055c73f8237119902e600f806905f202e41048e7881730be405c410d809e3a7c02585311ccd02e6033801d0bb101d611b83432855018e5788161168d010618f9350804300840db83eb1e3100860db8f1900c63f840ac8043001a008403a8ed702d22ca493d912f1c72036c0758fdf00623a1c21780411fa20f047e78fd7195a02e46ca81311e9200ac07e8c8321ca31b424c86b50ff63f94a1684bd1b2502e617c83250cc10106010800d00ea3b5c93d8b291c720e4c02081a1287a3d22020c021001a01d476b8b291c7249ec0758e870106018c7f08169225e3f7c2178031036e3c640ac8ae915b6010405c831f1f9e12f412281e91fca04343ef87d50b124faa05cc021001a05a48ea828c80eb008400680631fc206dc78c80751fa202e471c81a315d22b6c0a082f9060a3f3caf8909d01b603ac743808315a24d447d3414182362b748c18bbd0aaa2bb205cc00d0042027c1e38075836e3c6407f811b0066003401091d500c63f841e08fcf1fae32b4636894912f63f943fe87f70ff621a43f589bf1efe02e403a8141031e02c4ad18027251d05061e081b7195a3c6407f8fcf1fae25243fe8869137e3dfc71c81411fbe074c0a18e8683a706dc78c80ff1f9e3f5c4a487fb0fc6020c06e8ad11d263e9c14a928a8287003401083c1036e32b43e080631fc23c646e58097095a15142948b7e828300341e081b7195a3f3c78c80ff1fae25243fe8869137e3dfc3fd87e30fee1f5443c80631fc231b47f2803302b2010c21780e521de12f40f4810d1d0e05047a48e4d052a0ef41ba8196828316244b5410d81064e2c7498fdb052a30e205cc7e3001a00843e091d5036e3c640318fe102b2010c89781db270a3f7c06d80eb1c7210bc74390ef01064e2c74984bd1fb60a540f48c3880c706dc78c800d0042372c0b880631f9e44bc0ed87c11fbe03ac0788e871c7227c476b80ff1fae25243fd87e309424eca031cdcb004200340318ed702e206dc78c81db0f82027c84e83c101b603ac71c8fd11d0e068c0418adb0b022b441b5806f1f4e2a645024063a5761df463a405ba59a49b202bc00716a900360db8f19001a06bc0108dcb00ae3f840b8805b1e92040c0318e87009203ac009873f01023f7c7eb8fdb087e14c47ec93ab112e1ffc4a4890902863f3c76b83472576) (q (ReplayFast.packedGroup 6 0x29c056411f84c60e5417082010d2a1ccc557913f031202b2055c503086610b422440a7872a021422a848a80c3172c008852f0a06001404387330f1e113434983e5028e16ac0558201211e4fbc781871311da00c40538433113e22d42348fbb040605044ba811f00c21f3c45585270ebe22ea0a0c243048a4064593411fa7de23b445a8fbb023e1ccc1018693089a0f9444f84690a06080438984331e06029c76f80850062239484785bb2572018440088a902a2135430b86c92a7e17dc2d18263031502ae2e580110a5e0f94349844d0a0600140438733136e26ec0ff8623182a1e6c0a0919f015507fe0088be50b9614bc50d81f980de304a0a3c60d03f230140a3859717e20a9491491b30e6e18343ab9229181a183c607932f01221e020fcc693040207e43d6847e83f3080434994950f5a35c20a3cbfb182a42a460240ab928224fc6dd889d116248442388ab1040607fc042843101ca3632008c5cb0022022c18d4011810e001c04586ed002233e45f78b8d1a2a049434a81790f92463a008c6930022140c1f2908f233e3052008cbfb172a3504054817906b500160438005028e33e2002c011010e1ccc2dd878f089a0bac28185d307ca3e044c6895f11ca23b446488b5296e3eec28f8085023e00142d185250a4e0f3c42382e105c625d4aa440058f1e021c00882eb0a063e044af8733089a4c4c07284cb085e263447288c9296e23b445a8fbb04060f9428f83ef023e02144778857117213042e98689015609ec9ac87d70fb61f4c43e887710fe16a4ab181f9000a003c40987cb080a502ca88821704d507e60fc86f7060208520fcc7330b76211c3b183a912ea0c2c0fc87b684f70bac0438503131a23b445a83e50a3e172c13d8395063609fe0458b2684f70bac2818087131a23b445a895f002202ac472878f1f7609ec39985bb157e1d8c423427b84021bdc10ac2fd150d02ae3c785031f02257c399844d26260394265842f131a239446494b711da22d47dd820307ca147c08f80850982174c2dd8567118a22f445f88ab111e21fc3ea85a9015606ec0da821504fe211c16f82e304f610141e78a170f6509ee4c688e50d1209ea13fc98d0ace231447286890dee2afc13f875304f71aaca05827b29fd09fe1a9897527e1085644788590d1209fc3e782ff060a502c3a9840506960f3c02287b3042a01821f7c3e50d125254b3491c326b21f3c3eb85270b090bae00880870b962cf40038b9505d6267c6a042eb967a05e43cb82eb0b9e16444a084ff0a0a23642cc85a51a5a345c1308d3b1a6a34b453c8689099a4b94431932684c3004c98d4011810e00441308d41280e2fea130c9ad0023021c0088147828e34545988125011633345168bee828f501c5f740118a06021c39985bb0f1e11341f286931f0226344af931311ca23b421785ad119222d4a5b8fbb0406147c042811f028e2a8400888c3100e206c2d1852722a2062a0a3c087131a23b445a8fbb11ca2324a5b83e50a06147c0a3826103aa2bc2130c1af01162ada0a3c1471e8d054646494b7089a1e3c0a8401181ca00c444a87d909aa02ac24f849b11fe0f3c1308010810f31bc6428087131a239446483ee82a3169424f818b04c623fa043cc6f02a2321404388cf07df52dc58b81e1800e125a043c60d0b9632144d3869307ca11344fe8a011b7622749088469246e08fc072843107de021c32c81e1102e20643e387d7040602ac4568007119257fc5bd43ef990a0f94349889d246e113423480e5097636ec90885ab0b96269c4fe8a010b760fbc36286a9093e327c26a8afd1016228c65187d5218e080c45688b1119224fca47879b050e4d62101c50307ca3eec0ae851683c3078432c820282a332142498c6f192e165c63b85030b96269c0a8895f0976121430690a9193e20bc651449398de321464b85cb134e0f94226854f2c9615446508c890eae16b4854871b245e328a245c50304c60b84a288380890b325c2658c6e88bf001c59e445788ae27fa22ec8cb059110a621483fe8897065c64044498e62540428b4429800e15d2210cd4507c63bd20d2cb3d0ad6153c210842908922d5c5aa8b590e4e2d1c96f892d127e24e45a988d51192004c59b94bd163605d40d28721162d112621484210f2a15b42b4856b009a112459b84e305361ae447b8a45095e1d0c18d82ed141911262148b590ada15a4026844909d629b45a3819b0d521adc2278b530b7a1834b018b05163637ac479884f160511262b68569089216dc0cd4449967a2d1c2818b310ad2153c306895f16a218fc1fa4429811610862b58a548027105c009400d801a2b2a1fac00d09690fae006888487d3003455d43e7801a1b7a0c8c00d032103ee00680fa85b3003416c43e3801a13921ecc00d0b910ef60068636877300342bd438f801a33ca1bdc00d16150d5e00684b28653003453242f3801a15ca168c00d11310a6e0068992852f00348e4428d801a43e213cc00d0a1109360068a7c8437003485941e5801a28fa0dbc00d04f1066e00686e88327003447d418f801a5222089c00d221d0276006809c81a7003483640bb801a455205cc00d20e50206006913a80e3003484a406b801a0b42034c00d14b1019e0068bde80cb0034482404f801a4412026c00d221500be006802e809700340404049801a034a00fd1b92569) (ReplayFast.packedGroup 6 0xf0c1c4838d28061c4438e854727a9047e27581d9003e001c3ca88cb01ea1b9c18c8603279a00ac8e7811e81eb001c3ca88cb0d424f1c9fe91b9004e008c8e780f503d6047e2a293d481eb0f0c1c6401f89d61e542d98459003e4f1c66c80f48157001c00d80050b96163456a82c880370544055814100de047c00d918d1b05006e0a080ab00de006c0a880a70a06172c4d38143028d047e00d815104020504053811f074641644a0893f106621447b7825f184e0b7c19c8b04823f02ac037801b02a21a540a085cb014e360c62286af023e35c40c48d7f233a52cc1ed418980de360c2cb8d2b031224442ab860d21f5062603785030f1e0784662411f81560014a0881510282006c053811f028f2c145aa8b591952051c4ad411f8d2a140c2e589a70b761e3c37681431b063114232825f21763314418882d023e46740f08d2a82870494100940720b20c4c306893f06a222c40a141518156006c2e580a7134e0014607868902a2504460a8b03000e463c5b4818b17a905460c481508317140c3c7893f123249045fe8c0d0b4a46c45f840ab8156006c0c58d8316aa4304348918f074a001c4a18ba3101e05e40d3418b814e006c0a080ab03163614621945f1825062e28185bb0f1e185c4948c270c2e1e3c2dd85031252331435786170f1e16ec28189290d12172c4d391bb121a530c3818941127e0b1c1628dbb11b222c442888d5040a1b2c0f18a1727c2219c0c583a51951062e37b818b0a2a1d8c186418b8cd626fc3754147a8b61192055c0ab04fe006c05580a7000a172c0038125011633a467681471716065c30b81870b0e3acc7b494dd0269061e2cc8ce28283050404580ab19d2050400d80a70a0616ec3c78be500de33b452f88e5153e329a0a0c01b0156029c0a08ce9028e33bc34485030f1e2f943119059280e005449f860d0c1e113c6738cd12452329c48c8cd6828f2c9c0038ab68283079c348818b0036029c0a08175028e061c5f8414782ea1a4410083a320b2005449f844f10a2051a0a0c0a703ce1a440c5801b0b96269c0ff879b127e214410182010282051e65782df06722cda0a0c01b014e062c0f382030b96269c34881ff0f3624fc28185bb0f1e169410a8147028236020a3c147174a001c5ab4215a80e183410086910f3624fc428826f21c60e4438482dd21160ce41a8836d0cf5080e5f885a502a107fe1c990e2830f52f44688943030d079e0c58d2b16b2001c19d418b8036029c28185cb134e00142dd878f0316360c60a8cc505be079c6bf83db1b4652c20f3cc150a0616ec3c781e70c1a488c47293291aa246c413c8d710b322e9a0f3c2df182a140c3c792291aa21d442e18b5883c3231c48c92232aaa35420c5c01b014e140c2e589a7000a1e3c0c5820107464164a038941127e18346dd81ff03ce52bc0f08203197e46c4551420390a20b7c48c833916a646c459f41e78f1e172c05389a70a06006c002818b20b224fc4a08dbb03fe501c30681e71ad632ec91489191a8d079e3c785cb014e269c281801b000a062c82c893f128236ec0f381ff87b6490466041e7800a1b042e584a3014e41644a08833280e183449f83a304020a5428184610f1e16640f08007107e033c15f858d051232c473b41e197062e8448c9229172d062e22b86870a06172c4d3878f17aa061c49f891924822ff4606827923622da40c4c5991809061e8c7895a82a32da40038b02828f140c2dd878f0c2e24a45ea94071989050654b8cc08037006c0a08c968037051c64f80a7000a006ca0880e916f62c5c0a88c50830b169463b415183c2328c3448bc70dda48ec2d280150b46250463b865d191243f436091b122be54a464e401b80362dec074c007162d006e0d78ca1028e327c4fe8a01014e140c2e589a7000a16ec3c785a50b4631dc64480e90d8246c4651915f193a2b3c1fe801b0e8e3bdc49f965d0c71051e0558c61193e029c0028c1d162e050464b808b19462f1c0038b7b247616942d1894118ee322487e91b1193a51646284141962e001c4d2411f8f1e113c35640ab86ea029c055811f000e05fc5bd82e1072e018449c9143174e01bc53f411f962e029c2dd82e10b96269c1ba8b55023e2e043448b590f3624fc2888941106636ec4ba8b030402098ca03908b0582297cb3183990c32186c0a8411f80de1a32055c0a7000a061408f8b1716062d541708695072a098c2cc80ab07022d3443894111b76297c5ab411f86ea06bc0cb8185014e001408f814113e616640918c048283047c1ba81af032e061400289a90247161c7b5411f9b420dd40d78197030a0ecc7aa40ad80de2952055c66516b1018646484f929ca0182053c5cb0a5e029c6428005011635045fd94070c1a168c2d28d2d1a2e48a469d860f21d634f2053c45f1729021e281851e80c3140ca9e4011ac1a21d42834005800a021c39985cb0b761e3c008852f0a0601845298a4f17de333434a820105c20e5413189f3015605047b796630522090c08f80a7015a048c3eb8311155e208c429884d030e36ec27c88470baa4bdc1ef87b703ce0d2414c814682830e5417082010a061ccc418882d10a2210427c830b25ee0d04655411f93e6098c1ca82e104021a5428187330f961f5c08f8141052220c44168851108213e418592f70ec205461a08c52828f17b410f414193e6))))) (q (q (q (ReplayFast.packedGroup 6 0xac2308467200a01f40fd80d3063e2a34808402b80b24034217800d1e4e51547aa8103005602bc26b8957114a06d458e40af8b5a4032015d00d0b5a0164806842f001a3c9ca2a8f55020605a44ab81b500ba033431087fb2576404444a802b0a1a4e74803407ba8aa01ea042c5b5225d01ee03d900502964034215800d1e4e05642918f55020606d406687fb0ffe2254455815d1036403c2da900b010a29dc23093fb042d02160a5900d0a4600347938f55020606d406687ff1156056403d90050856057440d900f0b6a402c87692bb0fee1f543fa80431c82021423392b901ca00ac057831f078a176a0aec523029640340068f271eaa040c0da80cd0ff6151403d9005085605640b480430b5616b4807900b225e10dc1dc8a67046239044b78d931fa23a440268bb48297016c2b4900f24be41ac2c6405b9bba016a03dcddd00f610fc02dd00f02d216cc02d407b801a3c9c806854507a2052c8078dcf28aa402c7aa81b500f5052e0a58e4105020c9c2dc414b8b5600345ec8545201a148c0b48f271bba51549e28f5508c2040c0da80cd0ff6225480785b52016268c21780e509a61d6499b4107a022010611f82391f2a01047db40bf88c2162a05aca250b19016e0e78954801b367c006900d017e402c21785ad1dd2041c05a8e910942016c0d781c51eaa2edc57b80c188c2495202dc0bf201602d4748800d201a16b402d8b9d0372085202dc0bf201602d474884a1001a16e40ec805a816b041c77492cf0295016e006900d1dd2057401980bf201610bc2d6805b0a46058c6ee80511d2203840b68e412002070c06083c501e63fb433481e12aee1f3488b8245046e11848088fb70bf602d20f0c28b03f6478c7aa40c1a002070c8068ee902ba00cc21785ad00420f1c14e80c112d21f8480888c1052e55dc2b1416d820e3ba40ce821482972edc10a4107820e07541ee8f5515e206ec8004107801a403405f900b0b5a2d3205fc05b001a403407c81e702963d5480780bf0392052495d8ee9017a05740808d35020e04a43f6816d1432390205fc1e7017d0636256900682db06bc0e480b71d21052e0f380f91b71016e02d9252817f058c897405b9bc63d54006900d03923a449aa8ee9201e23ac02d900b01f202f405f810794ce2eda05fcee9020240340ae8089035e04a43f48801043d02f6abb8475087a11f442a84f5278a18a205bc0890fc220149d985970319016e2d68016801b0034007c5b3201d00360b180b7020e00340a4912e801b041c221885b07ba3d5405b853d0a76148c0b1814b03923a44800823d001a4aec774400d9d2202240d780f90886401c08d805b00420a7406f80bd001e1f8421387ed20220f8c00682531fda001c9bf8f9480b7401c12a824d14d62a0c033934f1fda40447db913d067a2a2a007c0331d2202241188047017e016c3f0800f0f96056c7f6825904aa092c80883f1043a3eda083c3dd1eaa02dc29d90070a46402c2118107035e07240a48e9101c24f7424e805b0fbe40141e487d5201e4aec0f08ee91c8228cca5f4107816e14ec1ee90072016126c7aa900103762e4408384b0816f058c0a780b723b5041e0758dda816f378c7aa816d1c8202140838ee9176e03f40d781c91d22037405b423d8932129440e9006816f2d3459f859b0b2a02da10fc18d169a165459f402b9fda08dc1208245047a07ec7db8fd120223e540159004842b0f747aa41fb9fda08f40fd8f94811b03e427e924b1c8212b480385310086040c0da813d0ff6087c7f68499095a401c2988103036a04f43fd88931da640143fe88450d86492c800808d0de24044213840107920852046ce410062008407182410bae023416682f920220c3c2ed421f87c6019480880210486306a0a9c15302ae012c7f682510409085e9678e9083f73fb411b82451f6e07ec8084215887a0fca102c24b1f6e01fc032802123aa0d9c003900105322c1415992cf0407176c58141ff9dd244f419591d5035e001c8c140758462019c1288253048e00847f690111f6e10b41a18075143e038c80584831c8107be178832c83d71094215900707a24012015c1eb00560f147f641eb849a403407b824f02d2041c0848821013a3c9c7aa9323200e402c155852b1d22315c24e402b86a2008c015837b26a1079e2da900e80cf093c03341e3888616dc48d41e1890e0d520c5d381096e062a0e7c5790eae16020c5c52b080506261e885f9256e4f3c2ff81ef21321a120c2c25701a505462d98dda828f0924033405b894a016a0a1cead037e3982093cf25037e3a3208fc5b509e501760818a0a8013010c11e830706fa049c02e87ef0012446a07acb510157007c5a340a79092064200fc0a7003e02ac002801b014e001c00f879308b9007e2e580050036029c08f9481028243b4053801f1426001c42e819701ea0ecc758411f800e073c278845c814f007c5938b1705c2006c05385030b96269c002878f160652041ca8c71039e2d5c08f8b59028343441e183f8823f16ec849940721161d84423401f803e047c5ab808b16b2029c58b85030b761e3c4ad893f152e2c6a08fc01b000a073c045858d003e006c00285cb15aa31c207ac007014e04940c28b7a803f022c00d80050b9602ac27581d903ae007c07a811f0cf2351444593310882013208fc0070f2a232c0ec801f023e) (ReplayFast.packedGroup 6 0xde22385ae801f04040ce87f08017002c0078e9101ba3904070900b14ce403a007d2cf0016003c0068f27006e3ba472080e52016255c0f38055035e071c7aa8bb7201e28bc264957680ab002c72080e31fa20394805800f001a3c9c6ee895703ce0aa45da90010a8a07045cb400b801e403402a83d700b23a4402a85ab001e40340068f27006e3ba407f815500b6002c80389572ada033480787f70ff61ffc07c80bd070a1fac4558a2f0b62390402f856505f2364c1ae80072be23fb2005c0591d22003c806800d1e4e00dc77484250015016e24c80591d22003c806800d1e4e00dc77480ff12ae55b4066900f0ff61f8c9d98a671c81016602a85ab001e40346ee85ad2016019402c841f084a063404b405980ca003c80680550b5a402c077900f001a255c2d58f27006e3ba40aa80330086377402c9577087a11f46e7805b012e4f141e487b9093246f48034059801e403402a85ad20160194077800d12ae3c9c01b8ee901fe0554019804300ce1264256900700b23b4c802805b00f50166007800d12ae403479380371dd203fc44b87ff00b1019e01b8ee9001a3c9ca0092791eaa2edc0da8a2e80cb003c80680550b5a402c077800d12ae3c9c01b8ee901fe05540198043035e03343fb87fb0fd6017c877805b200a55dc96183d30251016e21e805a80bf003c806800d1e4e00dc77480ff02aa156402f812880b708c40fd816f00950156007800d12ae0154007900d001a3c9c01b8ee901fe017c032805b1d35019603e807500aa017c03388a5001e40340068f27006e3ba407f9577201e016c4b6964b0b6a402c04680651d210236007900d006e3ba40068f2700164fecae3900680cb4ac4032407d80aa017c007900d001a3c9c01b8ee901fe0554019804300f71ee43fa805880eb015402f800d1e4e00dc77480ff00663fb403a8495200101d67f6800f201a003479380371dd205540fd90052aee158c45e88bf0fea1fac52b83532585017e007900d001a3c9c01b8ee901fe055402f842f085610cc21281eb20164014808900707c63fb403a813f0ffa1fdc43487eb00f644f459c855d06c101ee9c7848108fa17c203ac00d1e4e37741a181891f6d019e0068f27006e3ba43fc800f201a03fc02cc05901990156007805500ce00342a28b3e80ab003c80680371dd2019c03a900f2aee003479393c508c211f4243900b1c8210bc03d8f5500aa1f5c45293eb09a63a4424c940080ab003c806800d1e4e00dc774815500661fe4460943514ae01542b3407b81fe06d49e0911f019901d6007900d001a3c9c01b8ee901fe05546ee8d91025210bc2158433084a1fa480590052022401c3fa8a5703123edc1a3900080cf003c006895680cb404412183c51fa101561ac8fed078a008411a824304763edc808812b1f29003e0078041808206bc63a806f0b1a403a020c041001a3c9c01b8ee900aa10fc21c900700ca14c44844065a00a402c0068f270ff6224c9d540558082402c0068f27006e3ba407f815502e2246c2c085230eba04f43fe87fb10d201947f680550e323edc0a3802104820d92032c00d1e4e00dc77481550066010c032877f0042404407384311585015617c800d1e4e00dc77481550066010c7f6913d00ce0084073824121de4f842189005061e4042020c04100aa4014274900e80b7003479380598382400202ac0410dfe078c291844301f205c4025800d1e4e00dc77480ff02aa00cc8078075040a07fa020c44303561cdc9979145283d00de01594551ea900ae0068f27036a003479381030056402c07c807b006e01049d285b70886054c024813b00aa0f1a020c00d1e4e010480640558056402c0068f27088603ec0a38166806f1ff44348037201a00ac80580f902d2110c0258231001a3c9c2db815300f64e943ae80491fda0d8c19f9000806f1ff4434800d1e4e040c015900b01f201ec0b4854f02b200dc7488055201e02144ab9001167e001c17c8059009608c41b393771fd9016600190010a9e00344ab90050056402c03d8f27088a40446368fed063e3e542f385cc80ab403c015900b087a03e40068f270b6a11f404684f4806f003479381030056402c044803700aa037406f8e411fa20164193900480b300ac8058169013a40443fe88690fee003479380591f6e016c803843700ca3fb41a1938880b717bc0c540598056402c07c8169001a3c9c0218ddd1506092421b90070796062c3da85eb03ba08a415682a708ee50fa01bc089001a3c9c0ac87fb0fc61fdc081802b201603e40b480431b6a0a5402c8fd1013a404491f8f95049e012c21e8437200a401c01b83cb03160bdc3da85eb1f6e07741144059801a3c9c0ac87e30056402c07c816900864dec7db808f202210cc12193691b2640141938e40805700aca2a8f5501b603ac7488059201a003479381b10206255c25093a701990166015807900b500ae015807b201e16cc686402b801a3c9ca2a8f550206010c8068159085e00ac02c8e4125721fd44ab81b501990166015900f201a0034793815928aa3d540818281200a4b3c74881b120461fec020c957019900ae807900d02d208c402c804b00563904140900500fa11840209011213e1fcc8034041848a01047f6407d85024014a2a8f55001a3c9c9258e9100fa401c21d9011020e09147f6407d83621b72015c23102d2)) (q (ReplayFast.packedGroup 6 0x1d61ee8102809f013c169808d001e0f0c07b81db0f82024c06680750eba537449e86bf001637844ef80e1041903361e1908d00de510a03ac3c300ea032c07d409381ee003c6ed804f059e02341e183c50f1204a4049908d00eb01d4485820c812731543b58106809f023400d800f078603dc1e280cd211a01bc0ed87c123aa376c0b1813b00060d1406a94dd0252013c6508b430125035603783c3211a0f14ad98c5501fa32840948aa50d3e1e4c36a80f304d2391c2ad8ffd050e3e5a066c08d078a3fcc1e1800b0c4602341e183c512e2039406640cb87860f1468f824d177902361e180f7078a023406580d50016044c1ee91cf00460444068838b1f5e3d3c7458377053e30a2089c3c50786023406580d5041e3c8a086cb8700de2e2206ac90f26962a4a065c3c300160b3c14a808d07860f1406580e5065e3a143b5964102263c8c1a38faf05563a2c0de8b6d124e07b2065c08d00360f1406583091f124d44a238faf00520d1c8e78f2281970f141e180d51e460d1c7d782ab1d1606f45bd408d80360f0c1e2833f011a01d418280d5019624cc9a590e3288e4ff45e38f0d050e3862065c08d00ea006c18280cb078a0f0c19780d5067e04349fe8e19034607b2089c3b714e62e9a086c3c50786006c03a830501960234167876b01aa0cfc08683771e11043608696411712249c570410d878a2d241558c5681ab0f7407290e301972dec1db8c60811b006c046830500e9023619f83c5011a24cc60e83bb16f5023657983c3078a30a41dd8b7312e203945a4401b80363bcc1e2833d1dc1006e00d8ec880cf29540378b8080bb02d42c687370116295200dc01b001e0f0c1e2806700ba3bca033c0f702c62a0c12481db000e25c41978b130e2e1c4438e8533081e1ca42a1405d87860f14667935100b9017e1da8b2680bb0f0c005801b07ba3adc1bb83c51dc2578c1c6832b1d8a0c0c584401b80363bca027d08d00de0cd4083401b9d5e0f14669400f8036003c17984ab001e01bc0eb805d026a006c0ea83c301ee0f1412b878902a215ac92980fb0bea2b9c00580671952017c099400f83ae017409a801b03aa0f0c1e2800f009e0274065824f0492023407d90d10f5e4174a568a93032e19a438080fd0c0e328458b84130c162f843098d1c8197013c00d84aa813b093404e85b8811b022c1e1800f03ae017409a80f7024d019e2f88bf2809f003c0eb81d5009a0b5c08985b90ad2093406593d4801f16cc027808d001e075c02e8135003607541e183c5152603f40948ca0801f075c02e813500360f0c07b83c5049e003c62a869d05b5003e02e81d5001e019c8e78029288d019e12783f5003602342d9805d03aa15145ec840b0276082449b8aa70255003e00d928b049e02340eb805d026a07541e180f7078a494c0868e4d26ba03440128d9b00ce29fc58280d5001d04360ea9253011a006c0868aa7152604c2095c08d00ba07541e1812a821b0174a23408d8786022c02e810c809f16cc0eb81d5078603dc12b909f009e1c743878eb9011a48c41c5408d8036095c07b808c82770f0c3d584aa809f095c1fa80f70036013c31982da811b075c84f81850b6616d402e813503aa0f14046404f81ee095c0eb909f030a16cc2da805d026a006c0ea83c3078a013c92983dd216a0e2c046ca931fe63bcc80e9015202e406c0af85150119013e1e1800b0b6603dc12b81d7213e15143ad801b05b6017400d81d50db21b540278a930c461e4c507819702631c7c53f404f84ae0fd431e80f703ae06142da83c315ce022c3ca86d90e8611b42c8804f092103360668f2a8257002c62b8a1315e104a67f9901d0eca4082093c00b15ce17c4654410d80fa002a083c0fd1941040e1c582f5239d03fe0cb825a81fb27a441b40fb8c46002a077cf5d033e3bca070ce4703463bca007caf1160a0a4c0058ff31f7a3d747238ef3046e0c1400740679426002a02ec1d703aa0f0c1e280e100b9017e0938143034638140df8e1680bb000c00d83c300ba1e4c93884ab14d6259c388899680bb000c0eb83c301ee0f1402e804d05ae13bc033838f289a569c21f965680bb1c841e283c303aa039400d81d70b5603dc077875d00be04bc01181ef01a2093c1fa8069083e2a4c38f8f2b1eba017480e40ef81ee03bc0728a9314fe1c7c0688023025e0cbc53580fb0e3a1c441fb881481f72a4c07283a114fe1c7c0688023025e3202077d3d114d60b6a072d1f5021a473a070d2831d0a065a06fc145091205dc66d40d596920eec06a40cd86863ef203dc0db0015006e00d83c300f651d4066807501b7496c5f2839f182903361e1800b00360f0c03d9475041901ee00d82cf03ae0f0c1e2908d00cd006e16983c300f642348688075011602f400d8b50817b3684672800519b902be5f08afe8037006c5a3408d8796177a03ec6ed195101ee16781d700d607541e180750c464d2c8b990e307ba1c4438e82f500f6151c37683a080f715a41468439066e4f5203ac3c30015019e3b5812f0052301c0f7406587f60f64034878880bf2ef468f884b00d100ae9678f6b0056407a02dc50f02fe05dc5b1402b97b6395c0d0802b00b60be418e86fd0786342a02dc1a1005605a40758007210604c479b802301fa0f040d980d11ff60a5419f8157113626aa02cc75701221e1202ac0912401) (q (ReplayFast.packedGroup 6 0x76492a87930dce0384b08806d01ba001c0458197026a00144448c81000e065c55b80c900f614ba002c007032e2adc297800500f633f43298c2a80f7001c03d81c3024a396a042d2550f4e1e942c580070116065c09a8085001256e4072811f0d822a4453786491572520caaf81e92bf9047e0cb8a7f15222adc9378479098216944978e20813309c404c89c70571039600492c72b7249540ec808b000e065c09a8a9114de0394317818e81cb49bc0038ab7032e14bc98083830ca6007c64d84c319c9032e6b1801f1ae902be732819d1c1101d6072807501e202bc1e08c2314260452057c00700ea049c04f4075823e03ac1e080af0016001c311807518ae032a08fc115015e0f0408f4127878202bc868925481cb0f0400580e501161bb208fc0070c46032c03a8cf518ad02be1e08007001201bc1d783732c0a4754125825921a204d4005811f015e29bc0458be0815f4234003808509ee268482e80af0e024e5208fd5b3010a066a057c623000e0024057864914de2ebc042805b0ce504561e0800a822701dc5594107844e42fc3df410580124d2c113822b04de438c371940101d610340254103845a3fe2080c577097213ca07ec0f9222500165cd8005173d03265ca80c9171903ee07380e31ca103de5b48c010b462ff200cc019163503ce20b80130a8903860eb81d900120e3c37340c3a5f6001c0458d33032e1d247b540a184c6030c3e2846e80b7038405080a925f6001c7b5808b00b5028697d8d9501c2028407983ad0be103ce97d80e5800e065a070c46119fd037698095650dcd035e1d980fa80db035c35c891e808f3e4c7738feb03323d4a01cc36b01120dac004805500721b9c3c4804711d60dac1d5800900721b9c0018789008e01543c187550e8a167c1c9806f077201b400b829501ba32dc4e780fc81bb0a5406e805d167e2c9c5ac8b5116a61e44132911505ca1cac1a740dd802e0a5407b88f301ba1acc10c80e1182a33bc6a88df904c61f92070c2190d662c3c46f826505ca0ed43f281810e56352206ecd7319ce35fc348872b0359011e1798dde80730eac1c9806f052a183431d8631008e0bcc0708a9301ca00e407990ff128a03f406e885f1ae503f66629143197900e63188039170503960728b8a81c303845784047835e18c41d5839300de00e41688b82807318ec30680f711e637ac0238d73007235fa07bd0570f764454677914319c903ce23980e5877e338a070c4cf08f6235a06ec2e504ca1acc10c8deb11d2218447c81b10f85011e30686310fa1011602380451f7d036e3848d1881ab1e44515406182fe0182066c02b187d032e003813281870e5408240b7848e2b4a049c7931469023638b853280f301e4394408980120f1a035c74b0a25006e01189d8801f007c5cf400981120f0c0058009003601ac1e2808d01ee003c93d83c31d0a006c376800a8037022c1e283c3011a03dc007927b0036002c0048a5123322eca046c1cd0112001c04683c300160024653839b17a9023600183c3078a4d2c8f491af05da259c19684ab05b2301a044c009163501ee5bd89f718c1006e535801a80d701ac1cf8bd280d72f241d38ca480cf30a41cf8c44809b2c34856400980f60f141e1800f0012019c07b816903b6013404482d300d6023415581cb1b3e0022046c00b000e013c9aa808d01b6587490b92f50e0a047c334866f01250236205898680f7013403380f7001e00240b481db000e000c1e1808d027601ea046c3c300ce03dc007800902d2076c00383c512e2022416b808d242e4bd438286690cde30ec049c04f022a24d413b408d80ce0f0c03d804d80ce03dc007800902d2076c00383c320de47a402682ed12b90226a2a800880cf00240b4800f078603dc1e281db0016019c04481c51b2a013caf191af0419022603383c30016003c07b800902d2076c624820c80cf03dc007800902d2076c1e2806728aa0224841804f1d9e072a044c00f20d5019e93890ec809b00240b4804d05a603dc00781db07860f14624934b1092064457381c5121e0fb42c7859280bf407c2a48ffa809f153422d401ba11a1daa004c01b07860f14005804f001215341ee805f033e3d0c19e8f4e80bf0f1402783c30016333c02f808b1951017e1e283c3009e333c033800a80bb017c582400980120f0c005801b0112578c02e8389078a013c667806680bb0f141e18009009e006c0448ccf01ee073454182490016003c388871d03e223c4487872900ba21240c884090a8610a202ec7090c46017482e408981ee073454182490786002c1e28007034625c4197832b1d0a032c58982ad0e2e1c448568729211a18b44ef89c31215013e1e1800b001207340d7801b01ee0f147f98305009e092404481c51e5602348c1942101c102362948531203a1cfc80b4089809e006c1e1800b078a3fcc182800901de3d7404481cb05560232044c3c51fe60f0c0058a070fd21f7400781af169a0c140ad81c91d2a022462f859701860a54046c971162d013e00d83c300160f147f9830502b6378400481af001e116c7de83dd039203bc7ae8e95169a0404503808918be1fa43f68597203e1f7405b80c31c8e08640798c710d7a2d4a004c01b07860f14046804f12664d2c03a800b1fe62f2c795845b2bc6243c1559351071a3a547cd93fd1c8e0384a3d80dd0011) (ReplayFast.packedGroup 6 0xe6c131837501be157a029c01100de0af41cd805c80a300440378d00802301bc00881f91a2601bcb208ca1211a0e4c5ab82630e7a1a8c0378507056e199c43886a9057e187c25d86c70f7a3602008c37500de0144029801100e201848358bed29c2234c87f81d517a2474c51d406180a60144008807100de32841708061115a021c0be8bec80e301bc580401180de2d5c13180530a0601bc0388ca113e60044684407180a20172029c05100de2cec69b8cf717f2014c02ec3b10015014e0038ca101422e4a028c06f00a6014459d839b17f1014e5a7839b18150146037805107362d5a028c06f16022fb41b894e0805b00b40448051005a002c00481cd03a2014c0038367026601c402e8601029649aa02ec0070016017413e8227251600a40f8815880e300b400683eb014e42dc38784070d06392c2a2405d98520e6c5d8405380a200b40058009001a07340e8811f1606429c0108285023e29c4704914b1c8e0a740f48b0500e24d5a028c051005a002c0048021001a07540e681d1038e014c03f88e300ba29c403c8b03050a391c7138377164d01e60038003016901760168051038e0734029807f11c600ac005807f06e64bec106405383a204cc00381cd00960944006800914e2080a028c02d001a074404486db009100ee80f829d1d4d00c69f48d0a805b003401683c100a600c41d68a54806300241e0800d00a600b40ea8021007600c45ac8b2716ae2c6c17287230df500ee029803b11ba2d64581878d0d3231c407986c116ae2d4c490827504262d5201dc021006331c4079883f160a2c6c581804f0586017cae98b5521d6163a016c02d00ba071c00381d1001a075402a8a7105f20f042918009039a06bc010805100760a54159804700f2023470c8e671e4600c407180d91d2603143f085451e6a508c4cd8f38811b0be40418e8b1c7a3a4c3f087f9121251547704083867e055c25f407980a23a547f98e471e5633840418e93048200c40ab87e1059621943e580c506ca158480e403b805a071c004802102ea001c00681d500aa0ec41d583c1072606bc033803b00f251547794079a516046c19886a70e221c74acf403ba5160be43b88df9126248f44a1880f034e06a408d82830d4e3e2478682310075019e027827d184d011e1598047147901760ea800700aa0d12016c1d5000e0ec400681cb0b1a00aa006c009038a0724006802d056601741c9811f000e1c841d88df91262498413e8939185213e41318c2702da239a02ec05d0392002401682b3001a07140ea806711ba300c6384067838a001c39081c9001200b4159807904fa019a03cc1d5038a1c840e48009005a0acc00686570006451493892170cd219bc080893504fa322a033c067001501760ea81c9001200b400b82b304fa099a016c1c903aa00240e681d1005a0f0402e800300f24d540a7808d00520cc4123928b217a426c10583b90c021b8c31690670d0610d425c912a80f301e40e48009048e4a2c047909a80f3367c016805d00aa0ec40e2872107820e4c00681d5066201e429f86571bf224c43b8886d0e464984914893917d205ac27c835f13c60a8a03cc05d005a0f0419882ef038a00340e481d50012026403c8223011f01c41dc4079866207b4352878b162601fc1189299017201e49e38027083642d432d80c51a4d01e6010879f14de33c4057405d839a00340e481c503aa00240e8800700ba10a403c804b04420264638405d800e23741bc80ee808f023c691402d82a64a2c0e481d5039a074401691912ba617fc047802903e212c4638812f0666001a016c153251600340e481c503aa00240e681d1005a01bc0748119045e2ea41bc80072106188c02e858d008d046608c815f085104669148167024103a685391d7286e103c2b78118805b4a2c074824b1052089c01680251b3e0d5a077c22f18e2562421440e9a51603bc0a3800701d2420c2148b05157a48a4601829d045e24c461a8962828f057c9148ba881df03bc090c00718e103be3908657101a322c1da89ee817330141578c00813305243608329057214ec2a08271017101e603f8071024231c2038c6e30d02180435f826d0eb2103c04c807900e2150a006c15d038a051c6cf80ef001905b60bf8c3682d7203465d4167a51658da0afc08d14c1057600481c9028e054c58281cd038a21ac044824b25162bec113838d005a009401481f102ba01bc0978a4b06e5057606b8159825e0cca0a9c0890392071400481cd21c60acc300824b029649ac006414b80de485c1b94147828e001c00481c9078203a48418ff31de60c1c7cd9351056621ac582414783aa0ec4abc41459eb6390c0d08ffe8287105c009958909624b142a2413f80fe01dc4c8804b04361b9209ec9f902d504ee0448009084242da099c36906ce012a098c09513621512089c0f90095041600483c103b20754578813117e6146c09983c1001205bc871826f024e044c082837282674d2ca3a82ed160a17d41f0827c82630f040058009004207545788b03050a391c9e393fd259e008c8be8c5682573bcc1848f9a824f438c1379162823f0acc13e8b0481cb079437340dd90a2546c578407582de01d2064c009004101ee2d883d3145d01b600483b1011643b40cb925500da070c0dd88a700f60dfa036ccdf16de2e6c5c68b8b0d9e2da2002c0070012)))) (q (q (ReplayFast.packedGroup 6 0xc37381191bc2406c810848f02c2039c218824316d633044e889d31e5604dc8b74119800629d43ca91ef216e0bb45068e4d2112196c29a403b80ea01dc0b880b32432376c0758b050042007c01d407782320f040b880b32432054403b80eb0566035c9a5810682a304641e08171016648640a8824b024e03140054151877a2bba08cc3c1001647a407440b3805a152c0e8804902960f04042843f014e009c0a880af016604620a8c027003e4fda0a7c44702e21dfc2c0414d8012075c2e286e682970dac03a4149873a1342095c12b001504d61b583ab011104965be812516e104b61d58134810b021459f40df810a2cfc3ab80df011e2d5206fc12f0071023e5938b1b05ca023c46e812d017d023e5938b1b017e023c5a985bd0d56052458180df04c65864930893909f22d1c2c188e6829302fc4a08147a64a2cf2096c2c11605023e5938b1b05ca021459f876716ae48245a680bf168e021459f8b2716060b040a39206810b29545818b27011e2cf202ec4e3010900e605f8b2700ba2c1446e8039155a2c5a02ec12d167e13c424680d706d647e402a83e90ae201dc02e81fc825b05245a88b27237604b449f4149963600245938739091a18ecad78b050f0646a45a98351018a0d320a3c2790a362bc20a2d25318ad050e7f981651e550506726827c82774ff42f8412f8072472a047c0bf0e5a023c096cb1b05ca2cf428080bf0e5a214409680d52a7616ec5a98b510c56527439c81f50f060d4480991a9162d04b605f875516a62c6c172953a810b02140a140879bea00ac47e4013810e16dc2b58b950ada153c0098ba10b662e940468b9b125a2e8c35c8503007a08cc0c983e7171a142c5cf40878b662bc45c885b7010e330a07ec0fd03b241ea08cc74d166103f608c81d501fa0e82090c0211d4e407c8218f6b1ff62cac1228cf0823315d407ec119011203f493d800706d6152a07ec1690232002407e85b3011201d409993d10a3903f653b80fc81cb03942bf40fd823205a409080fd02a2022403a8367026603bc2cf9283028a47bc5958c9282472c542c985530da5048608c82bb0b56001c2a5811d86d6022205dc4b115ae02ecb1041198232075400f9455022604640068007001218d208cc1510232053400480fd02263dac0158ffb20763cdc80f8ea7067e2a5433e411982d204b2089c31d00e9043e92a8bda821b0be418380751ff504068fa8bda81e701d408240ef888e05cc02540618f1a47f2002c00500c103b6002891481af001406b40e9800a49aa06fc005041901f6002807c81b3001468a40c5800a188a061c0052cad03060028d70817f00145ac40bd800a331205cc0051b0502d60028c14815f00142c740ad800a1d0a055c005120502861218624813b00146a840999ed606e4753409382e200da047c93f200502360028ba681170eac09d4087a80200aa042c26121ba105c112407f996e165465c4079a6a24c0c6e140718d3603b2037c133011101b63d48604807b16e4522803d02e20272030c4c7174d017610585c7188d016e222811280a711442d68b1e803b1a2c00e40518eaa1822014c0950b56065ca318195021e045c00491d51c9a03ac8f4826f22c610a46358546803f00142c6401182aa25a2002c005011602b2002c08b002207540cb80048023014400f4005803e016c230806f0b6a075c00892710d3e56e400240118116075400f805b156e16cc0eb81d90b6a014c004801100de01741d89641242e19a433780291522287453f89cd0b4a1434257847880530184097802903de0f344e68973138501863b5884b139a2a4202ec08b03aa007c02d8ab703ae07642da805300121184037879321da01743d387a5010a112c66f806d139a494450780d10d7a009c01294a30c91017684680bd0015014e060801e80a302fc02d401f811601bc937801f00a2014c045805d0642161c8c58b5102fe001c0cb812280bb007c028805300ba5904037834501162954003859914fd017600891f71a71014e045806f14aa34cc97a8da11802098c648800705c204943268b9a80a3007c0458ce5199a337439e91652c82022c5938007030e2e2a00fc08b00a2333466e801f00a633a4938805c803f0c8400f4053811633743c7801119c601741d88cd52c96140caa8805280bb338c66e8b27000e16645c5405180a249c402e806100e2002400388f7059101c693880aa80c301bc0a0405d80a249c400f8d0280a301440458a2280a3022c0378a9100de19dc00f800307621ec41a287910116004452a8051023a140c2cb964b0b2a1bbc23c8cb700a609d413c90dd0bc2024a029c6170e4a414c52e866312560b740fa88af29fa0cca028c17f003e1a2430b872517f632d4131839b0e96239c438886f10e636ec46a880f0ba21da40fa83510656046c0d3401180de004497a805321a235bc0288d65000e1cea029c06f16ae0e4c008808b00de4bd46508797000e037c03085871ade014c02e82e104c601c46998b99024a1932038c39319420b841c08873101e001cb278125034d014e037801100c2161c6b792f5000e014a030c01101164bd4003819700de037c65080c3024a43b4759405d99b61664086405397fe1664518405180de2d5a008c08b002201bc6764011802201440378bfe80a300440378b4500a2004403780a900a659046998ca1000e) (ReplayFast.packedGroup 6 0xdac4b28b9517162e5c5d0872d25b614042de893f01aa2e0a04fc135007f00fc0248059011a03e43c680ad16f6027c231893f15e221445ca95dd17062ad492083511555027e04683a301ed00fe024803f00b3016409a80c680b3012404680f9013e2bc45ca8b9717162e6c02c8b82818f003c5cd409f8092482406b40598e5a1d44172828f0ee5012604680db16f62da482c893f11aa01245d2859d094e27ac5ca404981fe00240108b9d01b62e6c2ca8b970eae02440078739013e1e0402c82c30b2e18ac320804916de2e4406381018d82576206dc0db17160eac07fc08d0016241c57840db86ea2e0c0468af1073e2da41319263127213e455b88e6815b0234397872d16e901ee20a935101b50176004807b0159005602e801481f30bcc00a40ef825e005201cc039002901e603c801481cf108400a408b81160052023c04700290396327801481c3123400a40dba1ce0052068d6650029033615a801481971b0c4cd40c5948a005205dc46b002902e61688014816f0a6c00a40b38d863792056ca6d002902ae5918014814f56bc00a40a1a266005204fcf710029026e6de801481331b0c32840978c760052049c6330029021e35d801480f71ae400a40778d3a0052036c4dd002901a6373801480bf00b413382ba80af06bc03d405392b602fa00acd3d00a6015c05c872d181e330400a8ce9073a098c801893909f2239cb3a8d62802b303c05c80150b560eac00f95a116a9014e26d801580a6254c6b180530b4a35b4693801500be2a4200ac50300a6330405c806923fe2d540bc8015193e0e9416f817b083a195430e401580a635b45aa8179158a2b2428180b919821cb43c691e907560bb4620934b07760f84ac48d7b0b7a1acc10c8c0f0d3248ec1d3825f159a250449f8939002a3ed441e90fd23e20b9c22984550b6a0a846f582e90f663ecc07388a12a5501a66b6805f807e4824065405396aa2e8c6b680b9000e0aec02983ab0e420bb4a3a8389014e06dc0ba825d0cf2358c6bd8c0f188216f4359869914861ac46888d270822457a029c00724122a42018cae30062007c044809f166900c61ff803103b6058c93d803d078247543e08009003e026c385854500a6017c51484ad012d017e5788d0b1e0a017c17c812480a72b8c164802b1a0a105c3288120806300f41e0800901f203c400f80531b3e00c2029c01f00d2014c5714069969a2e7406681c314050146af880888097252c7ae4045801a03ac8e7802301a100ee38480a500b200ea021c68b0d1e02d201ec03b005a004c0488c748077009c0098574804f004c2a58027007900de13e865b1859009e01380fd0026005c01d800911ee001c0e880372b06099c152877b0586032201dc02703a2004c00481710076078c072403b86aa009c07e800703a200ec01e8009001a00dcac18013035e004459080430056048a021c1d100262c8407e80070012003401b9583035e00440e38122807b004c8954037802205c401b803d016e091c39f403d81b60cc201dc0130a95009e1ff801383b200f4034875d007616cc0ea8027002602146fa80fd0b6e0024008817100423fec782815b15522cac0498c670ef2094c7e281f71f42077c79b810d06862094161870c807b004c07e85b30b6e16ac004801102e215f418b8447087e2cac010903b1ff63c1481a82110482010a01dc013001205c4179859f0af9004e0d2802703aa16cc0cb802b0132004a019c1c31ce1009e013856907ea0694004879503aa07642d985b702e200cc09690ed2576367c9d18955000647a4176813f004614e43738b2b01a2021c5148947171d00ce01381a50ad600243ca81d503b216cc2db8011126600cc37380e1012600f43d180ad02c2011401d4033802224cc013856907ea08c40d2800903aa07642d985b70b56008401d940f00662cac04987a3008a14ec1ee88b318b60402022c18318c60e1c8b18e4c8067153c66080330a76017a019c82b20763fec81a80330087056c4914027804e01060ea83a0807b07640b884470b5e0fd412981f2804f07542d98171001216dc0ec80fd0082009c5ed90d5070e494c00893d501ee00f45548b2b0042111c2d782c322c6013c613403d83b200f40a69664804f1e540ea81d90b6e45349e392cf23720de4013802301764ebc021865b1721010e0ea8144808316cc07e81d5074200ee09d825a802300442d981d903aa0f04079810506ce04cc0778569087e03f407f91af269619c4834401182e2004407c844300960dbc0d58011816600ec4ed83c10082010c0b880b32432008401d80fd029e0d443ae836b06de052c03b804b0e7e107c21f8211018a0144008804526ba17d407d80ab028640842478ef31f7a405c0aa85ef0141004692980210dce0d4413e801100da2eb47e38347184d0316113934b018901de0758b17023e2fcc945812a80db494c8eb8cc104fa30f4618813916d5010e1e080b30076276c1b5804102e202cc90c8043056603ac09380c4808702cc3bb81712432053c06b824b2696438c8b982f526ae42fc083809500da5662008c143203640847798043002100ee01d800300ee0f040b880b32432053c020811902a2189c09b4151836e47bc8eb8140826f05c490c80210dce378480d9021091e05840738431048633045d18f2b0086486401081371baa44b472341198042)) (q (ReplayFast.packedGroup 6 0xbe01f802e806b00cc00381d100dd004e01980130a4200b420c40138782000c0148033038e071400382f90012040c0d795b5006a032c033400f8a52353cb2580568007010401b800700061c3c01e91f88007007c01d8037000e000c00787571bea11b2007d12b006e001c0018041001e0c7407e87850eaa00243c480170086004c0644043819e0402009c013004b0b0c133400f808200f40a58037004a00240e880370076001c3c489910772107c0e6805b001a0cc400187850bfa0be4007882101a62a1454e80c90bc6013c25e85c101f6220a012c03b006e001c020803d01e20f0419880b1004a1e244c88044807700dc0038041062a00ea01bc00f003500be2588d1a80272f5401780b517622f940218322801f003c003836b00820024024803b066200f40e881cd038e01343c488210566264402d84b1006d003e007801301ae010402a83fe80930104024802f0045012606b804100aa01041c9811b02ea069c408894525de4e4c024878926aa02f402790a1007e0272024c041012203f2022c20b0c820ee2020c033023a001a019c00f002600ca01ac06900422eb424782fb0a52020a014cce31ade03043918cbb05ca2ccc0a48c048047004c007401999ae32dc1da8c32802706bca078023003200540a580130012001400881351b2a1e249fe87a3003e26645978bc68033002401183dd0092004401193fd07ba00a400981af000a00641d58387078236548ea87c1008a3934a0080ad22c6021c03d8041026200d200cc029002606bc00c80888053012c0148011807a0042025c02307ba012607580448053004c0d780510046004c9fe83dd035e00141d58387078236548ea87c1008a0254726916326a200d40148759258e2f72009c0130073001480f401380460f740228023002607648a68009035e503c2da83dd000a3934322826f23d2458c079935100b24f3c2a280358cbe3cac7798f9b1fe640741838529177500a601a80990042197c7798e471f363fcc80e81292042038c4d98307148d0016004800500520bb439091af0756393413983e107ba0504022805f001d00a60148075002900be1d58052805302241d58015000e006c00780051c9a011404483ab002a001c1ee801a800b0024024803d00ba00141378039005e012c014801a8083033403485ff01a100a60148344805f012401e800523d2005403a805d04de00e477583fe800b01248f481d90026075c1378039002a0e4c002805d001e006c0ba946322c64354032893b0096500404a82b1005e045c03085b5008225349e785af04c2024c8af8463007e250c67d880f035202a45fe406183823cda025c05d0095012600a91e900910016002805da3d2014e0038014800b47a400a8075011200f4a07800f04de00e4004801b000a03b436081d30a8a01cc09893cf008301ac0344039801a027a00ac015017d006600480e72be246bcb0240158072005402e8b5314aa01045a68b47003e022c58180410012029c5a88b17040216547d08b3f0eb201e200ac04100ba2d4c01c8b570012029c5a88b03002a022c58b807d00a624fc4288018802b010402e8b53010a075400a806280bb00e45ab806116a201745a682d516790176581806116a200e42f58f4d280e2c5c2de8b57168e01040368b050d6601dc59b805d1662113403840778d662c0c0308b51007216f45ab8b47089e01c642788f328ce2c6a036d1e90189018658185bd168e0104004807700c2035c029894100da028459b85a1089e2cfc39a8b05005a0392036c06100a6250406b800900da2c14571883f18e101b601c801f169a43f45818b570e8e2d1c02080090d6601c42cb8b31166e02ec88480aa80c301040458b030d3200e45ab8723168e0104593808504c6400c4a08b41166e02dc5a68599005a003a01cc041007203bc58b806d16a60184306809716a2501c581406d808200e40778009014e03d2030c041007203bc0308b0501c203d2030c041001201a401c80ef168e010458180530d32097c4a08b41123a2cdc0368b30808301842ba80610081019613781d70012030c0ec8789014a01941c8894d22c50186016808f011a023c030805501010186059808f00c202fa059c147017d018658b8b1b168e003c49f8b3d01ea140c2d28061166e0c945a940818eae000c17689af010204f4a04408f805a02fc5ab8b03011e2c5c82c893f11aa2c6cb0d860d016648a4031408f811e2c0c5ab802d075647a458d8b0517e620e40db8b52811f023c06b40c583aa00ca01fc03f1e5e14a481940c382960412025c00f008b305c74a81bf1e55004600880888067065c00d4031803e008c00781d50046003c0e5802d005615d2011c1af0037008c00d800f037606d479540238036008c3908ab68047006c00781bb0372035c0118e948037003c025800f003600cc7ae401b8046035c00d89f5001d008e022826f013d006e01885b5239e00c49298003018a47d40ec80130046044400d95991312030a062cdb10f2a2ada056c4a90189027e1ee959d239d023606f80d6803b1aac309801c80d72eb40e08059891e01a2024c075011100e60428757007100fe292929c801f00fc5d280490012036c5cd800f014e2e842de8b7b172a02345c1806b16d1012606d808d007e2e945ca8b7b1706238406e893e807f012404680f90d16016404f803f2412) (q (ReplayFast.packedGroup 4 0xc000808b000d000e0058197001600040ea802d038e000c04d912a800703a4005800103aa00b406b8027000a51f400186f3001e02bc72b4003801605d400081d51286203c0d4893909f204540e381cd03a206bc1ee80090042011c001800d251602bc0518a11203e3624753400586d60012006cccd001605d400689310bca597c610400d801605d436891dd17a9002e005800d0035001e003802301ad00360068030801f036405480b48017075400d400581721e22000c03303aa0004016803280070acc0334001803e00e40018033000200149fe8017274a071c0e284bb035e4acc79b901f207e44ac46f852909321db40088019021210dc1944005806600b40018001000a00a401988df001e02bc005802b26aa072a007c003274a003c89584bb09b200442aa801f207d0046001800f225600cc04e807f0d160e7c191801d04ce00241dc8d4b0446560a007c3d51a9d00060198003000200140148009005a008489586f52b6a0092005c0af021d00161038032800300440198001005a005a000c001000a042a000c033038e071400382f9035e000c0148011002600240168021021600bc7998ea32072003c2948efd0002020c089810280030be4005808900020c7c7cf402f80421314017843b09d9004e01981c7038a00d4009865b0a8a) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35614 : (runProg 6 (evenMask 217) (s35614,get4 s35614 0) p35614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h80 h86 h91 h95 h96 h106 h109 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35614 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u1 Z4 1)⟩,⟨Z882,(R (R Z4311 u63 63) u127 127),Z882,Z882⟩,⟨Z1787,(R (R (R (R Z5171 u63 63) u86 86) u109 109) u127 127),Z1787,Z1787⟩,⟨Z2658,Z6719,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z174 68),Z3629,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,(R Z4589 u109 109),Z1087,Z1087⟩,⟨Z1963,(R Z5378 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2750 117),Z6972,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3803,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R (R Z4765 u78 78) u86 86),Z1296,Z1296⟩,⟨(R u57 Z2086 57),(R Z5684 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z612,Z4088,Z612,Z612⟩,⟨Z1472,(R (R Z4958 u91 91) u109 109),Z1472,Z1472⟩,⟨(R Z2294 u106 106),(R (R Z5870 u63 63) u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3099 u128 128),Z7512,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u65 Z27 65)⟩,⟨Z944,(R Z4381 u106 106),Z944,Z944⟩,⟨(R u4 Z1822 4),(R Z5210 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,Z6773,Z2684,Z2684⟩⟩,⟨⟨Z228,Z3689,Z228,Z228⟩,⟨Z1151,(R (R Z4671 u63 63) u127 127),Z1151,Z1151⟩,⟨(R u47 Z1986 47),(R (R Z5416 u63 63) u127 127),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2782 117),(R Z7023 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z453,Z3840,Z453,Z453⟩,⟨Z1329,(R Z4819 u78 78),Z1329,Z1329⟩,⟨(R Z2162 u46 46),(R (R Z5737 u63 63) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2946,(R Z7244 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z660,(R (R Z4149 u86 86) u106 106),Z660,Z660⟩,⟨Z1517,(R (R Z5050 u63 63) u127 127),Z1517,Z1517⟩,⟨(R u47 Z2412 47),Z6131,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3183 u46 46),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3545,(R (R Z7848 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4420 u63 63) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R (R Z5309 u63 63) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2706,(R (R Z6847 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨Z306,Z3727,Z306,Z306⟩,⟨Z1185,(R (R Z4707 u63 63) u127 127),Z1185,Z1185⟩,⟨Z2033,(R (R (R Z5505 u63 63) u91 91) u127 127),Z2033,Z2033⟩,⟨(R u117 Z2848 117),Z7089,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z518,Z3877,Z518,Z518⟩,⟨Z1348,(R (R Z4876 u78 78) u109 109),Z1348,Z1348⟩,⟨Z2235,(R (R (R Z5788 u63 63) u106 106) u127 127),Z2235,Z2235⟩,⟨(R u121 Z2981 121),(R Z7323 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4196 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5083 u86 86),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6448 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3337,(R Z7619 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3579,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1030 53),(R (R Z4551 u63 63) u127 127),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1924,(R (R Z5339 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u53 Z2731 53),(R Z6892 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3762,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R Z4737 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z5570,Z2061,Z2061⟩,⟨(R Z2907 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3993 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1418,(R (R Z4911 u86 86) u106 106),Z1418,Z1418⟩,⟨Z2259,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2259,Z2259⟩,⟨Z3061,(R Z7384 u46 46),Z3061,Z3061⟩⟩,⟨⟨(R u1 Z817 1),(R Z4256 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z5111 u86 86),Z1724,Z1724⟩,⟨Z2607,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2607,Z2607⟩,⟨Z3385,(R (R Z7681 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3451,(R Z7755 u46 46),(R u1 Z13 1)⟩,⟨(R Z911 u86 86),(R Z4316 u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1794,(R Z5181 u86 86),Z1794,Z1794⟩,⟨Z2663,(R (R Z6730 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z186 1),Z3637,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1097,(R (R Z4620 u63 63) u127 127),Z1097,Z1097⟩,⟨Z1969,(R (R Z5389 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u53 Z2754 53),(R Z6983 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3809,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,(R Z4785 u78 78),Z1305,Z1305⟩,⟨Z2105,Z5695,Z2105,Z2105⟩,⟨(R u121 Z2934 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z619,(R (R Z4119 u63 63) u127 127),Z619,Z619⟩,⟨(R Z1495 u95 95),Z4977,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z6026 u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3103 u128 128),(R (R Z7521 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R (R Z7807 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z966,Z4398,Z966,Z966⟩,⟨(R u4 Z1831 4),(R (R Z5234 u63 63) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,Z6793,Z2693,Z2693⟩⟩,⟨⟨Z248,Z3696,Z248,Z248⟩,⟨Z1158,Z4678,Z1158,Z1158⟩,⟨Z2007,(R Z5443 u91 91),Z2007,Z2007⟩,⟨Z2806,(R (R Z7036 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z462,Z3858,Z462,Z462⟩,⟨Z1334,(R Z4838 u78 78),Z1334,Z1334⟩,⟨(R u47 Z2196 47),(R (R Z5751 u63 63) u127 127),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2950 57),(R Z7259 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4165 u86 86),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R Z1524 u32 32),(R Z5057 u86 86),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R (R u47 Z2426 47) u63 63),Z6208,(R (R u47 Z2426 47) u63 63),(R (R u47 Z2426 47) u63 63)⟩,⟨(R Z3205 u128 128),Z7578,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3555,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),Z4497,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z5315 u91 91),Z1871,Z1871⟩,⟨Z2713,Z6857,Z2713,Z2713⟩⟩,⟨⟨Z321,Z3733,Z321,Z321⟩,⟨(R Z1203 u32 32),(R (R Z4719 u63 63) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2041,(R Z5524 u109 109),Z2041,Z2041⟩,⟨Z2878,(R (R Z7106 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z532,(R Z3895 u78 78),Z532,Z532⟩,⟨Z1359,(R Z4883 u78 78),Z1359,Z1359⟩,⟨Z2239,(R (R Z5806 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u80 Z736 80),(R Z4216 u106 106),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1659,(R (R Z5088 u86 86) u91 91),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,Z7633,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3586,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R (R Z4557 u106 106) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1945 u46 46),Z5356,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2737 117),Z6919,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3778,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1251 57),(R Z4744 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2068,(R (R Z5583 u63 63) u127 127),Z2068,Z2068⟩,⟨(R Z2911 u128 128),(R (R Z7136 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R (R Z4017 u78 78) u109 109),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u96 Z1432 96),(R (R (R Z4920 u63 63) u86 86) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2273,(R (R Z5842 u63 63) u127 127),Z2273,Z2273⟩,⟨(R Z3074 u64 64),(R Z7393 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4265,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,(R (R Z5130 u86 86) u109 109),Z1736,Z1736⟩,⟨Z2611,(R (R Z6652 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3412,Z7691,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R (R Z7768 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z916 u86 86),(R Z4358 u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1802,(R Z5190 u86 86),Z1802,Z1802⟩,⟨Z2668,(R Z6744 u46 46),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3644,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1101,(R Z4633 u109 109),Z1101,Z1101⟩,⟨Z1973,(R (R (R Z5396 u63 63) u109 109) u127 127),Z1973,Z1973⟩,⟨(R u53 Z2758 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3828,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,(R Z4792 u78 78),Z1313,Z1313⟩,⟨Z2138,(R (R Z5704 u63 63) u127 127),Z2138,Z2138⟩,⟨(R u121 Z2938 121),Z7220,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z639,(R Z4125 u86 86),Z639,Z639⟩,⟨(R Z1499 u95 95),(R (R Z5011 u63 63) u127 127),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6076,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7526,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,(R (R Z7822 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z4406,Z970,Z970⟩,⟨(R u4 Z1837 4),Z5281,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2697,(R Z6809 u95 95),Z2697,Z2697⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3710,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1174,Z4688,Z1174,Z1174⟩,⟨(R Z2025 u111 111),(R (R (R Z5465 u91 91) u106 106) u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2818 53),Z7058,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3862,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,(R (R (R Z4848 u63 63) u78 78) u127 127),Z1338,Z1338⟩,⟨(R u47 Z2207 47),(R (R Z5765 u106 106) u109 109),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2954 57),(R Z7279 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z716,(R Z4178 u86 86),Z716,Z716⟩,⟨(R u96 Z1539 96),(R (R (R Z5072 u63 63) u86 86) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2491,(R (R Z6292 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3209,(R Z7588 u95 95),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3566,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R (R Z4510 u63 63) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1887 53),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2717,(R (R Z6873 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z328,Z3739,Z328,Z328⟩,⟨(R u96 Z1216 96),(R (R Z4728 u63 63) u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2050,(R (R Z5541 u63 63) u127 127),Z2050,Z2050⟩,⟨(R Z2885 u64 64),Z7112,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z3975 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1394,(R (R (R Z4893 u63 63) u78 78) u127 127),Z1394,Z1394⟩,⟨Z2243,(R (R Z5816 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u57 Z3015 57),(R Z7353 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u96 (R u80 Z792 80) 96),Z4237,(R u96 (R u80 Z792 80) 96),(R u96 (R u80 Z792 80) 96)⟩,⟨(R u65 Z1689 65),(R (R Z5099 u86 86) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6508,Z2582,Z2582⟩,⟨Z3359,(R (R Z7651 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3594,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R Z4567 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),(R Z5363 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2741 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),Z3784,(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R u121 Z1271 121),(R (R (R Z4750 u63 63) u78 78) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2076,(R (R Z5662 u63 63) u127 127),Z2076,Z2076⟩,⟨(R u57 Z2918 57),(R Z7143 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R (R Z4045 u63 63) u78 78) u127 127),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u96 Z1439 96),(R Z4937 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2278,(R (R Z5852 u63 63) u127 127),Z2278,Z2278⟩,⟨(R Z3078 u64 64),Z7491,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4285,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R (R (R Z5147 u63 63) u86 86) u127 127),Z1750,Z1750⟩,⟨Z2634,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2634,Z2634⟩,⟨Z3418,(R (R Z7701 u46 46) u95 95),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R Z7783 u46 46) u95 95),(R u65 Z23 65)⟩,⟨Z935,(R (R (R Z4368 u63 63) u91 91) u127 127),Z935,Z935⟩,⟨Z1813,(R Z5198 u106 106),Z1813,Z1813⟩,⟨Z2678,(R (R Z6763 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z214 65),Z3671,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,(R (R (R Z4647 u63 63) u109 109) u127 127),Z1134,Z1134⟩,⟨Z1977,Z5406,Z1977,Z1977⟩,⟨(R u53 Z2762 53),Z7010,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z3833,Z436,Z436⟩,⟨Z1319,(R (R Z4799 u78 78) u91 91),Z1319,Z1319⟩,⟨(R Z2158 u46 46),Z5718,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4133 u86 86),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1507,(R Z5033 u109 109),Z1507,Z1507⟩,⟨(R u47 Z2405 47),Z6114,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7535 u46 46) u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3536,(R (R Z7836 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z4416,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R (R Z5297 u63 63) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2701,(R (R Z6828 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z281,Z3716,Z281,Z281⟩,⟨(R Z1179 u95 95),(R (R Z4692 u63 63) u127 127),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2029 u111 111),(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2835 117),Z7082,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1343,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1343,Z1343⟩,⟨Z2223,(R (R (R Z5778 u63 63) u106 106) u127 127),Z2223,Z2223⟩,⟨(R u121 Z2974 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u47 Z720 47),(R (R (R Z4186 u63 63) u86 86) u127 127),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1567,(R (R Z5078 u86 86) u106 106),Z1567,Z1567⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6398 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3323,(R Z7599 u95 95),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3572,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),Z4520,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z5332 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z333,Z3756,Z333,Z333⟩,⟨(R u96 Z1228 96),(R (R Z4732 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2057,(R Z5560 u109 109),Z2057,Z2057⟩,⟨Z2898,(R Z7119 u95 95),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z555 4),(R Z3984 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1403,(R (R (R Z4903 u63 63) u78 78) u127 127),Z1403,Z1403⟩,⟨Z2253,(R Z5823 u109 109),Z2253,Z2253⟩,⟨(R u121 Z3039 121),(R Z7364 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z4249 u63 63) u127 127),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u65 Z1700 65),(R Z5104 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2600,(R Z6553 u46 46),Z2600,Z2600⟩,⟨Z3376,(R (R Z7666 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3611,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1077,(R (R (R Z4585 u63 63) u106 106) u127 127),Z1077,Z1077⟩,⟨Z1957,(R Z5373 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2745 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),Z3792,(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1288,(R (R Z4756 u78 78) u86 86),Z1288,Z1288⟩,⟨Z2080,(R (R (R Z5671 u63 63) u106 106) u127 127),Z2080,Z2080⟩,⟨(R u57 Z2926 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z603,Z4056,Z603,Z603⟩,⟨Z1464,Z4950,Z1464,Z1464⟩,⟨(R Z2290 u106 106),(R (R Z5862 u63 63) u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3092,Z7502,Z3092,Z3092⟩⟩,⟨⟨Z873,Z4303,Z873,Z873⟩,⟨(R Z1763 u106 106),(R (R Z5154 u86 86) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2645,(R (R Z6712 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3425,(R (R Z7726 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,Z7746,(R u1 Z9 1)⟩,⟨Z885,(R (R Z4312 u63 63) u127 127),Z885,Z885⟩,⟨Z1789,(R Z5176 u86 86),Z1789,Z1789⟩,⟨Z2659,Z6721,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z176 1),Z3632,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,(R (R Z4617 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1965,(R Z5379 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2751 117),Z6976,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3805,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,(R (R (R (R Z4767 u63 63) u78 78) u86 86) u127 127),Z1299,Z1299⟩,⟨(R u57 Z2089 57),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R Z7168 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z614,Z4116,Z614,Z614⟩,⟨Z1473,(R (R (R Z4965 u63 63) u91 91) u127 127),Z1473,Z1473⟩,⟨(R u47 Z2310 47),(R (R Z5871 u63 63) u127 127),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R Z3100 u128 128),(R Z7513 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,Z7797,(R u65 Z28 65)⟩,⟨Z950,(R Z4389 u109 109),Z950,Z950⟩,⟨(R u4 Z1825 4),(R Z5215 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2689,(R Z6775 u46 46),Z2689,Z2689⟩⟩,⟨⟨Z237,Z3690,Z237,Z237⟩,⟨Z1152,(R (R Z4672 u63 63) u127 127),Z1152,Z1152⟩,⟨Z1990,(R (R Z5417 u63 63) u127 127),Z1990,Z1990⟩,⟨(R u117 Z2784 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z456,Z3841,Z456,Z456⟩,⟨Z1330,(R Z4820 u78 78),Z1330,Z1330⟩,⟨Z2189,(R (R Z5742 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,(R (R Z4152 u86 86) u106 106),Z669,Z669⟩,⟨Z1518,(R (R Z5053 u63 63) u127 127),Z1518,Z1518⟩,⟨(R u47 Z2414 47),(R (R Z6168 u64 64) u128 128),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7568,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3546,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z4473 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R (R Z5311 u63 63) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2707,(R (R Z6852 u46 46) u95 95),Z2707,Z2707⟩⟩,⟨⟨Z307,Z3729,Z307,Z307⟩,⟨Z1186,(R (R Z4708 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2034,(R (R (R Z5507 u63 63) u91 91) u127 127),Z2034,Z2034⟩,⟨Z2859,(R Z7091 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z519,Z3878,Z519,Z519⟩,⟨Z1349,(R (R Z4877 u78 78) u109 109),Z1349,Z1349⟩,⟨(R Z2236 u111 111),(R Z5790 u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2998 u106 106),(R (R Z7331 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u47 Z725 47),Z4198,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5084 u86 86),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6468,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3339,(R (R Z7622 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3581,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1032 53),(R (R Z4552 u63 63) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1925,Z5352,Z1925,Z1925⟩,⟨(R u53 Z2732 53),(R Z6897 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3763,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),(R Z4739 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2064,(R (R Z5571 u63 63) u127 127),Z2064,Z2064⟩,⟨Z2908,(R Z7128 u95 95),Z2908,Z2908⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z3994 u78 78),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨(R Z1419 u32 32),(R (R Z4913 u86 86) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2264,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2264,Z2264⟩,⟨Z3062,(R (R Z7387 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u1 Z819 1),Z4257,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1726,(R Z5112 u86 86),Z1726,Z1726⟩,⟨Z2608,(R (R Z6626 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3386,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3454,(R (R Z7758 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z913 u86 86),(R (R Z4340 u91 91) u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1796,(R (R (R Z5182 u63 63) u86 86) u127 127),Z1796,Z1796⟩,⟨Z2665,Z6734,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z192 1),Z3639,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1098,(R Z4621 u109 109),Z1098,Z1098⟩,⟨Z1970,(R Z5390 u109 109),Z1970,Z1970⟩,⟨(R u53 Z2755 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3823,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,(R Z4787 u78 78),Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R (R Z5697 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),Z7202,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z620,(R (R Z4120 u63 63) u127 127),Z620,Z620⟩,⟨(R Z1496 u95 95),(R (R Z4978 u63 63) u127 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6028 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3104 u128 128),(R Z7522 u95 95),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),Z4400,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R (R Z5257 u63 63) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,Z6796,Z2694,Z2694⟩⟩,⟨⟨Z249,Z3697,Z249,Z249⟩,⟨Z1161,Z4681,Z1161,Z1161⟩,⟨Z2009,(R (R (R Z5453 u63 63) u91 91) u127 127),Z2009,Z2009⟩,⟨(R u53 Z2807 53),Z7042,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z464,Z3859,Z464,Z464⟩,⟨Z1335,(R (R Z4841 u78 78) u109 109),Z1335,Z1335⟩,⟨Z2198,(R (R Z5752 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u57 Z2951 57),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4166 u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1527 96),(R (R Z5058 u86 86) u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2454,(R Z6220 u46 46),Z2454,Z2454⟩,⟨(R Z3206 u128 128),Z7582,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3559,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),Z4501,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R (R Z5317 u91 91) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2714,(R Z6859 u46 46),Z2714,Z2714⟩⟩,⟨⟨Z322,Z3735,Z322,Z322⟩,⟨(R Z1207 u32 32),(R (R Z4725 u63 63) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2044,Z5525,Z2044,Z2044⟩,⟨(R Z2880 u64 64),Z7107,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3935 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1362,(R Z4885 u78 78),Z1362,Z1362⟩,⟨(R Z2240 u111 111),(R (R Z5810 u63 63) u127 127),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3003 57),(R Z7344 u95 95),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z757 u95 95) u111 111),Z4220,(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u1 Z1663 1),(R (R Z5090 u86 86) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R Z6492 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3353,Z7637,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3589,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1044,(R Z4561 u106 106),Z1044,Z1044⟩,⟨(R Z1946 u46 46),Z5358,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2738 117),Z6920,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z3780,(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1256,(R Z4747 u78 78),Z1256,Z1256⟩,⟨Z2070,Z5584,Z2070,Z2070⟩,⟨(R u57 Z2914 57),(R Z7138 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4021 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1433 96),Z4933,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2274,(R (R Z5846 u63 63) u127 127),Z2274,Z2274⟩,⟨(R Z3075 u64 64),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4273 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1738,(R Z5133 u86 86),Z1738,Z1738⟩,⟨Z2613,(R (R Z6672 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3413,(R Z7693 u46 46),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3477,(R (R Z7772 u46 46) u95 95),(R u65 Z20 65)⟩,⟨Z917,(R (R (R Z4365 u63 63) u91 91) u127 127),Z917,Z917⟩,⟨Z1803,(R (R (R Z5191 u63 63) u86 86) u127 127),Z1803,Z1803⟩,⟨Z2671,Z6746,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3645,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1102,(R Z4637 u109 109),Z1102,Z1102⟩,⟨Z1974,Z5397,Z1974,Z1974⟩,⟨(R u53 Z2759 53),(R (R Z7005 u46 46) u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3829,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1314,(R Z4793 u78 78),Z1314,Z1314⟩,⟨Z2140,(R (R Z5706 u63 63) u127 127),Z2140,Z2140⟩,⟨(R u121 Z2939 121),Z7221,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4126 u86 86),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1500,(R Z5018 u106 106),Z1500,Z1500⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6098 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7527 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,(R (R Z7826 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z4409,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R (R Z5284 u63 63) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,(R Z6820 u95 95),Z2698,Z2698⟩⟩,⟨⟨(R Z277 u86 86),Z3712,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1176 u95 95),(R (R Z4689 u63 63) u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2026,(R (R Z5466 u91 91) u106 106),Z2026,Z2026⟩,⟨(R u53 Z2819 53),(R Z7064 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3864,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1339,(R Z4852 u78 78),Z1339,Z1339⟩,⟨Z2213,(R (R (R (R Z5767 u63 63) u106 106) u109 109) u127 127),Z2213,Z2213⟩,⟨(R u57 Z2955 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z717,(R Z4179 u86 86),Z717,Z717⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5073 u86 86) u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u80 Z2493 80),Z6350,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3317,Z7591,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3568,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R (R Z4511 u63 63) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z5328,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2718,(R Z6874 u46 46),Z2718,Z2718⟩⟩,⟨⟨Z329,Z3741,Z329,Z329⟩,⟨(R u96 Z1217 96),(R (R Z4729 u63 63) u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2052,(R (R Z5543 u106 106) u109 109),Z2052,Z2052⟩,⟨Z2891,(R Z7114 u46 46),Z2891,Z2891⟩⟩,⟨⟨Z546,(R (R Z3977 u78 78) u86 86),Z546,Z546⟩,⟨Z1396,(R (R (R Z4897 u63 63) u78 78) u127 127),Z1396,Z1396⟩,⟨Z2245,(R Z5817 u109 109),Z2245,Z2245⟩,⟨(R Z3024 u63 63),(R Z7358 u46 46),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u80 Z793 80),Z4239,(R u80 Z793 80),(R u80 Z793 80)⟩,⟨(R u65 Z1692 65),(R (R Z5100 u86 86) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2583,(R Z6520 u46 46),Z2583,Z2583⟩,⟨Z3372,(R Z7654 u95 95),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3595,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z4573 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),Z5366,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2742 117),Z6946,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3786,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z4751 u78 78) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2077,(R (R Z5664 u106 106) u109 109),Z2077,Z2077⟩,⟨(R u57 Z2920 57),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4046 u63 63) u78 78) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1444 u91 91),Z4938,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2285,(R (R Z5856 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3086,(R Z7492 u95 95),Z3086,Z3086⟩⟩,⟨⟨Z859,Z4289,Z859,Z859⟩,⟨(R Z1760 u106 106),(R (R Z5148 u86 86) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2635,Z2635⟩,⟨Z3420,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u65 Z24 65)⟩,⟨Z938,Z4373,Z938,Z938⟩,⟨Z1814,(R Z5200 u109 109),Z1814,Z1814⟩,⟨Z2679,Z6766,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z218 65),Z3674,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,(R (R (R Z4648 u63 63) u109 109) u127 127),Z1135,Z1135⟩,⟨(R u47 Z1982 47),(R (R Z5407 u63 63) u127 127),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2763 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,⟨Z1325,(R (R (R (R Z4812 u63 63) u78 78) u91 91) u127 127),Z1325,Z1325⟩,⟨(R Z2159 u46 46),(R (R Z5724 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2943 121),Z7238,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4134 u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1508,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1508,Z1508⟩,⟨(R u47 Z2406 47),Z6126,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3180 u64 64),(R (R (R Z7538 u64 64) u95 95) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3538,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4417 u63 63) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R (R Z5302 u63 63) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2703,(R Z6835 u46 46),Z2703,Z2703⟩⟩,⟨⟨Z301,Z3719,Z301,Z301⟩,⟨(R Z1180 u95 95),Z4694,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2030,(R (R (R Z5493 u63 63) u91 91) u127 127),Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z7083,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z514,Z3874,Z514,Z514⟩,⟨Z1344,(R (R Z4865 u78 78) u106 106),Z1344,Z1344⟩,⟨Z2224,(R (R (R Z5782 u63 63) u106 106) u127 127),Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z7307,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4187 u63 63) u86 86) u127 127),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1570,(R Z5079 u86 86),Z1570,Z1570⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6400 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,(R (R Z7601 u46 46) u95 95),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3574,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1018,Z4548,Z1018,Z1018⟩,⟨(R u117 Z1907 117),Z5333,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z6885,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z334,Z3757,Z334,Z334⟩,⟨(R Z1231 u86 86),(R (R Z4733 u78 78) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2058,(R Z5563 u109 109),Z2058,Z2058⟩,⟨Z2901,Z7122,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z560 4),(R Z3985 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1404,(R Z4905 u86 86),Z1404,Z1404⟩,⟨Z2254,(R Z5824 u109 109),Z2254,Z2254⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R Z7366 u46 46) u95 95),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R (R Z4250 u63 63) u127 127),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1706,(R (R Z5107 u86 86) u109 109),Z1706,Z1706⟩,⟨Z2602,(R (R Z6566 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3378,(R (R Z7672 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3613,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1079,(R (R (R Z4586 u63 63) u106 106) u127 127),Z1079,Z1079⟩,⟨Z1959,(R (R Z5374 u106 106) u109 109),Z1959,Z1959⟩,⟨(R u117 Z2747 117),Z6961,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3793,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1290,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1290,Z1290⟩,⟨Z2081,(R (R Z5679 u63 63) u127 127),Z2081,Z2081⟩,⟨(R u57 Z2927 57),(R Z7159 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z605,(R Z4064 u91 91),Z605,Z605⟩,⟨Z1469,(R (R Z4951 u63 63) u127 127),Z1469,Z1469⟩,⟨(R Z2291 u106 106),(R (R Z5865 u63 63) u127 127),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3093,Z7506,Z3093,Z3093⟩⟩,⟨⟨Z875,Z4306,Z875,Z875⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5156 u63 63) u86 86) u106 106) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2646,Z6715,Z2646,Z2646⟩,⟨Z3427,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R (R Z7747 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z899,(R Z4313 u91 91),Z899,Z899⟩,⟨Z1790,(R (R (R Z5177 u63 63) u86 86) u127 127),Z1790,Z1790⟩,⟨Z2660,(R Z6722 u95 95),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z180 1),Z3633,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1090,(R (R Z4618 u63 63) u127 127),Z1090,Z1090⟩,⟨Z1966,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1966,Z1966⟩,⟨(R u117 Z2752 117),(R Z6978 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3806,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1300,(R (R (R Z4783 u63 63) u78 78) u127 127),Z1300,Z1300⟩,⟨(R u57 Z2095 57),(R (R Z5692 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z615,(R (R Z4117 u63 63) u127 127),Z615,Z615⟩,⟨Z1479,(R Z4969 u106 106),Z1479,Z1479⟩,⟨(R Z2320 u46 46),(R (R Z5872 u63 63) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3101 u128 128),Z7516,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R Z7799 u46 46),(R u65 Z29 65)⟩,⟨Z956,Z4393,Z956,Z956⟩,⟨(R u4 Z1827 4),(R Z5218 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,Z6777,Z2691,Z2691⟩⟩,⟨⟨Z242,Z3691,Z242,Z242⟩,⟨Z1155,Z4674,Z1155,Z1155⟩,⟨(R u47 Z1995 47),(R Z5429 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2785 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1331,(R Z4822 u78 78),Z1331,Z1331⟩,⟨(R u47 Z2194 47),(R (R Z5746 u63 63) u127 127),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2948 57),(R Z7248 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4157 u86 86) u109 109),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1519,(R (R Z5055 u63 63) u127 127),Z1519,Z1519⟩,⟨(R u47 Z2416 47),Z6184,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3203,(R Z7574 u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3550,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z4481 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R (R Z5312 u63 63) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2709,(R Z6854 u95 95),Z2709,Z2709⟩⟩,⟨⟨Z316,Z3730,Z316,Z316⟩,⟨Z1189,(R (R Z4717 u63 63) u127 127),Z1189,Z1189⟩,⟨Z2038,(R (R (R Z5508 u63 63) u91 91) u127 127),Z2038,Z2038⟩,⟨Z2865,(R (R Z7094 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨Z523,Z3879,Z523,Z523⟩,⟨Z1352,(R (R Z4880 u78 78) u109 109),Z1352,Z1352⟩,⟨(R Z2237 u111 111),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2999,(R Z7334 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z732 80),Z4200,(R u80 Z732 80),(R u80 Z732 80)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5085 u86 86),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3583,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z4553 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,(R Z5353 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2735 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3775,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R Z4740 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2065,(R (R Z5576 u63 63) u127 127),Z2065,Z2065⟩,⟨(R Z2909 u128 128),Z7131,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4001 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),(R Z4918 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2266,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2266,Z2266⟩,⟨Z3072,(R Z7388 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z823 1),Z4258,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R (R (R Z5114 u63 63) u86 86) u127 127),Z1729,Z1729⟩,⟨Z2609,(R (R Z6627 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3388,(R (R Z7687 u64 64) u128 128),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3455,(R (R Z7762 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z914,(R Z4346 u91 91),Z914,Z914⟩,⟨Z1797,(R (R (R Z5186 u63 63) u86 86) u127 127),Z1797,Z1797⟩,⟨Z2666,Z6738,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3641,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1099,(R Z4625 u109 109),Z1099,Z1099⟩,⟨Z1971,(R Z5392 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2756 53),(R Z6992 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3826,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1311,(R Z4788 u78 78),Z1311,Z1311⟩,⟨(R u121 Z2125 121),Z5699,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z621,(R Z4122 u86 86),Z621,Z621⟩,⟨(R Z1497 u95 95),(R (R Z5001 u63 63) u127 127),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6036,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7523,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,(R (R Z7817 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),Z4402,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z5267 u63 63) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2695,(R (R Z6805 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨Z250,Z3707,Z250,Z250⟩,⟨Z1162,Z4682,Z1162,Z1162⟩,⟨Z2010,(R (R Z5454 u91 91) u106 106),Z2010,Z2010⟩,⟨(R u53 Z2809 53),(R Z7044 u95 95),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3860,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1336,(R Z4842 u78 78),Z1336,Z1336⟩,⟨(R u47 Z2202 47),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z2952 57),(R Z7274 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4170 u86 86),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u96 Z1530 96),(R (R Z5063 u86 86) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2459 47),(R (R Z6232 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3207 u128 128),(R Z7584 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3563,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),Z4508,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),(R (R Z5319 u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2715,Z6861,Z2715,Z2715⟩⟩,⟨⟨Z323,Z3737,Z323,Z323⟩,⟨(R Z1208 u32 32),(R (R Z4726 u63 63) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2046,(R (R Z5531 u63 63) u127 127),Z2046,Z2046⟩,⟨(R Z2881 u64 64),Z7108,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z541,Z3963,Z541,Z541⟩,⟨Z1363,(R (R (R Z4888 u63 63) u78 78) u127 127),Z1363,Z1363⟩,⟨(R Z2241 u111 111),(R (R Z5813 u63 63) u127 127),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3013 57),(R Z7349 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4224 u109 109),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u1 Z1668 1),(R (R (R Z5092 u86 86) u91 91) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,Z6493,Z2576,Z2576⟩,⟨Z3355,(R Z7639 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3591,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),(R Z4563 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1947,Z5359,Z1947,Z1947⟩,⟨(R u117 Z2739 117),(R Z6923 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3782,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R Z4748 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,(R (R Z5585 u63 63) u127 127),Z2072,Z2072⟩,⟨(R u57 Z2916 57),(R Z7139 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4025 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1435,Z4935,Z1435,Z1435⟩,⟨Z2275,(R (R Z5849 u63 63) u127 127),Z2275,Z2275⟩,⟨Z3076,(R (R Z7397 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z845 65),(R Z4275 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,(R Z5135 u86 86),Z1739,Z1739⟩,⟨Z2622,(R (R Z6685 u64 64) u128 128),Z2622,Z2622⟩,⟨Z3415,(R (R Z7696 u64 64) u128 128),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R (R Z7775 u64 64) u95 95) u128 128),(R u65 Z21 65)⟩,⟨Z919,(R (R (R Z4366 u63 63) u91 91) u127 127),Z919,Z919⟩,⟨Z1805,(R (R (R Z5192 u63 63) u86 86) u127 127),Z1805,Z1805⟩,⟨Z2675,(R (R Z6747 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z212 65),Z3647,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,(R (R (R Z4645 u63 63) u109 109) u127 127),Z1129,Z1129⟩,⟨Z1975,Z5399,Z1975,Z1975⟩,⟨(R u53 Z2760 53),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3830,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1315,(R Z4795 u78 78),Z1315,Z1315⟩,⟨Z2151,(R (R Z5707 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2940 121),(R Z7223 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4129 u86 86) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1505,(R (R (R Z5020 u63 63) u106 106) u127 127),Z1505,Z1505⟩,⟨(R u47 Z2402 47),(R (R Z6100 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7530 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3533,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4410,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z5286 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,Z6821,Z2699,Z2699⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3713,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1177 u95 95),(R (R Z4690 u63 63) u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2027 u111 111),(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2822 53),Z7066,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3866,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1340,(R Z4855 u78 78),Z1340,Z1340⟩,⟨Z2217,(R (R (R Z5773 u63 63) u106 106) u127 127),Z2217,Z2217⟩,⟨(R u57 Z2956 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4184 u86 86),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1564,(R Z5074 u86 86),Z1564,Z1564⟩,⟨(R u80 Z2495 80),Z6358,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3319,(R Z7593 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3569,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z1013 68),(R (R Z4512 u63 63) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),Z5329,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2722 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z330,Z3750,Z330,Z330⟩,⟨Z1218,(R (R Z4730 u63 63) u127 127),Z1218,Z1218⟩,⟨Z2055,(R (R (R Z5550 u63 63) u106 106) u127 127),Z2055,Z2055⟩,⟨Z2892,Z7116,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z3978 u78 78) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1397,(R (R (R Z4900 u63 63) u78 78) u127 127),Z1397,Z1397⟩,⟨Z2248,(R Z5819 u109 109),Z2248,Z2248⟩,⟨(R u121 Z3027 121),(R (R Z7361 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4244,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5101 u63 63) u86 86) u91 91) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R (R Z6530 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3373,(R (R Z7656 u46 46) u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3596,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z4577 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,Z5369,Z1951,Z1951⟩,⟨(R u117 Z2743 117),Z6949,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3787,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R (R Z4752 u78 78) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,(R Z5666 u106 106),Z2078,Z2078⟩,⟨(R u57 Z2921 57),(R Z7148 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z599,(R (R (R Z4047 u63 63) u78 78) u127 127),Z599,Z599⟩,⟨Z1447,(R Z4942 u106 106),Z1447,Z1447⟩,⟨Z2287,(R (R Z5859 u63 63) u127 127),Z2287,Z2287⟩,⟨Z3087,(R (R Z7500 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z864,Z4291,Z864,Z864⟩,⟨Z1761,(R (R (R Z5149 u86 86) u106 106) u109 109),Z1761,Z1761⟩,⟨Z2637,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2637,Z2637⟩,⟨Z3422,(R Z7719 u46 46),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u65 Z25 65)⟩,⟨Z940,Z4374,Z940,Z940⟩,⟨Z1815,(R (R Z5207 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2680,Z6767,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z219 65),Z3675,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1137,Z4649,Z1137,Z1137⟩,⟨Z1984,(R (R Z5411 u63 63) u127 127),Z1984,Z1984⟩,⟨(R u117 Z2780 117),(R Z7018 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z447,Z3837,Z447,Z447⟩,⟨Z1326,(R Z4814 u78 78),Z1326,Z1326⟩,⟨Z2160,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2160,Z2160⟩,⟨(R u121 Z2944 121),(R Z7239 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z657,(R Z4141 u86 86),Z657,Z657⟩,⟨Z1509,(R (R Z5041 u63 63) u127 127),Z1509,Z1509⟩,⟨(R u47 Z2408 47),Z6129,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7542 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3540,(R (R Z7842 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4418 u63 63) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5303,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2704,(R (R Z6838 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨Z302,Z3725,Z302,Z302⟩,⟨(R Z1181 u95 95),(R (R Z4705 u63 63) u127 127),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2031,(R (R (R Z5498 u63 63) u91 91) u127 127),Z2031,Z2031⟩,⟨(R u117 Z2844 117),Z7085,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z515,Z3875,Z515,Z515⟩,⟨Z1346,(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127),Z1346,Z1346⟩,⟨Z2225,(R (R (R Z5785 u63 63) u106 106) u127 127),Z2225,Z2225⟩,⟨(R u121 Z2977 121),Z7310,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z722,(R (R (R Z4188 u63 63) u86 86) u127 127),Z722,Z722⟩,⟨(R Z1574 u32 32),(R (R Z5080 u86 86) u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6424,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3333,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3575,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,(R (R Z4549 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z5334,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z6888,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3759,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R Z4735 u78 78),Z1235,Z1235⟩,⟨Z2059,(R (R (R Z5565 u63 63) u109 109) u127 127),Z2059,Z2059⟩,⟨Z2904,Z7123,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z561 4),(R Z3986 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1409,(R (R Z4906 u86 86) u91 91),Z1409,Z1409⟩,⟨Z2256,(R Z5825 u109 109),Z2256,Z2256⟩,⟨Z3052,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z811,(R (R Z4252 u63 63) u127 127),Z811,Z811⟩,⟨Z1712,(R Z5108 u86 86),Z1712,Z1712⟩,⟨Z2605,(R (R Z6568 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3382,(R Z7674 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3620,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1082,(R (R (R Z4587 u63 63) u106 106) u127 127),Z1082,Z1082⟩,⟨Z1961,(R Z5376 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2748 117),(R Z6967 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z3799,Z387,Z387⟩,⟨Z1291,(R (R Z4762 u78 78) u86 86),Z1291,Z1291⟩,⟨Z2082,(R Z5680 u109 109),Z2082,Z2082⟩,⟨(R u57 Z2928 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z607,Z4068,Z607,Z607⟩,⟨Z1470,(R (R Z4956 u91 91) u106 106),Z1470,Z1470⟩,⟨(R Z2292 u106 106),(R (R Z5867 u63 63) u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3094,(R Z7508 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z877,(R (R Z4309 u63 63) u127 127),Z877,Z877⟩,⟨Z1765,(R (R (R Z5164 u63 63) u86 86) u127 127),Z1765,Z1765⟩,⟨Z2648,Z6717,Z2648,Z2648⟩,⟨Z3428,(R Z7736 u95 95),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3446,(R (R Z7753 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z905,(R Z4314 u91 91),Z905,Z905⟩,⟨Z1793,(R Z5179 u86 86),Z1793,Z1793⟩,⟨Z2661,(R Z6727 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z181 1),Z3635,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1093,(R (R Z4619 u63 63) u127 127),Z1093,Z1093⟩,⟨Z1968,Z5387,Z1968,Z1968⟩,⟨Z2753,(R (R Z6981 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3808,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R (R Z4784 u78 78) u91 91),Z1302,Z1302⟩,⟨(R u57 Z2102 57),Z5693,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,(R (R Z4118 u63 63) u127 127),Z618,Z618⟩,⟨Z1481,Z4976,Z1481,Z1481⟩,⟨Z2388,(R Z6013 u46 46),Z2388,Z2388⟩,⟨Z3102,(R Z7518 u46 46),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7804 u46 46),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z4397,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2692,(R (R Z6778 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨Z244,Z3692,Z244,Z244⟩,⟨Z1156,Z4677,Z1156,Z1156⟩,⟨Z2004,(R (R (R Z5430 u63 63) u91 91) u127 127),Z2004,Z2004⟩,⟨(R u117 Z2787 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z461,Z3856,Z461,Z461⟩,⟨Z1333,(R (R (R Z4825 u63 63) u78 78) u127 127),Z1333,Z1333⟩,⟨(R u47 Z2195 47),(R (R Z5749 u63 63) u127 127),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z2949 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4160 u86 86) u109 109),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1520,(R (R Z5056 u63 63) u127 127),Z1520,Z1520⟩,⟨(R u47 Z2419 47),Z6188,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3204,(R (R Z7577 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3553,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),Z4489,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z5313 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2710,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z317,Z3732,Z317,Z317⟩,⟨Z1192,(R (R Z4718 u63 63) u127 127),Z1192,Z1192⟩,⟨Z2039,Z5523,Z2039,Z2039⟩,⟨Z2869,(R Z7098 u95 95),Z2869,Z2869⟩⟩,⟨⟨Z526,Z3881,Z526,Z526⟩,⟨Z1358,(R (R (R (R Z4882 u63 63) u78 78) u109 109) u127 127),Z1358,Z1358⟩,⟨(R Z2238 u111 111),(R (R Z5801 u63 63) u127 127),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3001 57),(R Z7339 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u80 Z733 80),Z4212,(R u80 Z733 80),(R u80 Z733 80)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R Z5087 u63 63) u86 86) u127 127),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6480 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R (R Z7632 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3585,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),(R Z4555 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z5355 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2736 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3776,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1250 57),(R (R Z4741 u78 78) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2066,(R (R Z5580 u63 63) u127 127),Z2066,Z2066⟩,⟨(R Z2910 u128 128),(R Z7133 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4009 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1431 96),(R Z4919 u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2267,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2267,Z2267⟩,⟨(R Z3073 u64 64),(R (R Z7391 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z833,Z4260,Z833,Z833⟩,⟨Z1734,(R (R Z5128 u86 86) u106 106),Z1734,Z1734⟩,⟨Z2610,(R (R Z6628 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3390,(R Z7688 u95 95),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3456,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z915 u86 86),(R Z4354 u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1799,(R (R (R Z5189 u63 63) u86 86) u127 127),Z1799,Z1799⟩,⟨Z2667,Z6740,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z206 65),Z3642,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1100,(R Z4632 u109 109),Z1100,Z1100⟩,⟨Z1972,(R Z5394 u109 109),Z1972,Z1972⟩,⟨(R u53 Z2757 53),(R Z6997 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3827,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1312,(R (R Z4789 u78 78) u106 106),Z1312,Z1312⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5701 u63 63) u127 127),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2937 121),Z7217,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z637,(R Z4124 u86 86),Z637,Z637⟩,⟨Z1498,Z5008,Z1498,Z1498⟩,⟨(R (R Z2398 u78 78) u109 109),Z6052,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7525,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R Z7819 u46 46),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),Z4405,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2696,Z6806,Z2696,Z2696⟩⟩,⟨⟨Z251,Z3708,Z251,Z251⟩,⟨Z1165,Z4683,Z1165,Z1165⟩,⟨(R Z2024 u111 111),(R (R (R Z5463 u63 63) u91 91) u127 127),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2810 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3861,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1337,(R Z4843 u78 78),Z1337,Z1337⟩,⟨Z2204,(R (R Z5762 u106 106) u109 109),Z2204,Z2204⟩,⟨(R u57 Z2953 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z705,(R Z4177 u86 86),Z705,Z705⟩,⟨Z1533,(R (R Z5065 u86 86) u109 109),Z1533,Z1533⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6289 u64 64) u128 128),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3564,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4509 u63 63) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5322 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2716,(R Z6870 u46 46),Z2716,Z2716⟩⟩,⟨⟨Z327,Z3738,Z327,Z327⟩,⟨(R u96 Z1213 96),(R (R Z4727 u63 63) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2047,Z5536,Z2047,Z2047⟩,⟨(R Z2883 u64 64),(R Z7109 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z3970 u63 63) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1367,(R Z4891 u78 78),Z1367,Z1367⟩,⟨Z2242,(R (R Z5815 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u80 Z791 80),Z4230,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1680,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1680,Z1680⟩,⟨Z2581,Z6494,Z2581,Z2581⟩,⟨Z3357,(R (R Z7642 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3593,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z4565 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),(R (R Z5362 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2740 117),(R Z6928 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3783,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z4749 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2073,(R (R Z5586 u63 63) u127 127),Z2073,Z2073⟩,⟨(R u57 Z2917 57),(R (R Z7141 u46 46) u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R Z4033 u78 78),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u96 Z1438 96),(R (R Z4936 u63 63) u127 127),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2276,(R (R Z5851 u63 63) u127 127),Z2276,Z2276⟩,⟨(R Z3077 u64 64),Z7490,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4281 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R (R (R Z5137 u63 63) u86 86) u127 127),Z1744,Z1744⟩,⟨Z2623,(R (R Z6688 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3417,(R Z7699 u95 95),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u65 Z22 65)⟩,⟨Z924,(R (R (R Z4367 u63 63) u91 91) u127 127),Z924,Z924⟩,⟨Z1808,(R Z5193 u91 91),Z1808,Z1808⟩,⟨Z2677,(R Z6755 u95 95),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z213 65),Z3651,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1130,(R (R (R Z4646 u63 63) u109 109) u127 127),Z1130,Z1130⟩,⟨Z1976,(R (R Z5402 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u53 Z2761 53),Z7009,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3832,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,(R (R (R Z4798 u63 63) u78 78) u127 127),Z1317,Z1317⟩,⟨(R Z2157 u46 46),(R (R (R Z5716 u63 63) u106 106) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2941 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4130 u86 86) u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1506,(R (R Z5028 u63 63) u127 127),Z1506,Z1506⟩,⟨(R u47 Z2403 47),Z6101,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3158,(R Z7534 u95 95),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3534,(R (R Z7832 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z4412,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2700,(R Z6825 u46 46),Z2700,Z2700⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3715,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1178,(R (R Z4691 u63 63) u127 127),Z1178,Z1178⟩,⟨(R Z2028 u111 111),(R (R (R Z5480 u63 63) u91 91) u127 127),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2833 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z499,Z3868,Z499,Z499⟩,⟨Z1342,(R (R (R Z4858 u63 63) u78 78) u127 127),Z1342,Z1342⟩,⟨Z2219,(R Z5776 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2973 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z719,(R (R (R Z4185 u63 63) u86 86) u127 127),Z719,Z719⟩,⟨Z1565,(R Z5076 u86 86),Z1565,Z1565⟩,⟨(R u80 Z2498 80),Z6362,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3321,(R (R Z7596 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3570,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R Z4513 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R Z5330 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z332,Z3754,Z332,Z332⟩,⟨(R u96 Z1226 96),(R (R Z4731 u63 63) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2056,(R (R Z5558 u63 63) u127 127),Z2056,Z2056⟩,⟨Z2895,(R (R Z7117 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3980 u78 78) u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,(R (R (R Z4902 u63 63) u78 78) u127 127),Z1398,Z1398⟩,⟨Z2252,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2252,Z2252⟩,⟨(R u121 Z3028 121),(R Z7362 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4248,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u65 Z1698 65),(R Z5103 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,(R (R Z6532 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3375,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3603,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1070 u86 86),(R Z4579 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1954,(R (R Z5372 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u117 Z2744 117),(R Z6955 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),Z3789,(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R Z1282 u91 91),(R (R Z4754 u78 78) u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2079,(R Z5669 u106 106),Z2079,Z2079⟩,⟨(R u57 Z2922 57),Z7150,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z602,(R (R (R Z4048 u63 63) u78 78) u127 127),Z602,Z602⟩,⟨Z1450,Z4946,Z1450,Z1450⟩,⟨(R Z2289 u106 106),(R (R Z5861 u63 63) u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3088,Z7501,Z3088,Z3088⟩⟩,⟨⟨Z869,Z4301,Z869,Z869⟩,⟨(R Z1762 u106 106),(R (R Z5152 u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2639,(R (R Z6710 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3424,(R (R Z7722 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u65 Z26 65)⟩,⟨Z942,Z4377,Z942,Z942⟩,⟨Z1818,(R Z5208 u91 91),Z1818,Z1818⟩,⟨Z2681,(R Z6770 u95 95),Z2681,Z2681⟩⟩,⟨⟨Z225,Z3677,Z225,Z225⟩,⟨Z1146,(R (R Z4670 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u47 Z1985 47),(R (R Z5414 u63 63) u127 127),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2781 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z450,Z3839,Z450,Z450⟩,⟨Z1328,(R (R Z4818 u78 78) u109 109),Z1328,Z1328⟩,⟨(R Z2161 u46 46),Z5734,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2945 121),Z7242,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z658,(R Z4142 u86 86),Z658,Z658⟩,⟨Z1510,(R (R Z5046 u63 63) u127 127),Z1510,Z1510⟩,⟨(R u47 Z2410 47),Z6130,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7556 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3543,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4419 u63 63) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R (R Z5306 u63 63) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2705,(R Z6844 u46 46),Z2705,Z2705⟩⟩,⟨⟨Z303,Z3726,Z303,Z303⟩,⟨Z1182,(R (R Z4706 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2032,(R (R (R Z5502 u63 63) u91 91) u127 127),Z2032,Z2032⟩,⟨(R u117 Z2845 117),(R Z7086 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z517,Z3876,Z517,Z517⟩,⟨Z1347,(R (R (R Z4875 u63 63) u78 78) u127 127),Z1347,Z1347⟩,⟨Z2230,(R (R (R Z5787 u63 63) u106 106) u127 127),Z2230,Z2230⟩,⟨(R u121 Z2979 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4194 u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u96 Z1643 96),(R Z5082 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6446 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3335,(R (R Z7617 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3577,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R (R Z4550 u63 63) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z5336,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z6889,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3760,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R Z4736 u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2060,Z5566,Z2060,Z2060⟩,⟨(R Z2906 u128 128),(R Z7124 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3988 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1415 u32 32),(R Z4907 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2258,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2258,Z2258⟩,⟨Z3060,(R Z7373 u46 46),Z3060,Z3060⟩⟩,⟨⟨(R u1 Z814 1),(R Z4254 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,(R Z5109 u86 86),Z1720,Z1720⟩,⟨Z2606,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2606,Z2606⟩,⟨Z3384,(R (R Z7677 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3621,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1084,(R (R (R Z4588 u63 63) u106 106) u127 127),Z1084,Z1084⟩,⟨Z1962,(R Z5377 u106 106),Z1962,Z1962⟩,⟨(R u117 Z2749 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3801,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1294,(R (R Z4764 u78 78) u86 86),Z1294,Z1294⟩,⟨Z2083,(R Z5681 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z7163 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,⟨Z1471,(R Z4957 u91 91),Z1471,Z1471⟩,⟨Z2293,(R (R Z5868 u63 63) u127 127),Z2293,Z2293⟩,⟨Z3098,(R (R Z7511 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z879,(R (R Z4310 u63 63) u127 127),Z879,Z879⟩,⟨Z1782,(R (R Z5169 u86 86) u109 109),Z1782,Z1782⟩,⟨Z2649,Z6718,Z2649,Z2649⟩,⟨Z3430,(R (R Z7737 u46 46) u95 95),Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35614 ok35614)
