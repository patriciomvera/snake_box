import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35876 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 7969822190140798730272) (lf 90117)) (node (lf 105014166282383) (lf 1026938369496236060) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 981901275053113428) (lf 4228341807) (lf 4228341807)) (node (lf 1810649) (lf 6789068429939049660430) (lf 1810649) (lf 1810649))) (node (node (lf 1384601) (lf 95666437472284) (lf 7674674293757002055728) (lf 1384601)) (node (lf 1384489) (lf 86869472296990) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1022401787874983958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 6789077440436839301140) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 837768495663366196) (lf 14026940559) (lf 14026940559)) (node (lf 8707709976289488437388) (lf 8486340039101441851438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1022431476971077688) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 7674728321559367811092) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 774706000279355420) (lf 10805780629) (lf 10805780629)) (node (lf 134702591025317) (lf 963872580610670650) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 990874390789013516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277077) (lf 6494001596149522546714) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597573) (lf 3244383) (lf 7305793446681575456800) (lf 1597573)) (node (lf 1297054836503805968) (lf 7527046288075924013086) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1564861) (lf 119854821408858) (lf 1564861) (lf 1564861)) (node (lf 1859779) (lf 6125012664882062114830) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 9060679708) (lf 7969930285327948841008) (lf 11476885643)) (node (lf 15637881001) (lf 86869472575518) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 846761398985261082) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 1044919785877618708) (lf 1859755) (lf 1859755))) (node (node (lf 10403111059) (lf 963872583899070522) (lf 10403111059) (lf 10403111059)) (node (lf 131404458745999) (lf 954858786031042606) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418185) (lf 127558584074300) (lf 62127843418185) (lf 62127843418185)) (node (lf 958517) (lf 6789122477532624715798) (lf 958517) (lf 958517))) (node (node (lf 120409073901723) (lf 963864884028997660) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228177943) (lf 8412697184591615311930) (lf 4228177943) (lf 4228177943)) (node (lf 118211661586583) (lf 7010483400919983849484) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178789) (lf 7674692296060883664922) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3408241) (lf 1044926384021225508) (lf 1155205)) (node (lf 55528894341157) (lf 8486285987109820284958) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 138003474382860) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 7305649321597894688782) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7527046280383705464964) (lf 963857190736281630) (lf 990896384243122236) (lf 7527046280383705464964)) (node (lf 11745452171) (lf 837764096744439852) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 1022421579755667488) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 7231862348601457147924) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 117656670355534) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702673) (lf 837768491972378676) (lf 11879702673) (lf 11879702673)) (node (lf 14295916739) (lf 5460875833932270125068) (lf 14295916739) (lf 14295916739)) (node (lf 25502318652) (lf 990883187553255446) (lf 25502318652) (lf 25502318652))) (node (node (lf 33537319477269) (lf 954862082686615580) (lf 33537319477269) (lf 33537319477269)) (node (lf 11584834534455804051498) (lf 954875278705459276) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 119311441764553) (lf 6936768482219049484300) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260721) (lf 127558114033690) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598033) (lf 3391869) (lf 1044931881713664038) (lf 598033)) (node (lf 8412490009117514285188) (lf 837756399626174494) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 127558583697422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 7305757407988951777294) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 783713206245908614) (lf 1035922479140667397) (lf 127558114377796) (lf 783713206245908614)) (node (lf 103915460059301) (lf 981879284820557868) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386380) (lf 127558583877668) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657386792662171728) (lf 6936804515414115024916) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 963857191810515078) (lf 981902375571374166) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538930286629) (lf 954862085102796852) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510599237843) (lf 6124985642184786214924) (lf 121510599237843) (lf 121510599237843)) (node (lf 3260681) (lf 990896381692985366) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 954875276826345500) (lf 4228128799) (lf 4228128799)) (node (lf 33539064504365) (lf 1026938369496236110) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020317460381850) (lf 7674701295563557027852) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227973) (lf 7674593220167616217120) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155655) (lf 3178841) (lf 7231970441589584003104) (lf 155655)) (node (lf 105014031999119) (lf 1035947767908483100) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341807) (lf 8486484176279750525014) (lf 4228341807) (lf 4228341807)) (node (lf 1810593) (lf 7305577264003856629774) (lf 1810593) (lf 1810593))) (node (node (lf 1138699) (lf 98965106622492) (lf 7231970450385677025328) (lf 1138699)) (node (lf 3288670245) (lf 954849989938020382) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768159698950) (lf 846759199962005526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 614443) (lf 7969669061156398088212) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 963869285229969460) (lf 11879587985) (lf 11879587985)) (node (lf 34637904994343) (lf 7822338317239982850094) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 882808887701962812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 990900779605344276) (lf 2056371) (lf 2056371))) (node (node (lf 14563942553) (lf 918821190502694940) (lf 14563942553) (lf 14563942553)) (node (lf 6936804533563976614036) (lf 102262098214970) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 6493947545257412608012) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 990883187821690906) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3391845) (lf 1044942876427452448) (lf 1204363)) (node (lf 1319057) (lf 8412490003615593103390) (lf 1319057) (lf 1319057)) (node (lf 1564849) (lf 1022401787203895308) (lf 1564849) (lf 1564849)) (node (lf 13134604257418382426148) (lf 990876589946519566) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 24740957921293) (lf 783713199668314119) (lf 7010609525898806263864) (lf 24740957921293)) (node (lf 3020251171) (lf 783720901215895596) (lf 3020251171) (lf 3020251171)) (node (lf 13490512069) (lf 1022431474957811738) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 6789122476433113088020) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161240211) (lf 102263507779642) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651726) (lf 8486466139891008454702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 1022425980218163268) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 7305631311597431685142) (lf 16443547829) (lf 16443547829))) (node (node (lf 981871590588432522) (lf 94566053412892) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1396149972701069334) (lf 8486529196882861523002) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1108004270019068054) (lf 990879888347234316) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3309861) (lf 7231979445490303877146) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3359091) (lf 1044931881579446308) (lf 122887)) (node (lf 88255274414894044026257412) (lf 7527082316872943042590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13624713411) (lf 1022401787338113038) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 6936723447322287325198) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 86870344990750) (lf 7969885255928744820796) (lf 43432789811215)) (node (lf 26941055131661) (lf 918828889500385324) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521091) (lf 1022431475360464928) (lf 6107521091) (lf 6107521091)) (node (lf 1957999) (lf 6494001592850987663380) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 125353251864654) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1466419) (lf 837768494254080052) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 6789041407241773760524) (lf 14430134419) (lf 14430134419)) (node (lf 909375) (lf 7969786155846221561878) (lf 909375) (lf 909375))) (node (node (lf 10478020867438799962124) (lf 1035926877187244060) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11584834533905444192282) (lf 963882478497087564) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564368537) (lf 6936804511016068513804) (lf 14564368537) (lf 14564368537)) (node (lf 3424567) (lf 6936714450018637217824) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 990893084231794726) (lf 79791760605869320014184452)) (node (lf 1368103) (lf 7896125284738862252062) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 1022407285298987028) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 7305793436785970806798) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 837765192095219717) (lf 1044953874765119568) (lf 2214731791)) (node (lf 97318390243469) (lf 94566053969964) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 127558583894054) (lf 121509793849541) (lf 121509793849541)) (node (lf 958547) (lf 1044936278552281108) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 117656670634070) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 981883682330198068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237829) (lf 7010429357724455305228) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 6051252716781923729434) (lf 3244301) (lf 3244301))) (node (node (lf 34636696870927) (lf 112157702848540) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094124077) (lf 1026940568519524430) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 7674737324360576057356) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 6789194540624220913696) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3293529) (lf 990895282852429856) (lf 286731)) (node (lf 855771900802187406) (lf 125351842578460) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 516127) (lf 1026938370838528086) (lf 516127) (lf 516127)) (node (lf 1712289) (lf 5903633721598635327502) (lf 1712289) (lf 1712289))) (node (node (lf 1812062219) (lf 9060335644) (lf 990895283926171696) (lf 1812062219)) (node (lf 11879653543) (lf 963857189192777758) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 972859989528608790) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 6125012668180596998164) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 1035926879268028468) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 954858784151945262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465167) (lf 936852083230507068) (lf 5436465167) (lf 5436465167)) (node (lf 9224480056518695862450) (lf 6125012669280108625942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673631771) (lf 981871586225405980) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857884217955877012) (lf 8412670162993851039802) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 7674539165976971395084) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 7674638252865355120666) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3424615) (lf 1044943975939096608) (lf 1597587)) (node (lf 11476967587) (lf 6641611579735509680158) (lf 11476967587) (lf 11476967587)) (node (lf 12685025441) (lf 846753702403866636) (lf 12685025441) (lf 12685025441)) (node (lf 130307766132901) (lf 6936696425724523053070) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000833945388945089052676) (lf 810734803405406238) (lf 1044938479991488568) (lf 81000833945388945089052676)) (node (lf 3959775267) (lf 8043591158634331406380) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 127558583795738) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 7305631310497920057364) (lf 7584194637) (lf 7584194637))) (node (node (lf 46731190542357) (lf 954875276826345479) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688749) (lf 8486484154289517969454) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 124809335324742) (lf 5839167571) (lf 5839167571)) (node (lf 16577773782) (lf 1044923084546768918) (lf 16577773782) (lf 16577773782))) (node (node (lf 8043618172539877081226) (lf 981880382318559260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 1035930176930496570) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 7231862344203410636812) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 990896381961420826) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3252619) (lf 7674692301558441803812) (lf 1171591)) (node (lf 99517413499043) (lf 810734801861902366) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 1022408384407977998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 990883187016384526) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81605370723245044590043142) (lf 783720902088310828) (lf 990910678028714046) (lf 81605370723245044590043142)) (node (lf 33538393350157) (lf 1026915279751987244) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 138003474546720) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 7674593213570546450452) (lf 7584210991) (lf 7584210991))) (node (node (lf 87421443301523) (lf 8926462030) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550840499) (lf 918833287546896436) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 7674485122781442850828) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260675) (lf 1044936278686498838) (lf 3260675) (lf 3260675))) (node (node (lf 18144022454287) (lf 102259816349724) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911276699) (lf 1026932872743518284) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 7010609501709550452748) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473723) (lf 990882088712699936) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646727) (lf 3408255) (lf 7969840207837843128358) (lf 1646727)) (node (lf 127004935774371) (lf 918821192918990878) (lf 127004935774371) (lf 127004935774371)) (node (lf 7822338331541218279556) (lf 1022420479438716948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541542568) (lf 7969885230639977381902) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3288473613) (lf 954858787440328750) (lf 3288473613) (lf 3288473613)) (node (lf 130304812884133) (lf 810743597954924590) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 1130506872374657072) (lf 130306155323589) (lf 130306155323589)) (node (lf 1666395640378834994) (lf 7969840197942238478356) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 5972893717) (lf 119855693889626) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740197) (lf 7822338323837052616762) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 990873291277369356) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 6936696432321592819738) (lf 3211535) (lf 3211535))) (node (node (lf 2080563215) (lf 119852807864348) (lf 2080563215) (lf 2080563215)) (node (lf 4094074909) (lf 1035953265466703950) (lf 4094074909) (lf 4094074909)) (node (lf 745551) (lf 990906276626694156) (lf 745551) (lf 745551)) (node (lf 3342663) (lf 7305703374689027883040) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 7674701306558673305632) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 8053981212) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819226783) (lf 1026940569324912730) (lf 12819226783) (lf 12819226783)) (node (lf 811075) (lf 7305586271203111387150) (lf 811075) (lf 811075))) (node (node (lf 13624254603) (lf 126450682527749) (lf 7674728336952530599984) (lf 13624254603)) (node (lf 12416524453) (lf 8486529181489698734110) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575395639430) (lf 127558583762966) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056431) (lf 7010456383720266088468) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 102263507501114) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 95665028448302) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 120958896332860) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121131093) (lf 990876590483390486) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008776339) (lf 810742494416699420) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228325415) (lf 8412679170193105797178) (lf 4228325415) (lf 4228325415)) (node (lf 119311441748119) (lf 6125039685380314759180) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211553) (lf 7674674281662374150170) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3457387) (lf 990910676015448096) (lf 106501)) (node (lf 12013887651) (lf 7822203200455068467230) (lf 12013887651) (lf 12013887651)) (node (lf 1515697) (lf 1022425976460066828) (lf 1515697) (lf 1515697)) (node (lf 134706081079461) (lf 7969714093854136991758) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 112711552835723) (lf 86866653331461) (lf 7969876246530466807864) (lf 112711552835723)) (node (lf 12550774955) (lf 8043618180232095678508) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 1022418281220735008) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 1044923084412551188) (lf 7315693613) (lf 7315693613))) (node (node (lf 83418980840614172431630340) (lf 112159112429644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914795094032) (lf 1026916380069101614) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 127558584238160) (lf 6107586627) (lf 6107586627)) (node (lf 2056411) (lf 6936723451720333836310) (lf 2056411) (lf 2056411))) (node (node (lf 15944730714125) (lf 95665565057052) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 1035940071326990412) (lf 12416622745) (lf 12416622745)) (node (lf 103972048106303450790821912) (lf 7010510422517748121612) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3522861) (lf 990900780007997466) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598023) (lf 3449251) (lf 6936768496512700645414) (lf 598023)) (node (lf 125905692598437) (lf 7896044219945569435678) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 1022420479036063758) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288167) (lf 7674638246268285353998) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 96217938911371) (lf 954857687928700972) (lf 990900782826569796) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 954857687056285740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 1022418281489170468) (lf 44535388921925) (lf 44535388921925)) (node (lf 909359) (lf 7010555462912068419604) (lf 909359) (lf 909359))) (node (node (lf 711652314142883974) (lf 1035944471454072916) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824083) (lf 98963563331636) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 5534689831825006821388) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 7969840199041750106134) (lf 3383707) (lf 3383707))) (node (node (lf 34636831121431) (lf 1026922976333217820) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150619963546) (lf 1026937269984591950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020867820241098) (lf 7969840193544191967244) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3547567) (lf 6936723457217891975200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 8926396423) (lf 1044943976341749798) (lf 1646725)) (node (lf 8486285992611741450374) (lf 981871586225799198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167501956) (lf 1022435872601735188) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909421) (lf 1044949472289357838) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 1026916381612605486) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 7822257252446690033710) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 127558583975984) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007251) (lf 7674701299961603538964) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 126451354222597) (lf 10268893333) (lf 10268893333)) (node (lf 99517816152213) (lf 8486421110491804434490) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206549) (lf 6124994649384040972300) (lf 134705007206549) (lf 134705007206549)) (node (lf 3326223) (lf 7969714100451206758426) (lf 3326223) (lf 3326223))) (node (node (lf 88521357615247) (lf 981901273039798300) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399665325) (lf 8043744303011894837332) (lf 103916399665325) (lf 103916399665325)) (node (lf 712735) (lf 5682263785514463297550) (lf 712735) (lf 712735)) (node (lf 3178833) (lf 1044931881311010848) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 990893083829141536) (lf 155653)) (node (lf 87421577519247) (lf 117655261069340) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 1026937271326900308) (lf 4228341791) (lf 4228341791)) (node (lf 14832836769) (lf 6936642382528994508814) (lf 14832836769) (lf 14832836769))) (node (node (lf 1646745) (lf 95666571690012) (lf 990893084902883376) (lf 1646745)) (node (lf 2751782949) (lf 7896161313535881281566) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 1130488178931875862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 6936651393026784149524) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 918833288956182580) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 837765195719196718) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1022435875017654328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 7969876226739257507860) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 783713199668314140) (lf 12416393365) (lf 12416393365)) (node (lf 134702591025301) (lf 981886979388588090) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 1044917586317459468) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293461) (lf 6789149501329412243482) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138823) (lf 3277151) (lf 7674728328156437577760) (lf 1138823)) (node (lf 10805829785) (lf 774706002561171486) (lf 10805829785) (lf 10805829785)) (node (lf 12819308721) (lf 1035953266137808996) (lf 12819308721) (lf 12819308721)) (node (lf 1859747) (lf 6493947546356924235790) (lf 1859747) (lf 1859747))) (node (node (lf 13624369291) (lf 774706006386376734) (lf 990906279042613296) (lf 13624369291)) (node (lf 8560118009301034123428) (lf 6862972516317008347180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416069) (lf 1022420479841370138) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 6051252713483388846100) (lf 2056395) (lf 2056395))) (node (node (lf 12013723795) (lf 981886982274367546) (lf 12013723795) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 954858786567913518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 1022431477373730878) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564565) (lf 6936696430122569564182) (lf 7852564565) (lf 7852564565))) (node (node (lf 120409073868947) (lf 981879282806915100) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396149973103820838) (lf 8486484160886587736122) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 135804116066455) (lf 7305631306099873546252) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195173) (lf 7969840201240773361690) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220741) (lf 3441009) (lf 6936768495413189017636) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 783713204097630238) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 127558583681036) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 1044925283033186318) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 918828891447050372) (lf 981871589245796382) (lf 7674728343549600366652) (lf 918828891447050372)) (node (lf 12550758563) (lf 918828887218683948) (lf 12550758563) (lf 12550758563)) (node (lf 5167996995) (lf 1130507970812559392) (lf 5167996995) (lf 5167996995)) (node (lf 15906676909) (lf 7305649324896429572116) (lf 15906676909) (lf 15906676909))) (node (node (lf 954846693886673028) (lf 117653516173319) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879686313) (lf 7896044232040197341236) (lf 11879686313) (lf 11879686313)) (node (lf 14295916691) (lf 5903597691702104670220) (lf 14295916691) (lf 14295916691)) (node (lf 25502253116) (lf 1044926383081701398) (lf 25502253116) (lf 25502253116))) (node (node (lf 33537319477261) (lf 963869282075574300) (lf 33537319477261) (lf 33537319477261)) (node (lf 11584834534455804051482) (lf 954875279242330188) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384969) (lf 7010555458514021908492) (lf 14564384969) (lf 14564384969)) (node (lf 3309873) (lf 6125057710773940551712) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335897) (lf 3416479) (lf 6936804525309719674918) (lf 335897)) (node (lf 8412526037914533249156) (lf 837756400163045406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904068) (lf 1022399588717477908) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 990895281644470286) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 783713206178758790) (lf 94566926385196) (lf 990906280519008326) (lf 783713206178758790)) (node (lf 95119232770189) (lf 1026915280557473836) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 846767996055027750) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792662171696) (lf 7674674278363839266836) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1253401) (lf 1026938371710943318) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 8043744285419708792884) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307530437) (lf 6493920523659648335884) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 1044939577221431318) (lf 3293449) (lf 3293449))) (node (node (lf 17044242358287) (lf 963882476215304220) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064504349) (lf 1035945568885194830) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853205) (lf 990896381021896716) (lf 14832853205) (lf 14832853205)) (node (lf 3260741) (lf 7969741125347505913888) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286727) (lf 3211609) (lf 7305757417884556427296) (lf 286727)) (node (lf 7010483411371519295630) (lf 119854284357660) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 981902374027870294) (lf 4228341791) (lf 4228341791)) (node (lf 1777873) (lf 7969660050658608447502) (lf 1777873) (lf 1777873))) (node (node (lf 1006739467) (lf 102263507337244) (lf 7305757426680649449520) (lf 1006739467)) (node (lf 3825541157) (lf 954849990474891294) (lf 3825541157) (lf 3825541157)) (node (lf 118210990497987) (lf 1022420479572934678) (lf 118210990497987) (lf 118210990497987)) (node (lf 13355938164704931299370) (lf 990874391325884436) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14027071633) (lf 981883683739484212) (lf 14027071633) (lf 14027071633)) (node (lf 26941189316623) (lf 8043699246124900122670) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1022424880169648188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 990906277163565076) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 86866653331484) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424759972) (lf 102262635085882) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401683) (lf 6789095450437302304780) (lf 5973401683) (lf 5973401683)) (node (lf 3227927) (lf 1044926383350136858) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3424613) (lf 7674737335355692335136) (lf 1335435)) (node (lf 1335331) (lf 8486276979910565527582) (lf 1335331) (lf 1335331)) (node (lf 1564833) (lf 1022405085738827788) (lf 1564833) (lf 1564833)) (node (lf 107598678076771388835266596) (lf 6125039686479826386958) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42333143965709) (lf 783713205641134110) (lf 7674692312553558081592) (lf 42333143965709)) (node (lf 3959791659) (lf 6862999537914772619308) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 1022435873004388378) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 6936696429023057936404) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 102263641997370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 963865985285799982) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 127558584139844) (lf 14027432081) (lf 14027432081)) (node (lf 16443416757) (lf 7674566193072293806102) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983952621714) (lf 837765192095219740) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 1026922977138868282) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1044923083875680268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326245) (lf 7305766421785276301338) (lf 3326245) (lf 3326245)))) (node (node (node (lf 188423) (lf 3391859) (lf 7674674287159932289060) (lf 188423)) (node (lf 95119098552483) (lf 810734799580200990) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161584323) (lf 1130488178395004942) (lf 14161584323) (lf 14161584323)) (node (lf 1612349146651181126) (lf 7231871352502177021966) (lf 1612349146651181126) (lf 1612349146651181126))) (node (node (lf 81604190059559036492267526) (lf 86870479208478) (lf 127558114312252) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 918828890037256236) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 1022435873407041568) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 6789149498030877360148) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 126450682937349) (lf 1237015) (lf 1237015)) (node (lf 434227) (lf 837768494790950964) (lf 434227) (lf 434227)) (node (lf 14698569923) (lf 6936615359831718608908) (lf 14698569923) (lf 14698569923)) (node (lf 25636487230) (lf 6936804516513626652694) (lf 25636487230) (lf 25636487230))) (node (node (lf 10478020865789331144716) (lf 98963563118620) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105016045559963) (lf 8486484170782192386124) (lf 105016045559963) (lf 105016045559963)) (node (lf 977398781112287384) (lf 7969822179145682452492) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277113) (lf 7010501426313609642016) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187975) (lf 3539325) (lf 1044936279760240678) (lf 1187975)) (node (lf 6912598055) (lf 8043699237328807100446) (lf 6912598055) (lf 6912598055)) (node (lf 117111747322053) (lf 1130500273425743892) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608659657) (lf 7674728318260832927758) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473615) (lf 837765197128482862) (lf 127558114476112) (lf 3288473615)) (node (lf 130304007577765) (lf 6862999539014284247086) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 1022418282294476848) (lf 112713566560397) (lf 112713566560397)) (node (lf 958515) (lf 7010609506107596963860) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 1026940570734198874) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337364) (lf 981883682867068980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007239381) (lf 7231790286609372577804) (lf 134705007239381) (lf 134705007239381)) (node (lf 3260685) (lf 6125039693076896153626) (lf 3260685) (lf 3260685))) (node (node (lf 2080595983) (lf 112158239719452) (lf 2080595983) (lf 2080595983)) (node (lf 4094124061) (lf 1035947767908483150) (lf 4094124061) (lf 4094124061)) (node (lf 121510666338508) (lf 7969885229540465754124) (lf 121510666338508) (lf 121510666338508)) (node (lf 3211591) (lf 6936768493214165762080) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 1044938478380875808) (lf 548875)) (node (lf 855771900802154638) (lf 125352379449372) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228243487) (lf 1035945570093285462) (lf 4228243487) (lf 4228243487)) (node (lf 120960776274080) (lf 6124994650483552600078) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 9597722763) (lf 116557158711324) (lf 1044938479454617648) (lf 9597722763)) (node (lf 12416524455) (lf 963857189729648670) (lf 12416524455) (lf 12416524455)) (node (lf 963880284776317062) (lf 1022435872735952918) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941707) (lf 6493947549655459119124) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 98964972896308) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510351) (lf 963865983540903982) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302181903) (lf 1022431477239513148) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 6936669408524805292054) (lf 2007157) (lf 2007157))) (node (node (lf 50029859676187) (lf 1035914782559158300) (lf 50029859676187) (lf 50029859676187)) (node (lf 9002857885867424645268) (lf 954865383100809274) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839052823) (lf 7969687071156861091852) (lf 5839052823) (lf 5839052823)) (node (lf 3162395) (lf 990888685379911706) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3457383) (lf 7969930276531855818784) (lf 1597603)) (node (lf 12013838499) (lf 6862972508620426952734) (lf 12013838499) (lf 12013838499)) (node (lf 1548465) (lf 1022420478901846028) (lf 1548465) (lf 1548465)) (node (lf 134705812644037) (lf 7010483402019495477262) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81000834017446539126980612) (lf 837756401035460638) (lf 7674701319752812838968) (lf 81000834017446539126980612)) (node (lf 3959775243) (lf 810742498443296812) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 1022407286104293408) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 7674566191972782178324) (lf 7584194605) (lf 7584194605))) (node (node (lf 46732801187861) (lf 963882479369502796) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 981880383795314734) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 127558584156230) (lf 6107603027) (lf 6107603027)) (node (lf 206716307144792) (lf 6125057705276382412822) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 18143888236565) (lf 1026916379263352860) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279119913) (lf 102262635364410) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 7674584201973245181964) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375405) (lf 7969876230037792391194) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3375481) (lf 990895283120865316) (lf 1237127)) (node (lf 125905692565667) (lf 810734802398773278) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1022413881966198798) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 6936768483318561112078) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 87420906365067) (lf 810742499852582956) (lf 127558114328638) (lf 87420906365067)) (node (lf 59926403915789) (lf 94566053691436) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698504331) (lf 127558583844896) (lf 14698504331) (lf 14698504331)) (node (lf 909415) (lf 990883187419037716) (lf 909415) (lf 909415))) (node (node (lf 118207768879251) (lf 963886877416013908) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 963869282075787316) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 7969633027961332547596) (lf 48933972369429) (lf 48933972369429)) (node (lf 3416479) (lf 7010609507207108591638) (lf 3416479) (lf 3416479))) (node (node (lf 34636831121435) (lf 954865381221548060) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911211163) (lf 112158240014412) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 7231970430594467725324) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506491) (lf 1044925284241145888) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187973) (lf 3441023) (lf 990895283255083046) (lf 1187973)) (node (lf 127005338443943) (lf 918821193455861790) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 1130506870495608852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 990900779202691086) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957261) (lf 963865986695086126) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 810743598491795502) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1022431476434206768) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 990895282047123476) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 1035953265466703877) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740181) (lf 7896125300132025040954) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 1044916486805815308) (lf 134704738771093) (lf 134704738771093)) (node (lf 3244303) (lf 7010483408616565243930) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 125351037091868) (lf 4228112407) (lf 4228112407)) (node (lf 4094009373) (lf 125352379449422) (lf 4094009373) (lf 4094009373)) (node (lf 6107553823) (lf 990910674673270796) (lf 6107553823) (lf 6107553823)) (node (lf 3440973) (lf 7674638256163890004000) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 7969849211738563002400) (lf 1138821)) (node (lf 10625473221738958618640) (lf 6420241643651337650206) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911243935) (lf 1026940569861783642) (lf 105015911243935) (lf 105015911243935)) (node (lf 811043) (lf 990874390923231246) (lf 811043) (lf 811043))) (node (node (lf 10403045515) (lf 8926396444) (lf 7969876242132420296752) (lf 10403045515)) (node (lf 15637749925) (lf 1026907583976079390) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 1022405086678351898) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 7674539170375017906196) (lf 1958091) (lf 1958091))) (node (node (lf 10403094675) (lf 102263641718842) (lf 10403094675) (lf 10403094675)) (node (lf 105015105904783) (lf 95665565319214) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434573) (lf 124809335242812) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 1044919786011836438) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194820755) (lf 837764092583575580) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228325399) (lf 8486466146488078221370) (lf 4228325399) (lf 4228325399)) (node (lf 135804250415303) (lf 6493974566855176880140) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244321) (lf 990893083426488346) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3539307) (lf 1044953871543894048) (lf 172037)) (node (lf 8338730055520019054755) (lf 7895990176750040891422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1515681) (lf 1022431474018287628) (lf 1515681) (lf 1515681)) (node (lf 130307497435301) (lf 990879888481452046) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552868493) (lf 86870478929950) (lf 7969930289725995352120) (lf 112711552868493)) (node (lf 11611234443) (lf 8412553061706957799468) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 846764697520144416) (lf 15638143177) (lf 15638143177)) (node (lf 893005) (lf 6125057704176870785044) (lf 893005) (lf 893005))) (node (node (lf 83418980840616371656237060) (lf 112159112495180) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124826914660876304) (lf 1026916380605972526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586579) (lf 124809335472216) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 7231871356900223533078) (lf 2056379) (lf 2056379))) (node (node (lf 33537051025429) (lf 837768490630152220) (lf 33537051025429) (lf 33537051025429)) (node (lf 101716906541208) (lf 112157702864972) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691900403601495359512) (lf 7969741114352389636108) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3457327) (lf 990906277566218266) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335877) (lf 3187075) (lf 7231916401692590342182) (lf 335877)) (node (lf 125906229469349) (lf 8043618172535514284062) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042086981) (lf 1022421578547707918) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 990888684574605326) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6420178585566483398790) (lf 963864887183458348) (lf 1044943978355015748) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 8043744281021662281772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 846766896543399972) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 7305703368091958116372) (lf 7449731119) (lf 7449731119))) (node (node (lf 7895918115861830975622) (lf 116557158940756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 837768498751226002) (lf 98964100202548) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544308436063486623764) (lf 5682263784414951669772) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 990895282181341206) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 102262098051100) (lf 2214846487) (lf 2214846487)) (node (lf 9224218816401005428890) (lf 116555749425230) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867820241050) (lf 990895281510252556) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3424579) (lf 7010510433512864399392) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1253521) (lf 86870344319004) (lf 7969930279830390702118) (lf 1253521)) (node (lf 1035920284480454790) (lf 1026907583170592798) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 124809334915092) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 127558113935374) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 1035923578652311557) (lf 9731956877) (lf 9731956877)) (node (lf 8707655931444491223180) (lf 7896044228741662457902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 846777891659677752) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 990896381558767636) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 126451891093509) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447589) (lf 918836586081779770) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 6493929530858903093260) (lf 134704470204565) (lf 134704470204565)) (node (lf 3178773) (lf 990879889286758426) (lf 3178773) (lf 3178773))) (node (node (lf 105014166282395) (lf 116555749425180) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685058221) (lf 963886876543598676) (lf 12685058221) (lf 12685058221)) (node (lf 647199) (lf 5903624714399380570126) (lf 647199) (lf 647199)) (node (lf 3244369) (lf 6936804522011184791584) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 1044936279357587488) (lf 548869)) (node (lf 105014032031895) (lf 117655797940252) (lf 105014032031895) (lf 105014032031895)) (node (lf 516155) (lf 116556286525524) (lf 516155) (lf 516155)) (node (lf 1810641) (lf 7010429358823966933006) (lf 1810641) (lf 1810641))) (node (node (lf 1646761) (lf 98964972404764) (lf 1044936280431329328) (lf 1646761)) (node (lf 3288670247) (lf 8043735266125826129950) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 1022405086409916438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 7010438369321756573716) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 98964972617780) (lf 11879456909) (lf 11879456909)) (node (lf 34637904994347) (lf 837765196256067630) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707800064226900869260) (lf 127558584041528) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 990899680093700116) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 810734797835190300) (lf 14563877013) (lf 14563877013)) (node (lf 103915996881045) (lf 1026922976333381690) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 5903651734897633214476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326229) (lf 7010510430214329516058) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3318163) (lf 7969876233336327274528) (lf 1204359)) (node (lf 10805829777) (lf 7895981169550786134046) (lf 10805829777) (lf 10805829777)) (node (lf 12819308705) (lf 138001326563388) (lf 12819308705) (lf 12819308705)) (node (lf 1876069) (lf 6936669404126758780942) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 783713199668314117) (lf 1044949474571059248) (lf 7453250302387237781643)) (node (lf 1400875) (lf 8043564137036567134252) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 1130507970409906202) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 6125039689778361270292) (lf 2056363) (lf 2056363))) (node (node (lf 14161207443) (lf 981886979388424199) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 8043744282121173909550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 124809335259198) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564533) (lf 7010483406417541988374) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073868939) (lf 1035922479140667420) (lf 120409073868939) (lf 120409073868939)) (node (lf 1396149973103820822) (lf 981886980865081402) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1108004270019068102) (lf 7674566187574735667212) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227941) (lf 990895282449776666) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3457393) (lf 7674638258362913259556) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 783713204634501150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97322144410151951708749891) (lf 1022398488803180558) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003056068993060733092) (lf 6494001589552452780046) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918828891648401540) (lf 1035914782559158277) (lf 7969876248729490063420) (lf 918828891648401540)) (node (lf 12550758539) (lf 7822338316140471222316) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 1022424878290599968) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 990882087907393556) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230218758660702340) (lf 117656804573262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 8043618184630142189620) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 6124958620587021942796) (lf 14698602707) (lf 14698602707)) (node (lf 208914994790460) (lf 6936768487716607623190) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 33537050976269) (lf 981883680853491740) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834534455803985946) (lf 8043744298613848326220) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564384921) (lf 7674638245168773726220) (lf 14564384921) (lf 14564384921)) (node (lf 3424565) (lf 6493992592248802672672) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598041) (lf 3441021) (lf 7305739406784581795878) (lf 598041)) (node (lf 8412526040113556504708) (lf 918821190637289502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289283) (lf 1022401787740766228) (lf 117111747289283) (lf 117111747289283)) (node (lf 8781695141208057757862) (lf 1044938477172916238) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 94566926450732) (lf 1044949476047454278) (lf 1187857)) (node (lf 103915460059277) (lf 1026915281094344748) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 1022420480646676518) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 7969822183543728963604) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 117656670568534) (lf 1677910037) (lf 1677910037)) (node (lf 31339638464533) (lf 963869283820683316) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 6789068428839538032652) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326217) (lf 7969876227838769135638) (lf 3326217) (lf 3326217))) (node (node (lf 34636696870935) (lf 981896874993221660) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094124085) (lf 117655261069390) (lf 4094124085) (lf 4094124085)) (node (lf 14832853197) (lf 1044939576550342668) (lf 14832853197) (lf 14832853197)) (node (lf 3293509) (lf 990883188224344096) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 7674692299359418548256) (lf 548871)) (node (lf 720663361889681550) (lf 119854821228572) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228243487) (lf 981902374564741206) (lf 4228243487) (lf 4228243487)) (node (lf 14564335777) (lf 990873291411587086) (lf 14564335777) (lf 14564335777))) (node (node (lf 1812045835) (lf 102263641554972) (lf 7674692308155511570480) (lf 1812045835)) (node (lf 3825606697) (lf 8043744273325080887326) (lf 3825606697) (lf 3825606697)) (node (lf 127007083520195) (lf 1022425977131155478) (lf 127007083520195) (lf 127007083520195)) (node (lf 1958125) (lf 1044917586854330388) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 1026919680013271092) (lf 14027202705) (lf 14027202705)) (node (lf 34637904994319) (lf 8412634127599762243630) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465223) (lf 891816086956720188) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 127558113984532) (lf 1859763) (lf 1859763))) (node (node (lf 7969822190145161576596) (lf 954849988058529820) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857885867424759956) (lf 7896161328929044070458) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401671) (lf 6936669403027247153164) (lf 5973401671) (lf 5973401671)) (node (lf 3277079) (lf 6936768489915630878746) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3457381) (lf 7969885240535582031904) (lf 1597579)) (node (lf 2617548835) (lf 774706004842872862) (lf 2617548835) (lf 2617548835)) (node (lf 12685090977) (lf 1022413881831981068) (lf 12685090977) (lf 12685090977)) (node (lf 134706081112293) (lf 6493974567954688507918) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 42334217805837) (lf 810734803271188510) (lf 7969840217733447778360) (lf 42334217805837)) (node (lf 3020251147) (lf 810742496161595436) (lf 3020251147) (lf 3020251147)) (node (lf 14564270279) (lf 124809334964250) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 7010483405318030360596) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 102263507845178) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 963865985822670894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912656949392) (lf 1022431477910601798) (lf 114912656949392) (lf 114912656949392)) (node (lf 134705476960436) (lf 7969714098252183502870) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 981886983952621706) (lf 95662746484764) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3825639465) (lf 1026922977675739194) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270018969750) (lf 6789140486433576091660) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162407) (lf 7674701303260138422298) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3424627) (lf 990893084097576996) (lf 319495)) (node (lf 99517145063587) (lf 7896017198347805163550) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 1022405085873045518) (lf 13624729795) (lf 13624729795)) (node (lf 1612349146651181094) (lf 7305658328797149446158) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 81605370651179753903570950) (lf 86870345056286) (lf 7969876249829001691198) (lf 81605370651179753903570950)) (node (lf 33538393350181) (lf 963864884029276204) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 120957017284640) (lf 14698520779) (lf 14698520779)) (node (lf 925807) (lf 6936723450620822208532) (lf 925807) (lf 925807))) (node (node (lf 5838725143) (lf 8926396494) (lf 5838725143) (lf 5838725143)) (node (lf 3959857203) (lf 7822338320538517733428) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 7010402336126691033100) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 7674674279463350894614) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 98964099989532) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 981896876469731404) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 990893082486964236) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 7674584212968361459744) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253511) (lf 3359103) (lf 7010609516003201613862) (lf 1253511)) (node (lf 88859811084653856798556166) (lf 8412634118803669221406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 1022418280415428628) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659625) (lf 1044942875219492878) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 837765192095219719) (lf 127558114541656) (lf 5435957263)) (node (lf 103915728511117) (lf 810743595673223214) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 846773493613166640) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7231970434992514236436) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 1035947767908483077) (lf 2214797333) (lf 2214797333)) (node (lf 93091568007182266614972436) (lf 98964100481076) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510599237781) (lf 7674512144379207122956) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293453) (lf 6493974574551758274586) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 116553870327836) (lf 4228112411) (lf 4228112411)) (node (lf 33538661785629) (lf 119854284357710) (lf 33538661785629) (lf 33538661785629)) (node (lf 6107619407) (lf 990900779068473356) (lf 6107619407) (lf 6107619407)) (node (lf 3227975) (lf 7010555469509138186272) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 7231979448788838760480) (lf 286739)) (node (lf 855771350710796430) (lf 126451354222620) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 117655798153302) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 6936651389728249266190) (lf 827491) (lf 827491))) (node (node (lf 10403029131) (lf 119852807454725) (lf 7674701315354766327856) (lf 10403029131)) (node (lf 15637749927) (lf 981871587702292510) (lf 15637749927) (lf 15637749927)) (node (lf 1035937878814244998) (lf 120956346195990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 6789095454835348815892) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 98964972961844) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155303) (lf 981880382318821422) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364581849158054887438) (lf 972880880249536572) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 991349) (lf 7010456384819777716246) (lf 991349) (lf 991349))) (node (node (lf 50031738724379) (lf 86868935032860) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228325427) (lf 954865383637680186) (lf 4228325427) (lf 4228325427)) (node (lf 12617969311018801217558) (lf 990876589812301836) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3490077) (lf 6936804518712649908250) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 990906277968871456) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 7527055295275178770462) (lf 11476983971) (lf 11476983971)) (node (lf 1548449) (lf 1130506869958737932) (lf 1548449) (lf 1548449)) (node (lf 134705812644005) (lf 7305631307199385174030) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81000834017453136398098436) (lf 837756401169678366) (lf 990896383974686776) (lf 81000834017453136398098436)) (node (lf 11745468587) (lf 837764093925867564) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 1022408385615937568) (lf 15638012101) (lf 15638012101)) (node (lf 893029) (lf 7969714097152671875092) (lf 893029) (lf 893029))) (node (node (lf 83417800140907063963435012) (lf 981896877879017548) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695672337) (lf 981880384332185646) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 1022435876628267088) (lf 6107619411) (lf 6107619411)) (node (lf 206716307144760) (lf 6494001593950499291158) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 18143888236557) (lf 1035923578652311580) (lf 18143888236557) (lf 18143888236557)) (node (lf 11511308765289616048152) (lf 963882476215320652) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865689) (lf 990882087370522636) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440941) (lf 990899680496353306) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3408249) (lf 990906278237306916) (lf 1368199)) (node (lf 125906229436579) (lf 7527109338470707314718) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 1022418280012775438) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777063) (lf 7010555459613533536270) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 96216999387275) (lf 837764097616855084) (lf 7674737355146901635140) (lf 96216999387275)) (node (lf 90671650296583557193433100) (lf 8043735273822407524396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 981896882577490058) (lf 138004279853088) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927727) (lf 6789194534027151147028) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171548823) (lf 1026937272199315540) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 981883680853704756) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 990869992742436876) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 7305757412386998288406) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 963872580610506780) (lf 2214846491) (lf 2214846491)) (node (lf 9224227824150620029098) (lf 963886874261880910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 7305757406889440149516) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522875) (lf 6494001599448057430048) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253509) (lf 3473791) (lf 7674701309857208188966) (lf 1253509)) (node (lf 127005338427555) (lf 954849988058923038) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670170696942895236) (lf 1022425976996937748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541313192) (lf 1044943974731137038) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3288604689) (lf 981880385204600878) (lf 3288604689) (lf 3288604689)) (node (lf 130304812884109) (lf 7527109347266800336942) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 124809335144496) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056437) (lf 1044938477575569428) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 125353251962980) (lf 5972959257) (lf 5972959257)) (node (lf 103915996995749) (lf 8043699252721969889338) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206597) (lf 5682272791614206427148) (lf 134705007206597) (lf 134705007206597)) (node (lf 3260687) (lf 7231844337501482516506) (lf 3260687) (lf 3260687))) (node (node (lf 4228112399) (lf 7516831772) (lf 4228112399) (lf 4228112399)) (node (lf 12685107381) (lf 126451354222670) (lf 12685107381) (lf 12685107381)) (node (lf 745503) (lf 1044953870201716748) (lf 745503) (lf 745503)) (node (lf 3457357) (lf 7969786161343779700768) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 990896382364074016) (lf 1204357)) (node (lf 1297054836638056472) (lf 6641602572536254922782) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 105015844126878) (lf 1035947768579670106) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 1044917586451677198) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 9060614172) (lf 1044942877501194288) (lf 11476787339)) (node (lf 12416589993) (lf 1026907584512950302) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 1130491477735243802) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 7969687075554907602964) (lf 1958059) (lf 1958059))) (node (node (lf 12013707411) (lf 954865384510095418) (lf 12013707411) (lf 12013707411)) (node (lf 105015105872015) (lf 8043735274921919152174) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523155985) (lf 138003474776124) (lf 44535523155985) (lf 44535523155985)) (node (lf 958565) (lf 6125039690877872898070) (lf 958565) (lf 958565))) (node (node (lf 102815008776331) (lf 94563234840604) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825524759) (lf 963872582355566650) (lf 3825524759) (lf 3825524759)) (node (lf 119311441649815) (lf 6789122472035066576908) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277089) (lf 1044936278954934298) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3285391) (lf 127558114082848) (lf 303109)) (node (lf 1351717) (lf 8043564129339985739806) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 1022435872064864268) (lf 1450145) (lf 1450145)) (node (lf 134705543946405) (lf 1044923084009897998) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 774698310208405636) (lf 954849991481524254) (lf 990906279579484216) (lf 774698310208405636)) (node (lf 11745452195) (lf 8486340038001930223660) (lf 11745452195) (lf 11745452195)) (node (lf 8560262142083443769540) (lf 1022420480244023328) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 892973) (lf 6789140490831622602772) (lf 892973) (lf 892973))) (node (node (lf 117110136283283) (lf 112159246712908) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 1035923579323858990) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 127558584303704) (lf 14430150867) (lf 14430150867)) (node (lf 25502318700) (lf 7305658333195195957270) (lf 25502318700) (lf 25502318700))) (node (node (lf 33537051025421) (lf 918833285130780700) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 112158239735884) (lf 1531963) (lf 1531963)) (node (lf 12691900403601361141784) (lf 990883186882166796) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211569) (lf 990910675612794906) (lf 3211569) (lf 3211569)))) (node (node (node (lf 204817) (lf 3219847) (lf 7674638259462424887334) (lf 204817)) (node (lf 125906229502117) (lf 8412553054010376405022) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 1022431474152505358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1044936278149627918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 711647915559436422) (lf 981879285692973100) (lf 1044949475913236548) (lf 711647915559436422)) (node (lf 90673421238059478307602444) (lf 8412697176895033917484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124497688531386436) (lf 1022420480512458788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 7674638249566820237332) (lf 16040911023) (lf 16040911023))) (node (node (lf 963853893275631750) (lf 116557159006292) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1482805) (lf 8043735278220454035508) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 5903624713299868942348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 1044938477709787158) (lf 3211529) (lf 3211529))) (node (node (lf 34636831121423) (lf 102262634922012) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227823600260169882) (lf 116556286296142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867820175514) (lf 1044938477038698508) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3178821) (lf 7231871362397781671968) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384593) (lf 86870478536732) (lf 127558114132006) (lf 1384593)) (node (lf 1035923583082487942) (lf 1035914782559551518) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 47834058006599) (lf 138003474448404) (lf 47834058006599) (lf 47834058006599)) (node (lf 893003) (lf 5903633724897170210836) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 95666438012974) (lf 10805715087) (lf 10805715087)) (node (lf 8707709976289488486540) (lf 8043618181331607306286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1022420481854636088) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 1044939577087213588) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 8926462064) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447573) (lf 918836586618650682) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406084) (lf 6936651388628737638412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195157) (lf 1044923084815204378) (lf 3195157) (lf 3195157))) (node (node (lf 88521357582479) (lf 116556286296092) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916332548268) (lf 8412697198885266473044) (lf 103916332548268) (lf 103916332548268)) (node (lf 1576309353374924830) (lf 6124985643284297842702) (lf 1576309353374924830) (lf 1576309353374924830)) (node (lf 3260753) (lf 7010591498306157215776) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 7010609512704666730528) (lf 90119)) (node (lf 105014032031887) (lf 1026940568519524380) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 8412697199984778100822) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832771233) (lf 7231790287708884205582) (lf 14832771233) (lf 14832771233))) (node (node (lf 7379454317793767374980) (lf 98959536390151) (lf 7010609521500759752752) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 8412670147600688250910) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 1022408384944848918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 7305586274501646270484) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 954862085975212084) (lf 14026940557) (lf 14026940557)) (node (lf 26941189349391) (lf 918829986730311726) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 855787289937690684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 1044942875622146068) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 837756396002066460) (lf 12416458905) (lf 12416458905)) (node (lf 134702322458773) (lf 1035930175722340410) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 6125012663782550487052) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 7969741122048971030554) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3514795) (lf 990899680899006496) (lf 1597575)) (node (lf 1319071) (lf 8043555122140730982430) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 1022398488668962828) (lf 1564857) (lf 1564857)) (node (lf 13134604257418382426180) (lf 7010456380421731205134) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1155085) (lf 783713205506916382) (lf 127558114213936) (lf 1155085)) (node (lf 3154485291) (lf 783720900679024684) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 1022425977399590938) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 6493974571253223391252) (lf 1663147) (lf 1663147))) (node (node (lf 12013756563) (lf 1026922978548154426) (lf 12013756563) (lf 12013756563)) (node (lf 8781442908838841073806) (lf 8412679163596036030510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226405969936) (lf 127558584090686) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443547861) (lf 7231844335302459260950) (lf 16443547861) (lf 16443547861))) (node (node (lf 837756402512576650) (lf 94565516541980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1396146674166186006) (lf 981886981401952314) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 972895731106496662) (lf 7969714092754625363980) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260709) (lf 1044938477978222618) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1613957) (lf 3482023) (lf 990888686051000356) (lf 1613957)) (node (lf 88255274414891845003001860) (lf 6862999530218191224862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 1022399588314824718) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 6789149494732342476814) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1171471) (lf 1035914782559158279) (lf 7674737350748855124028) (lf 1171471)) (node (lf 1417261) (lf 8412634126500250615852) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 1022425977802244128) (lf 6107553867) (lf 6107553867)) (node (lf 130307430383788) (lf 1044925283435839508) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 954862087049461892) (lf 119855693643854) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 797232803100295312) (lf 8486340042399976734772) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 6493893502061884063756) (lf 14430134467) (lf 14430134467)) (node (lf 208914994790460) (lf 7674638250666331865110) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10478020867438799962132) (lf 1026919677798285340) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11584825526706189451290) (lf 963882477960216652) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14564368585) (lf 990888684440387596) (lf 14564368585) (lf 14564368585)) (node (lf 3522869) (lf 6789140497428692369440) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3473789) (lf 7674674288259443916838) (lf 598057)) (node (lf 8412526040113757855876) (lf 7822338308443889827870) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 1022405086275698708) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 990896381156114446) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 127558114394182) (lf 1140973581)) (node (lf 103915728511141) (lf 1035922480349102124) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 1022431475763118118) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 990893083023835156) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 117656804786262) (lf 2214797335) (lf 2214797335)) (node (lf 33538661720085) (lf 963869284357554228) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 6936642381429482881036) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195149) (lf 127558114000918) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1026932871938015260) (lf 2080595991) (lf 2080595991)) (node (lf 33539064438813) (lf 117655797940302) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733455565) (lf 1044942875085275148) (lf 121510733455565) (lf 121510733455565)) (node (lf 3342661) (lf 1044926383752790048) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 7969840204539308245024) (lf 155659)) (node (lf 855771900802187414) (lf 1035953265466703900) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 516143) (lf 1026938370301657174) (lf 516143) (lf 516143)) (node (lf 1777825) (lf 5682272792713718054926) (lf 1777825) (lf 1777825))) (node (node (lf 5033271307) (lf 8926117916) (lf 7969840213335401267248) (lf 5033271307)) (node (lf 11342766245) (lf 8412679154799943008286) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 1022431474689376278) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 5903651739295679725588) (lf 1941731) (lf 1941731))) (node (node (lf 7674638256168252850316) (lf 1035926877187244037) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34637770711055) (lf 918829989012013102) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 1022425979681292348) (lf 44535523106831) (lf 44535523106831)) (node (lf 1728691) (lf 5903651740395191353366) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 963857187447488540) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 8043735281518988918842) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401623) (lf 7010456379322219577356) (lf 5973401623) (lf 5973401623)) (node (lf 3293463) (lf 7010555466210603302938) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3359079) (lf 990900780410650656) (lf 1335443)) (node (lf 11208532131) (lf 774706005379743774) (lf 11208532131) (lf 11208532131)) (node (lf 1548473) (lf 1022418279878557708) (lf 1548473) (lf 1548473)) (node (lf 130307766132933) (lf 6789122473134578204686) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 80999653353768227677749252) (lf 810734797835190279) (lf 990895284463042616) (lf 80999653353768227677749252)) (node (lf 3959808043) (lf 7896017206044386557996) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 138003474497562) (lf 15638012103) (lf 15638012103)) (node (lf 925805) (lf 7231844334202947633172) (lf 925805) (lf 925805))) (node (node (lf 29139004497941) (lf 112159112151116) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 8412697177994545545262) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1022435875957178438) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 990879889018322966) (lf 16577781975) (lf 16577781975))) (node (node (lf 981886983751221386) (lf 963865983540641820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825639449) (lf 1035930176393625658) (lf 3825639449) (lf 3825639449)) (node (lf 1108003719927611542) (lf 6936714439023520940044) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227943) (lf 7969849208440028119066) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3473779) (lf 1044936279626022948) (lf 581639)) (node (lf 125905424130211) (lf 8043591150937750011934) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161600707) (lf 1022407284896333838) (lf 14161600707) (lf 14161600707)) (node (lf 13208364209366475784230) (lf 7969741115451901263886) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 81605370723237347941498886) (lf 86869471903751) (lf 7969930293024530235454) (lf 81605370723237347941498886)) (node (lf 26941055082509) (lf 981879282807193644) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 124809335013408) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 7010510426915794632724) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517438318590189256710) (lf 7516831751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 483379) (lf 8043699249423435006004) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 7305550241306580729868) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 990893083158052886) (lf 3195139) (lf 3195139))) (node (node (lf 18144022454295) (lf 918836583665713180) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399583387) (lf 981896877006602316) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107586587) (lf 1044936278015410188) (lf 6107586587) (lf 6107586587)) (node (lf 3391803) (lf 7969732118148251156512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 3383707) (lf 7674692302657953431590) (lf 1384583)) (node (lf 96218610196643) (lf 8486421095098641645598) (lf 96218610196643) (lf 96218610196643)) (node (lf 125908377247941) (lf 846758100450377748) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541542600) (lf 7674737325460087685134) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2214731789) (lf 918829990421299246) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 8043591159733843034158) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 1022420481317765168) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 7674692292762348781588) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 119855693824090) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025196665124454420) (lf 918836583800078394) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771141) (lf 7969660049559096819724) (lf 134704738771141) (lf 134704738771141)) (node (lf 3162383) (lf 6789122479731647971354) (lf 3162383) (lf 3162383))) (node (node (lf 34636696838159) (lf 117653516173340) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 119854821228622) (lf 4094074925) (lf 4094074925)) (node (lf 745559) (lf 7969930265536739541004) (lf 745559) (lf 745559)) (node (lf 3260743) (lf 7231916398394055458848) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 7305766425083811184672) (lf 548899)) (node (lf 1318945) (lf 126451891093532) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 8486529214475047567450) (lf 12819325087) (lf 12819325087)) (node (lf 843875) (lf 7010438366023221690382) (lf 843875) (lf 843875))) (node (node (lf 11476770955) (lf 119855693643804) (lf 990896383437815856) (lf 11476770955)) (node (lf 11879653541) (lf 981871588239163422) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 124809334931478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 6936669407425293664276) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 918836587491065914) (lf 1812127763) (lf 1812127763)) (node (lf 97318524477583) (lf 1026916379263615022) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1022435875286089788) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 7305604289999667413014) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590957988797898440714) (lf 86869471903772) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825623079) (lf 8043744288718243676218) (lf 3825623079) (lf 3825623079)) (node (lf 119311441748167) (lf 1044919785340747788) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178785) (lf 7010591495007622332442) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3391851) (lf 1044949473497317408) (lf 1089541)) (node (lf 12013854883) (lf 783713201815928862) (lf 12013854883) (lf 12013854883)) (node (lf 12416589985) (lf 1022421578413490188) (lf 12416589985) (lf 12416589985)) (node (lf 128108474179749) (lf 7674566188674247294990) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95117487743115) (lf 918821190502694917) (lf 7674728341350577111096) (lf 95117487743115)) (node (lf 11611234467) (lf 7896044227642150830124) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 1022413883174158368) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 990879888884105236) (lf 7315693645) (lf 7315693645))) (node (node (lf 83418980732527781374738436) (lf 1035940071326973957) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 8486529190285791756334) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151171) (lf 124809335406672) (lf 5839151171) (lf 5839151171)) (node (lf 1693419988130136120) (lf 6789149499130388987926) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 33537319477275) (lf 95665028186140) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 981896874993238092) (lf 12416622761) (lf 12416622761)) (node (lf 12691760790363645214744) (lf 6936723446222775697420) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3457325) (lf 1044942876024799258) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3424633) (lf 127558114115620) (lf 1630343)) (node (lf 99517413531813) (lf 837756397344473118) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 846754801915494414) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288199) (lf 7305703364793423233038) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 96217938927759) (lf 94566926106668) (lf 7969885260326791331908) (lf 96217938927759)) (node (lf 90673421238059478307651620) (lf 8412670155297269645356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 1022413883442593828) (lf 1679437) (lf 1679437)) (node (lf 909391) (lf 6936768486617095995412) (lf 909391) (lf 909391))) (node (node (lf 118208171532435) (lf 1035944469373550597) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 1035926877187457076) (lf 12550824099) (lf 12550824099)) (node (lf 64327403610133) (lf 1044913188270882828) (lf 64327403610133) (lf 64327403610133)) (node (lf 3514795) (lf 7674692293861860409366) (lf 3514795) (lf 3514795))) (node (node (lf 18144022421519) (lf 981886979388424220) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 981901273039798350) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 7674692288364302270476) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 6789149504627947126816) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 126452897726469) (lf 990896382766727206) (lf 1384581)) (node (lf 783718705347707014) (lf 963857187447881758) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8412670172895966150788) (lf 1022431474555158548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108407095464) (lf 990906276760911886) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5436088337) (lf 1026916381478387758) (lf 5436088337) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 837765193437495342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 138003474677808) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 7231979442191768993812) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 125353252028516) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995733) (lf 8412634134196832010298) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330671253) (lf 5903633720499123699724) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293455) (lf 7674566195271317061658) (lf 3293455) (lf 3293455))) (node (node (lf 88521357615255) (lf 8053702684) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107373) (lf 8053981262) (lf 12685107373) (lf 12685107373)) (node (lf 712783) (lf 127558113918988) (lf 712783) (lf 712783)) (node (lf 3457359) (lf 990888685782564896) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1044939577892519968) (lf 1335429)) (node (lf 1297054836638023696) (lf 6862963501421172195358) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819341473) (lf 1035947769116541018) (lf 12819341473) (lf 12819341473)) (node (lf 1892579) (lf 5903651735997144842254) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 8926461980) (lf 990900781484392496) (lf 13624270987)) (node (lf 15637815465) (lf 1035914783230836766) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 1130500273828397082) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 990876590349172756) (lf 1859787) (lf 1859787))) (node (node (lf 14161191059) (lf 963872583764852794) (lf 14161191059) (lf 14161191059)) (node (lf 131403384938639) (lf 8412670156396781273134) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434569) (lf 127555966099516) (lf 62127843434569) (lf 62127843434569)) (node (lf 958549) (lf 6493974572352735019030) (lf 958549) (lf 958549))) (node (node (lf 120407194820747) (lf 954857684640038940) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228276263) (lf 963872582892437562) (lf 4228276263) (lf 4228276263)) (node (lf 135804250415255) (lf 6936696424625011425292) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326241) (lf 7010609509406131847194) (lf 3326241) (lf 3326241)))) (node (node (node (lf 565253) (lf 3375473) (lf 6936723459416915230756) (lf 565253)) (node (lf 55528894308389) (lf 8412499010814847860766) (lf 55528894308389) (lf 55528894308389)) (node (lf 855787295642878112) (lf 124809334849548) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9003074085041039229124) (lf 6125057700878335901710) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 918813498284261508) (lf 963857190602063902) (lf 127558114279480) (lf 918813498284261508)) (node (lf 12550791339) (lf 837764096207568940) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1130506871300915232) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 6936714443421567451156) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136316053) (lf 117653516173317) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702697) (lf 95665565597742) (lf 11879702697) (lf 11879702697)) (node (lf 14698586323) (lf 15571116252) (lf 14698586323) (lf 14698586323)) (node (lf 208914994790460) (lf 7674593214670058078230) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 18143888187405) (lf 98961281417244) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064487963) (lf 8412670172889455689804) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384981) (lf 6789194529629104635916) (lf 14564384981) (lf 14564384981)) (node (lf 3244337) (lf 1044953871141240858) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335889) (lf 3375485) (lf 990888686185218086) (lf 335889)) (node (lf 6641602578041397330052) (lf 8486340030305348829214) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 1022435872199081998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 7010609502809062080526) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 783705509597364358) (lf 1026915282100977708) (lf 1044953873959813188) (lf 783705509597364358)) (node (lf 97318390292645) (lf 981879284283686956) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 1022431475628900388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040902830) (lf 990888684977258516) (lf 16040902830) (lf 16040902830))) (node (node (lf 963857191877664902) (lf 981902375437156438) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 29140480991253) (lf 954862084565925940) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486509076) (lf 6051198665889813790732) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 7674701301061115166742) (lf 3227913) (lf 3227913))) (node (node (lf 2214846479) (lf 112155421147164) (lf 2214846479) (lf 2214846479)) (node (lf 1548349) (lf 981902372551442510) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 7231979437793722482700) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195205) (lf 7305658338692754096160) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646737) (lf 94566925828124) (lf 6936804530807277813808) (lf 1646737)) (node (lf 1035923583015338118) (lf 86868935426078) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151028807) (lf 127558583746580) (lf 56630151028807) (lf 56630151028807)) (node (lf 892971) (lf 6493929535256949604372) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 95666438078510) (lf 11879456911) (lf 11879456911)) (node (lf 8707709974640019669132) (lf 8412553062806469427246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 882806688678707256) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023651) (lf 7305793440084505690132) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 9060679792) (lf 14563877015) (lf 14563877015)) (node (lf 101716973625493) (lf 954865381221711930) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 7010438364923710062604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3227925) (lf 990882088310046746) (lf 3227925) (lf 3227925))) (node (node (lf 105014166282391) (lf 981902372551442460) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564735) (lf 981901274516242516) (lf 1564735) (lf 1564735)) (node (lf 14832836817) (lf 6493920524759159963662) (lf 14832836817) (lf 14832836817)) (node (lf 3342673) (lf 7674674284960909033504) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p35876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11da23ac04708e911e6023847887ab1cec1ea43d78e760f5a1ecc73b07b10f6e39d83da8c87187432146478c3a191a913c051244d43c639c90f0906b015441a474d8e9a0062919c4970c42113c38852319aee39f40dc8f0ea45f1a8416282c30e22151e2a38549006948b6350869f014a4632915d05920fe0e747a252298da61932913c101244548962268494a447027c06e522180ae169a90fc53d0b0548766f18efb037e407290dc1b3037e3652758ceb31bf6143c7585219a02e38cc2879018a42f008c01281a88dab185c36a9216a42b102490a521784d6193290ac6d91ded484e38e86b50e7d1ede42387b6a2db06e464d50fd9eda3a9c0dc8d9a9ed70abc87e4d999ed636640dc8ea49f073e0c76581b31fad3bde39f886da2da21b23fbc8470fed379677e8de5037e407a6efc0430082011c77b9015037e377a6c6c7cd1b3e06e47b847cd836606fc6c647458e8a1f32908c35b0e21483e1578401078148361418ce8a3fb47f4034520b80d247f405a482d908e20b2904c6d30c951d7e428875f00d11e7e3ff821b0fae1e7a8efd1df00d1479603491e50485481e415885910c948160be8086a4071674109480990121e1e42d87869097218c42586f0a403086c8f8d1f10f1547fe405877d90ba1df28fed1ed0eb947ee3cd8220a3f31f0c4128776a3ef044c0a7516182fe05623b3d1610ecd1f2642c87c8909b216442686f0901b214440651f58f2e1dbe42d876ea3e720348f8c8510f3547be41987d0a3db21743b351eb8312042404351e987d20f9446951e78216021a8f2c7a30eb9478e2de876180d21d8440751dfa3be1d7a8f0c80d23bf21443fd51dd809200e404580e70196091c8edc7730f4b21443d251d98202021a0d6c18b010d06ae0d680290355161e2a2844f092515fe2bf86f90b0d475e22784470af947561ac83572325474e0868086a237065488d47d58fb21f52419c847106545ce2029172a3a30d3c20183c090db21b43a551cfa226217a8e6c32f0649472e8c686a8875303fc06e414d829a0ea28e4c6fb06ae15f42328034a38f02b41f98ddaa38b3bec0e0901ca38705347b051c1896a021a878c4cd0a7e179c2ef50ef8e7643bc1ed90f106ae0d648cc479390b61e4a8dfc79d237b1d8403450ef8e761a9c16182c521dd46ee14d8674a35f16fc8d751b98cb619ca41cc8390d15465639d870f06ae0d648ca85e0a36f152c01a4b618e76176c38783dc90c31c7c5b047538ea621828dac51b0dc946ce39d82bf082a0f628d8c46f0a0146be29e85a8a35b1bec3878580a35716c42c0481590de2052886c73b034a134c88691a98e760b140d283daa34f04840d451a5824205828d1c3ab065e10fa8c5c5410a8600d28bcc73b23152d6e5ad8a528b5b1cec8bc45a78b5a1c042d351a18db2103c3a5519f84d641da8bbc73d22ee4676369874a8c9f185c3274b5b8bf62d6a3a3c71f0e8d466e14a828f0c8120d630f862304f11d663ac88350d152076345885f10de20d23abc7571039205e4318816a333134c8ca51978146068c8cac4d10069464e26784cb0069464601881a8a31f20c4439518d8c42188c01a518b882e0f728c4c8670feb211c3fa51878d66146c26080ad09c14616371918390c2218c4205181a1e620fa89dc6c5227545fe366874aa2fb0afc194517b8c3a1b0c89d5179834243da8bbd16d10d920c642c883086230a9c1988310a2eb1a2c40d8847107145ce1a783c0a2e31abc39e516f902a45b6437885e8f77211c3dd516b81c60384014807b02b545a613b86dd04f5459e02a82770dba447a3b0c83d0ec10e4e223849487130114147822f04c50c561c486fb07250bb602a8291062a09da05ec04105da02f28b2c16d022a04d410e91638efa458642e8798a2bf15142ed515d81de08628adc11f023a1c428acc35107a9455e255852ca2ab1c0c38785a4a29f453c816849f2065454e7fc828d2009454681d84a7206d453e25084a7205545360218183010d44c632d84af2261452e30f865d0d514526394838ca28f08bc1305145871a0e24394829b0ce5450e1c6872b0c6611d28a0c291051e0be2810d021093e12748115021a056128c810513f998e127c6645029a0621274814513d895212ac280513b8e760ae43545139831612ec89b513180aa44c289bc0550526021a89ac11b028144ce08d8183028144c613d8033092d44be02b84af010d44b60948041028644ae29f81a8a2530bbc891512782360dfc0a05125a24602fc36282f8a247010405e47a390ba1e8a88fc28f223d44862128437085a421a88fc055045e09ea3f4c85b0fd1447629480868e8b1d6442f8744a2370f1c37785d28d1309041f68688a23312e404347b583421d5620b910a8d13116c39180ad0c2a18ac41587550f6a1fcc16d868909c5445e0cd819f006944562a287390bc2134424a511390de1f32888c34f0792443e87f874aa21b1c3c2f046718ce21782885c73b05720fdc1ec42db8d7e0b6a884c351072118fe30e863ea20f119c01a510584ba440e30e846f0c8d440639086bd07de1cfa87fc8710f9f218c3e742db815a0b6a87ec34d078143ee25a8674a1f30be4211838a8ff31dbc42d87f8a1ef15142f048378d1621c44318836a1eb1c5435d873ea1e721bc43650f18bbe1c3c1ed50ef8bbe19c62a5854d006919be33780850ce1) (ReplayFast.packedGroup 6 0x4ba635b92e8a61f1dac3c0530d857e0f72985c4c509c54c2635d8742a60f04840ad43a586960e92982c23d08a6191a981c72b0e214c0603d8142a5ff04b41d5838ca5fb12ec33b52fb84821c943144f6b87ca3daa97cc3f725294bde38f8740a5eb0fac1f289caa5e70ad417e52f1856a0ca2977c2b50d514bb62338504a5a31aec96852eb8d6a1af457152e988b618aa973c25d072148be1a8922f22b14b961e68710a4831ca49204801900221c2971c72f0e214b86394863ea5bf024c01a52dd8d7a1cf25afc7210e3e2d7a59ec6d916794b2620a92c8a5b71c5439e52658e42499296cc7410e7a4b1c1ef83f30d561ad45b48adf18320d4415c872921f3097487c83d4a56f0d3c95b45598b66156296bc69d25014b560bc8158a5a7097432052d18d7a2b2236ad18f0da94b3e30b884ca59b0d441eb52cb858a0f62882c72722094b2615f9280a58f0fc43908740a58b05848d2812307ad4b0e38a871f18094b063b1885ea57f1bb441251bfa37e086295ec75f0ee54aee2238582a5731c548fb52b786962d2295ac6a705f94ace1a783c2a56305fc0af52af87e20fac5a452ad852609f2559c3f107e62aca8e5c1a503460f4c8e552ab80fe11ca954c5810afe1c9c23952a78a7a1602952c72b07194a8e232857ca54306441e1529f86a20e3294ec2f10d514a6e0bd8158a533097436186468cfb19f439e52978b020e342d883ab0e6d4a5615c83d4a5270d4438852918d6a4a3e38e873ca51b0274071528b85724a02944c2c523154a1e04b9122a50b094417c5143899a450a941c8690f2a0722940c3f522b149fe20a9248a4fb1f643fd527b80560d6a93cc87124ef1d4c39e52758a7e15f2939c6dd0cc149c6119825e900b2014434526f8d8e1aa2936c447092549ae29e857c81ab0b0406a8328a4d30a5413b5267a24e169a932c3f10e7d498e38f91f6a4c311743eb806888db1b04236863ea4bf0eac1c5525d8136036a92dc75310a94966090925782fa056292ac0310929494e38b8734a4a30a8433a524f86520cac15e827aa49b1f0c3ae524b83060502924c2bf07a9491e04d80e2a48b456c0a052438eba1f0c19c511b8d6e446a920c25d071548fe8b7873ea47b1af439f523b8e9e1dc291cc7870ea148de2f4846f0a7a16fc393857ca3631b048d8523581360ea2914c09b01b9482e09081a6a4130d0419f80868bcf179c29f85d8a3ef1aec39e51c98d821c9c237863ea2d7473c1e25165820203828a1c5e50bb144b61a28343010d449e0908158a24b15142ec511b88b6189a88ac61d0c7e190c37a8729052e1aa416f825ea2230a7c33a486f888e125a431c5690b9521762d9873290b70d648e448598072482a42bc04722852146262911a909f06cc8b246718e7219c2424c0412249211e02b9114908b1014888483d8c2e48a23e6c1c10f9920ee02591f69073185c90443118da20c42417c05322d520ae0c191269053025489646278c2a189a09ac03b0269192e30b864a849300f41244245807a0912123c03d048d090e01e824288bf00fc22f445d807e1172230c03f08c102ce01c80b2815f00e405740b1807202c205ac0390169053e025814e827300ec09c40cb8092032a067c049019d033602480cc81a30124068426d809a09b209dc03b0275118e01f8462826f00ec09b4483809e120a242c04f0909120602784808913013c2444487809e121a400c8631001209e43188288ec721bc3b1480790de20ba3fec86f100d006641e80188fc720f43f147a7907a1e9a3b5c83d0ed51f0641e87c08eeb20f43ba47ef907a1ff23f6c83d0fdd1f8642887e08f5f21443d7478b90a21e2a3bfc8510efd1f6642887ec8f8f1f643e347b98fb21ee2402c82710091e564138794904b211c41c481f908e2112222c8590889204e42c88568f8b21643e2480390b2200a3f3c85910551f5e3eb87e68fff1f5c40947f18fae1ffa3efc7d70fe11f0e41287c28f6320943d847a9904a1ea23a7c85d0e9d1f6e42e87de8e9b216c3a647ad90b6207a3b2c85b0f591bc642786f08ec72124378468b90761a2a222c7db088901a63b280688ebb1d8c034475b8eba01a23a8c75b00d100663a880188e9f1d3c00c464d8c2e1932314c6150c5118ae30a862a8d131afc344522580ae4892911c051244545860299160875301441d4458780ae161a8b3c28f22cd45a602a9168817b041405e519b8c3a466a1c9c0570725469602991a4a1ef1ce487b515f8e72457a8acc73b22b1451e1479146a267010c8995131852a44c289ac043226909de02a827684f3015413c427b80aa09ea13fc05504fd125e02b84968933015c24c449580ae1252249c057092509f602a827c84c3011413045dd8e7217722edc7390bb50f7639d83dc8bc31ce42f045d98e7217622efc7390bbd030e02080c2817f010405f423b8c4608ea228c62108a1051e02181468287010c0a141418086050206fc05101bd038e02880e28cd3187c334415b80a6056a0aec05302b90586029816082bf014c0af40e180a2038206dc05101b5037602880dc8183010406040c5808203120a2c0430289056602981588293010c0a446418c3a1902322c61d0c89199e30f86668ccb187c33246638c3e198a330c61f0cc1097e022825e84cf01141334263808a098a132c04504c911ce023847288e3011c2384477808e)) (q (ReplayFast.packedGroup 6 0x21a2b1c63708e915860938710889f00c424941b18362407a1bac113026d06c69b8901b036215ac80e41b1a6e2406c0d89017093a4daa0d8c1b126e2406c1ba87010cae166c43786010b090dd60078fcb0536159c022912f0a9e4dc480d849b1982330c2b19375202a128c80c81011c661584227871106ea0c0c18582771fb5113e227859709250dd61ae81b11d5a003c7e5806506ea401c0e2935f02761dfc3df4563801e3f2c14d9371203633046619389202a158c31b87110f0708cc1314561801e3f2c9b8901b1982330c11987110ac240720d8d37120364e1c0078fcb26e2406c2b3849b1982330c0d89015093a407c80b878302860e1e14d802f22b60e1c3d2c63504c51e0e2cd85ca8363003c0d88fca8edb0a3c13b41b18936407c14d80218c6e19da007d38b203e0b3c9ae800f1d5a008414a8fdb045a4dc480d85710ace0184033849b02860524018811b06ba11c47b9824309ae02343d287828043010c9b8901b0ace126c8978087202e009424e90150ae2050a007d01f26ba0b3c9b8901b0ace126c3b6901d038a06e48038f7300423f6c1169389202a377c2b4800f1c66022c18581b1225e021c80b8027093e11c4277901883634dc480d806100ce0a842ff8ffd20320d943c7824323b6033a007d371203615a42b3806100ce126c028809b23820a847fe836504861e843d287870ed217fc80c849f202e111c2b7847109ae06c400780b28f071da405940218ace126c02a8295010e00846ef849d202e196c24a476da03e4d742b3876d045a3f6c02a829523824e2a3b6d30f203e4d7416785670eda0d947fe82a1271240549be91c08edb0194030806704861ea43c1876d270704d400780aea6fb0184033849b00a2009c7198475011618949be530f859e153c9879383202e12749ba9014a61f01940308011002a4c3a9c1d35d203e159c02b82cf271e470480a806527221e049c1539180c2019c3b587a7016a1164122538f80ca019c14a82a11fb63ff4116836502764dbc121538d8b3a05729aed01f26ba4e2e80a938989464de480c53878ada40729bdc6570ce54d76167856700c2019c24d935d0112003c008808b011a38cc7b981012032127c80b844726ea11d4238862509ae09143d087a50f0e1da405a937b270b046c0a1537b89364dc480d84470ade3ab480e81c5200e06c624d844708e24dc480d856700ca330466188630b1216742cb859b0bca3c94388814f079a049c0e681b0a6bb4dc480d935d26f54e0e09d835d06ca0eec7fe537ba6f6126c23a8479088e4e0680b849f0a5640629bdc07d059e0184033849b0c4a4dec26b80b30ed21e94122822d1fb614ac80c849f202e4dfe32d8674a6f74dd424d8471088e405c9bd849f1c66040480c537d815e09143d4876ca6f70cbc05380c7021e4de69b8901b0bfe40729bad37126ba406a987c0af261e04da9b8c4a5202a129c80c849b203a13bc9b88e33020214b29b8c4a5202a129c80c901d09de407c25290150942405c223849b08e618dc7e58625094e406403384950a5a192432d8107021a3f6c6d08fed045a0c2c167826d26e209129b4c15700694d8e04a80be8acf4da480d84a5202a4d8c9ba856720394dd69b4901b0936407c252901526c64dd404093770b024da480d84a70c0a40629bbc6330ced4dd69b193692036129480a857720394dce05081a8a6c74da480d84a5202a128480b8447093611c49b4901b094a40542539362a6e31d943d0536f8f521e0a9b6d1ed0ee14dae9ae9014a6d317149b293678c1640629b2c49b093e128c80b926d20294d8e80c84ef20394d8604580cea6bf018403382d1066d1e2e045806500c216242ce8f2503e203343b9878b029e20ec0888ead0f6315b40a1478f89363304661849f0a32129c80b901b203e015c1c984470926195c32985890b2e167479285111c6615bc388878f0f62083c071809f013a1aa4317847526bb15a480e47b1808e019403092470136049c0e680df006a01ec07f80fb06a608cc7f68da11f960b3c05987690f1620ec756857102891e3e6618cc1093e405c253901b0936111c2498597203e0e4c32b856f0e22167479285890ca6196c02b804700ca019c181935f1ee6026c093803504560af49ae83250f6203fc1d4829f0f1e0734043883b030a3ab22b7c6330ade11d29afc49f202e129c80d849b088e124c2ce8f25203e0e4c32d8fdb0b1201940308067031e045c0f3820f029e4d6c3c787891b421ec48f6935d016208b41ce81b9037a3f2c7fe901d1d5a401c1bd818b0ad205229aec49b093e405c80f83930c92196c1368fdaa6b7024c07d80dca6b31d2c9abd0ff07814d5604b9353820e02fa9a8c29704c546168c2873ca69f0a6413051c1808e47029a6c63708f14d2e2a285a8a693204c39a53478e56462c2c153458cf21d2a9a1d2070c4d4d0607580e91fe54cfe04880cca67b03dc0768e2ca137129c251909aa67700ec01f803d1d81381e01d803f1c0d4ce62538d38a66f151c2d45335a33a463c41c53338e061c3c2d4486f895221ba998c2b70d514cbe4098872a65b08b4121532b85d20982994c3f3264f1af43a15325830a0522991c2b907b14c861ac83daa63f05ec0af531d81fa038298dc09503514c660f18e32a62f1f141b5531582660daa989c3dd06b20582988c7150e8148f61f9871f2479) (ReplayFast.packedGroup 6 0x356c0db8d66a8fb51f40e181b71851525e350861d0c4651d405f807d020a098c17c54958b223262a49c41b0351524604d918ca8eb1a84a3a4c6998d2336467e836718d9523e0748c5ca8eb0bfca3a82fca91b319c0b88ccaa9170c2419b54899a56128c69c520da41a3382a43c367265931e60ba816d18f152168de94838f0204daa40c0fb0126036aa3fc61f073a447c674547d994606d4619547b8386310a617ccfd038630baa3cc04500820bfaa3bc0ef011a02baa3ac61d0c464d42a39c0f901d63172638c1790232050a634d47318e20d84634547386c60d9466e54718102095c0a4546f888649f2a36c4f5017d479611691e4a8d751ac0e081b718c951ae63881b3194551a607780f718754e0e3be9382a8cf15dc27d8476a8b7516c61981bf18e1516e0e0945aa8cb008c03580bea8ab1bfc38585a518ce33246638ccb11125152a31c37f285d5186a268142a8bf01340248c50a8bb024c06f5141a28209eaa2dc1c3184d516667c828519d1515e66481b319515156286858d17a9514e0c08148a8a305ac2c78809829e20242db527d8b1a49f2a27c11b028d50660bc9418a85f1874311942ea89b00a405f544b82ce053aa24c04f00963232a23c6ff0e16187c31084950b55331630f862304f5222666285551995221630e86210ad211d2441c8851112021a440c8811106021aa22c4ef288712c42395429808650a2a20cce118fe0d94682543f83060522a1ed42d138150ee43887cf078550e613d8324a86f1d7ca065435a49a0cdaa19c389064950c60cf819b231950be14c8262a85b32e4659836518cd50ae1348326a853046c04a918ca84f15b499252d38e524b4a8dcc4af23711d863b085b6a4fb129c286848124fa1492a12c68d0d2a0ca2a11c4a10886155424285b928431fb4407541f846e0d6aa0ec389280e506e361863ea71b05fc9c6541982320502a0bc17f0b3a12b42e551b9852a46e2a0ac44708e9504e2db846128231f8c407465f8cbe09eaa07c5a10b461c42a06c79b043d502e149827aa81304640bc815ca80f08bc12f5405820a448aa01c26307120a6c331540186ae0b0c1ea53ff8cd249a433053fd8c8e0a6c31f53fb8d82119c32353f98d8a0bfa9fbc1a525954fd60c29134a7e71c5c31353f181fa497210ac05300a208529f7c41727d306848ca93e8a36f1a9c16191b70bb14fb69f383daa7d713342f285dca7d306849f383dca32b1c3c8ca53e78d4e0b0c1628670935b26b44db53e58e5e48ba9f1c6b524bd4f8630f872f26054f7e2c184fb0b014c0e29e9302a7bb45bc2e953db8e7a4f6692d8732a7af05f40af4807900e217a9eac867103e1b829e9c07b02b146562f084d323294ece2a285a4a75709449da51fb8e5e16924dac75f23f526be36182fc935b1abc9d589ad27662204441873b0bee17c42fd89af1362260c2a285ad03421a9c34f84d3232a0f7438883ff0e5e45dc4da53aba75626c42f889aca7571b349d986af0e7a217c879874b07fe1bec9e989af27a24eaa9e9c5f713594f462d681a10d4e0f729e7c09507b14f360d083d6a79721cc4098732a793133487b51038e4e440a3dec0f1066e02bc8f687bca78f1d2c34283c0a78b1f14409884d06d6154c39b53c38e5e19823d9c7590f651bc641286f0a7830a6c13353058fea1edc26e930505ad4efe15583c0a77b0cbc371528f85f20bfc1a280bea5131c3c9c0928907b544163629104a1f31abc94790f8a4bf21d4439882d102618a439a823d24bd43e687c86af27620fac39e871516094eee381838aa7631abc3a150f98d5e4ec487c53b586a244241c58183028543e635787430e7a0fcc389871521f24ed29dcc6370b054ede12e86c305f143e61a88aa916760ae436190f8904f209c42053b58e2a1c8457953b38e2a26e29d8c3df0e854ebe18082fd04a20aec01a53ad8e420f9439f53ab8822260a9d4c6af0e421cf29d3c46f0b094b4e36192d2a45f1cec91753a58e3e1cf29d1c02f0052054c99b53a186ca090a9cfc15d273b04940918710a73712049ccc7df0ef11f6607680b10ed21f642878480a72f0af49cac27527271b741925391834e4b2406d538f8ada4df29c5c5552713044c09c450b8d1a1a6c28245038a161a4c281538789fe13b4354479f81ee1e7c292538186ae0b0c1ed5015893a110c09b901508b94df60c08142a6f312941b288ed04861ea43f25375863e405a9b8c6c30c8104ee077803902da04ec3c0876b237a001c058536b807203cc3a853678c5e13c423953658ca612522cdc6570b36125a9afc0ef0072012c089875b0efa4d760df8136a61f04540d98136a5df1ca432351db8fbe1e42476c555088611723d0c40511d9009e01387a08bcf13342f351858de61c042c050178d8a4bba80ac7d70f09377e09091608f1f1abc8c2478b876e10fa27bc4e709ee1aa22cbc4f70a59159e15092fc801f003c7f68597021a40642519015020a368407f8e3301161e3c24f901726e2406c2b393650f1640722cbd38b001e3fb42b3804726f2406424f9017203e0a7c897400fa6e2406c0079017093e4d9a007c49b001e36842cb93792032128c80a844708e213ec80e486f824e02541e681ae8b2f4dc480d93792032128c9b541b186aa0eea013c76504d9003e80f81b1001e3f2c022856709360a6c9c49015269a158c01384472702))) (q (q (ReplayFast.packedGroup 6 0x9400e802f0052462c227907f21260a2c821828104c61e9431b856d0b05159e01782b504ed113e8498025003a00bc014844f23160a040188cef19e247cc76b8567211612bc8ad90590506410ca6f872b0702195c2cd93b90ce5537ea8582630f4a4ee28f9c13d2a51159e3bf8f450502159c1ae950b211e1644140844f0a9e1dfc7a2806700c6017ca85908f0776061c8f98fea8acf04b4227854f0efe3d1403380630502044409c87850ffe159c84481b1211e16442db41b1896a00c4678818b2a2a15bca8581b107224f8431b86728acf0444031844f0a9e04e43c087e30efe3d14033828119e2110ca988461211e18940c595150976542c33981b127c1113e3bf8f4500c6017c14081110062113c845951f06ba0d5484994df1dae159c1c88563211254c4847818b2a2a12ec2c494d904523faca6291f1a3e254822b3d4df1dae424ca8f835d089e422c3bf8f4500621ca4a8b90892a62159c84754dfa126547c1aa8281005e33bc678811f0706537c3889535a0b254ce32c827aaa6316440338063271615548ff552f83f24d6a9c1c22127061e62a96c603212154ae27d9090aa3f113ca8f552983060eeaa08d4110b6d547e3bf8f4521160a04a85908f00c6017c0888029077601ec0c181871dae3faca9087970f0e52a4a8ec1cd29fe543aa85c18b07751ff624287fd08c1456e32d827a8cbf1624249444faa3e197c76b844f2a15197e140802f19de33c40c1915b0776537c32f9058889f0a04017844f20b209ec32d9092889f5474847844f0b121dfc7a2806700c6017c01882832126410c2b190890aaa47ce8f99520aa4f12bc849444f8efe3d14031805f050254843cc877d089e020c25483bb21120d749c555238956124aa8fd51d0502547c1dd80832a46113aa92c27720b1548e37c86f30efe16a2a90c221043e06fc9838dc0aa3f1be43798cef19e20e043949043050641648dc9092aa3b1dfc7a2806300be0a040888025003a062c25680870b9608a42c48feb03b65314a8dd1f1043d54660dc94f6aa2f12d423a55158ada4bf2a89c25f2836098aa84c1b91b82040ca83c4fb017d4bf60c584bb0b951dfe14092fd20fe05f43bf5505820602fa97ed093050200bc143905904f6196c84580310516410c6778cf10cb24e74a52872b0ac64224221835d0c92046476b806700c6044497e908f0aaa04e43bd87e90b1a121297ec28b2086424c6778cf1050200bc143905904f619649ce863525f9538e0d98fea8eff0eec0be90932a0a0d7408c8ed702423e3409282810222009400e8cef19e21dfc82c828320860e04397815f2a0e542404382251fd51dfe1ae81191dae04847c6806300be0a04088802f04ee1dfc7f581b3026a1df43cc821929fe074c890d4e31ca51dfe140802f22d209dc1ae8029224210943bf81fd2a2303f406e477f8606046476b81211f1a018c02f81110052394c97881e91ab61dcc3bf813503723704a86c10322455416849835d02323b5c0338063050204440148cef19e254349ce87292a0a19caa87c0dd1ca554361ae81191dae04847c6812302221bcc1c695092a1710ec7f5550980c6017c0d981350efa1e640ea8218aa0f019c03181110052541603f84af097212ec25a908b211a423c844855502721e043f188ed09ae136ca81c0bf1b815406092802f273a0e043d254ff83ae07447a281211f1953f62a7855508e24222a7dc447095211c2a7cc0f309b602c2a7bc08d016153d621d907ea9e7127c24054ef82ce073c900814ea9d70a8404354e3863a421a983c1cd03ae218e9ad8e528adb538c3078feb0b8e16fc2e4854f260e42442b685ff10c6178c2f48ed7211a422407b84a329d63704a778f4529e23e340d9811522c553c6090815ca9df3fac089916303663e349b194ed8226012c01d8feb00fa53b409c835d043e1e6c3af83ad077641faa76c77d0f32087aa74c09329d153ae25184db037e27943cf85ed13c553a607d80bea9cf164c24054e5853644ba983c1cd03aa076c98354e38c1e3fac2df85c902da059c76b8f4502320572983cf45260e3e32a70c53f0bb5537e143828320fe0dfc82154dd812a2122a6dc11b0f61536600e8025010d535e119835aa9ab006c0118086a9a7456c0a1438187020dc438854d1893e14342925383a3da4e0aa67c04b039e46faa66c44908e5532e27d856908e15326027844324c1531e1b88262828b05141b983830e2153160ed944aa61f05b498754c3812e02643544009807608843cc879b0efa1d7c0048136a98318dc23954bf8a22077c0664563896a158aa03c30f01950a3e1479406a97b143c06654bb83c64cfaa42c03b290952e601d8171094e5212a5bc1fd26b552d6103925ca967022c26d80b2a60f05fc98354b1931617c44c854af81f6448a429c0410206021a3fec7db0fd5165629887190e6e214c3fe8594a95b1c5439f444b889611daa55c49b00fe1f7447684d7017d52a62c8814ea94f04541b28134a6ff0b3c05942dd8102020c9bf42d585aa19fc16e4021896a00828f9d1f30b6d529631a8388a3ff47fc2db54a3805a037a3d8c1850f615286141822d048d527e15082990c8152763f691bd000a1202a1bc0f5286d0c4e04e831301bd458e10d9163026d49b6254926ca233043488c549b807e12948de5499896213bc2bb84709ab7024406547cd8f9a) (ReplayFast.packedGroup 6 0x12c821803b00b604440178189030e423c83f836502721e043d3830104864cb400b90590f22456c84547918942215a180c05b015246f4253860721190bde17b86950601159e0b2904300b604440148025005e214c0819123030e2124163907f056a0d9409c87810f4e4cb4a924457804a04847c681b303723fac6e0817b10a504ee03f849b095e12e425d84b521164234847908902e20e1c7a281210276538c7c643878976423c0b884b5211212bc84584430972423424d807f022200a42c883870fd21e1ca798151a952143c3c8413b8076016c01481211f1a06e46e094b7017e394c26b901481933b5c01d805b005200940648f4502423e3422b813b1fd605ec2b3886302a206e46e0909110a6040ca5b80bf09ea54242578e5309ae4234844908b202b03b4a6448638062153c2b190890aaa1e96a96908e82a33b5c0648f450ace06c409d8feb02f6115c02d81110052009400e8151290a42240728087225e12e4845908d202a03cc26b95028acf33bc678817102de423c83f9501090f167ca8a41b1805e1e920a8c0c91e8a04ec7f5817b08ae3b5c02d8111004a33bc67891f32382422c072804f290904ee22b80c91e8a04847c681251dae016c01780310366054484484b50ac618dca6081b10a9e098c26b835d0e5604ec9ef8dc082a33b5c0648f4502423e340d9816d08ae016c0888025003a00bc2b38487211a12e4043817f02a2423c2aa87a5290a03bc07488631b811e96027804d2116456c82c44878ace115c0648f4502423e3476b80f70f4a423c0bf84bb090d1e9607b81b302da016c08880290aaa52148b180490f21159e76b80c91e8a04847c681b302da115c088807f00f603942b3908d090e423c2aa81d522c5121e76b816d0ada03247a28cef19e2115c0918ed70076016c01794170b96422c2c4859f009e4e74a8087510f4a451428687e90c92121a2b3c0e502423e340d9816d00b604440808e53009252142a4c555211e17fc848445781923d140188cef19e2126c2b3908b23e64224252908f0703167424940c99dae33bc67880c9211647cc8448381094a423c08884a3211a12bc27b8feb0a92076c251908d00c2059408081071ca637040df808b08ae1e6410d4457837e01848f6877d0162115c9ae44f78312042ca6c438199e233bc064908b23e642242578ed702ca012c01d805b004a00bc01884f70b36152403d80e50ea21d7c3c38769070216e47f58853021603f46e0908d1ca652cc163825f04c20d548a443818052009400e802f19de33c4a8a854707020eea2a4c01d0062152489745bd83123fac0c585b98222052ca628589226248aa2a4c4af0b8a124a27bccf119de032484591f321123b5c84785550a924d1c27b907f0b7a18942aa84af02ca00c49bd84630fb61f5c40587852716124c2c483b10b714dee01484d7017e370426d90910c0a42322dec55502ca012c01d805b01ca01a48de87ff0f024e2c1d885bc89ef00bc12f862502ca012c01d805b09ee01a43eb846309ae4deca11c07b07754ee603d88530216370426d908ca6f7059402d8029003a44bc05f81871b824d7c7f544f7895e00740188cef19e2039489781871fd603bc07b8dc1211a0b8c9b284f70a594d1e2a486350c4a3b5c6788cef0192422c8f990890aaa0594025803b00b600a400e835d06aa09749c5838d0f021f8c8de846301ca135c89780c1030e37040778fea8a93032484584af029600bc13183550a92451432d922a8a9300bc13184af006233bc67886730cae0e042a48492a54b00a4012801d005e4d1a8f9c4af0052009400e802f0062158c31b918b04c60d54395937b0e21032676b8165009600ec02d81110052009400e802f0062159c952908f0192422425a85630c6e53042a7918b04c60d7439581390b024f7c3c084ef1b8246f4890c0f3211903262c88165009600ec02d8111005200bc221855510ae4e2c1ae82630c4a11843ee87db0fd21e1c064875a90af1644025805b022200a43bd87810fd21e1c8de80c9890252a407280c90f230734a87477f8296009400e802f01ca021c0c5818920fe48ac7f5839b04ee03a489045678942127484781b12111113e27a9090875b476c24241b1897600bc01885630c6e098c1aa81b110ad0e1e0b2804b00b600a425c84b5211a42249b594ab1b81016e3bf8f45089e41fc849805b095e12ec25a908b211e42241c38ed7075a54c21c3c44f20fe424c1459043050e4164140802f19de33c41c3405b889e41fc849828b20860a1c82c8281005e33bc678805b070f54cc1c3405b889e41fc1439059050200bc13d8031089e41fc1459043212647cc2b190891dae0a1c82c877f1e8a018c324865b2116016c84795310b220ecca11405b8062113c83f828b2086424c8f9856321120a1c82c865b2116110c01782812772196432487a51dae1dfc7a2805b19de33c42b385cb03123faca8f871102521e42a8fc44f20fe1dfc7a2805b024e1e467c681cf075a213a2b3c44f20fe424c1459043005e0a0413186310f4a097c14390590efe3d140338063022200a4012801d19de33c42c48547090a159c38887df05fa049c3c88f8d029e073c7f594df8312214a9dcc031089e41fc1459043212647cc2b190891dae0a1c82c877f1e8a0d741aa91450cb6422ca98908f254b180484851f3889e47cc1aa92a4a3e7)) (q (ReplayFast.packedGroup 6 0x12c02d8111006254b4847816b08ad05463d281512a4e422a0a8c08f02323d140b5807f0986423408d8f8d022200a40a88787295216f60e681e32a1d05460a8908902323d140b5849b00fe012c02d802926d611f20a8c1191e8a16440b5849b00fe044401484430b7a1fa43c38151090116f6221803f02323d142c8816b0096016c088875126d603b46e08e5326b6073428694a923b653ca047c08f212516e60f494bc8adb013c4da45578b1a422a121c54f0aaa422484884a929f6090c27791211b8114de27790908a4f20ec0e681f12a1d13de84684c38c0e4242243c4f3017d11f66e08459aa0e424222bc751088b1e1c165c65f029d054e0e68152836306fc6e090910317041ca364153805253fc729813182020372064c08d29f1023e76b8025011e03240b681711fd6115c84740c9811e06c409880c920863b5c01d805b004a00740a9908f0976115c7f5818b010e0e1c07280fb020e1624729908d29fe480441d8f45024216747c6908b0122127c95e94bc832f1e5c10d418b804a115c7f584bb036200ec02d8111005e05fc0c58f4520fe0d9409a877b0f021dbc3c385b90736422c843922b0efe09dc8de8303063a394ca7f80d108fa20ea0a9c08f036204c476b805b02220074018813b026e1dec3c087650fc6054c0cb84d72a564224252949b11da118c22e908b0c4a005c257912f237219cc82c864904da0c0c1658feb01d2517472942cb82f6061c91541979dae04c40d8808f006204eca26815380b6044407281072972423209dc54f0aaa422484884b509f611c2047ced7026206c46e0808f0276065c847817108b2044409b86f300b600c422281530596521425082d38926422a165d4d9211e05c407780e71fd6394c0bd82cb05a6422a22cc05b0222126c25c91212909054e2c48dc1011e04c40888ed70276065c8478171026e1dec3c386fb0df21bcc22294d902a63d14095814f0b560734017922922b6394c91594ff030e3faa222c11102e204dc3c081b100b60394a4d93772111065e0d8805b0222009400e8031097615bc84481971e8a059409b877b0f0e1114043838701ca1624a4284a3211a13dca628fea888b059402d81890b7a3fac845849d26bd0e1e2b685ca832f12ec0d8805b0222009400e817f010e03940cb9485093a422c180c56d282d065e0908f8d011a007425d802502fe021c032816d02de3fac83f84f7277203f4a8a908d1ca616242ce908b08861f6209dced719de33c409d816502e205bc7a2908f20fe121c9ce413b9b82023c0988ed70222009400e8031026e065c07280ef01e6039c7f5908d1ca612e427b8087211e05ec169908b02760b2a169cf450ef61e1c08880292952073406e42cb804a007401893a30925065e6e0808f0262044476b81370f021dac3bd87930f0e06c406490430076016c0148025003a00bc0188ced19de33c4a42849b0602135c1c394b9094a1284844908b08e211cc8c5862f02764e743888f45024e3e348ad808d20b202bc11682d30596006426184dd260a1fcc3e884450a6e14e40a791d1032d0e1e76b81311b82023c18084d70362044402d9485093604dc3bd87870062423c1c3908908e215a48484387893604440188cef19e21274251908b211a166c27b939d1fd63d142dc94c50b1254521afc4d70936189422c847321110c060d8811100b6521424d81370f021dac0148025003a00c46778cf10162004c046808b1f1a394c0908129024e3d143888301211e166c845849f211a0404043818b20fe0e6c843820701b90c06088805b290a126c09b803b00621e44845813b8cae1252047c1b1026203248218ed70076016c088803119da153c09d908f02e215542ab85532112424425a847109ae13bc84680f3094e46f43ad875f10b21e048f687fb05a60b2c09a80b106be023c37885270d9e149209dc54f026203248218ed7212212ec0188cef19e204ec7a2812102fe3e342e58603282e167c2ff8feb21164e74846816d0ade14340ea849f2112136c3cf413b82ca12ec01d81110c063fac0778301026a0d9483f818b23e204ea180c04b0976016c08880310ef61e043c391bd027616f4845849d093e422484684ef08e104ee3018feb0b961624a6241318192410c76b813b026204cc18088571b8206e47c69091024204a40938f450ace0e1c025854f0076016c017803119de33c42aa94fd211213bc23a908d0c4a18cc07984a70e221d6c3d194a12a69215e0148025020602fc22b908f0aaa54ac84444578976537a180c1310076016c01480311fd606cc0df8f8d1b82424409088571e8a012c1c38243211e532c8448301211a128c4314301820e13d49aa884884871554a7e84fb211104ee06490431dae00a409d84571e8a090c7f581b3037e3e346e090910602423c42b9015094e1294846908909de4d4a80ac165009600ec02d8863a37a1e74a90485781ca03dc9b184f521190c067f5930702ca00ec02d80290062532c84488572116218c05f807b0601218e24e84d709ea532407b908c90af059408883010b7a062c3c4907f0efa0d9409c43018062532c844816529b20394083908d094653b2121ced70276115c7a280c92086424412194d90602159e301908e8603042c84680e502ca012c01d805b0222129c8de878102720d94a7a42439dae032409d84571e8a159c6e0909102ca) (q (ReplayFast.packedGroup 6 0x163442b94210b6d215e2c6850d0901214e3978666901f097c9708260819f004c06747f38a2207c406847d9896a4d323e8c5110a491e960bb875e8b7716342dd479f807e1f843af800d08b91e4e082813a8f2303fc92e477f81ce022c28894bf0ef71fe4292476d8ece08823b5c10709ea4d8a3aec68d0d3a0be2378c7c10f3919b608080de8cbf0a7c88c463b8146028435444ef89de15a4a7d4487820e121a317d19b04f518ae0c294d28b7b0d4c01a456189e218ec2394557845e1db22a4c671034600d2293c17b23cd13dea08845c89bb1cec949447d8982137222bc6210c3e1c2c37f85a5070f12ac24a432b8afe15f4395913486470cac34e832286eb0ad419e942505f90d7e43887cf25650c06433882d0c550b4e310861d08e9090e07e9228843b1bcc381838c82a3040c09dc095224504961578844823b128c221850d29cd023e0b2837480b746f440785ba802f023c0428081002e16242b080170aae005c2c48548802f087408e8f4502323b5c0478111002e422c092909305360a840a8904320fe423c1b2805b23fe04e202dc08f21260a5482c804d002e422c0a8908f024a087408e8f4502323b5c01d81211f1a021402d8031048604eca7e875b1b82135c8f69518836300c41c04125a12600c408e8f45024a048c22b908d00c2087408c8ed702423e34047807d00b60444014829505360a8482c904320fe0d940a8908f0a4e04e43c0876b0f4e4cb4a5082c706be54642528dc1211213cc0604151823a0c047a24017823a3d140478081010a00c46778cf1002e128424e908f2112424c2b783870b3e4e7200bc08f02a2013c047807d0052005c72980dd043a04747a281191dae00ec0908f8d00b607340fe8feb036642448df8feb011e01f401480f701de11f484640178a2604747a2804f043a046476b803b00b606c400b84810fd21d4407480ed09ee3faa0d8c04f043a04747a281191dae00ec0908f8d011e01f402d80290b7a1204221909321120a6c150904320fe0b4c8de875d0f021ea4a5381b103723702169c08f00fa00a407680e705a516f608e8f4502423e34048804f043a046476b803b011e01f402d811100521fac3f4874f0ea2110c07680e721120b4e84684871b81087608e8f4502323b5c047816f043a41fa08ec11d011e02142c4808105a615861c3908e8a93023c018808509251166094856085a704742c4808f010a00c42c882d2826f022c22c411d823a04dc3088fea8a6f1b048814527811e0214018855529fa14dc844447da8da370222cc0e701610476846811d02d241fc047821d8542424a0a9c6c10c810476025808f00fa016c08880290062054c76b811b023a047c7c68457043a11640a7878d0f0e0b2c9b5847d21111166047807d005216f2227c2e30d5105460a89058843b03b472980f31b82023c03e80292246517415a88490536424a0a9c1371fd6087407980ed1b82394c9ad8201210e054c1d09058888b1434a79421d8096023c03e80290a4e1e243c6877d0076016c16591bd2112023c04281110062127c849908b05360a8424a904320fe19b41b295170a9e04e20d8c365265a0b1c8914153811e054614a9092826f012c047807d00b600a4018816702a23e34094812702363b5c01d8137211a03dc22b91bd0f1a547441d413782a23e3408d8ed702ce044401481530362512c3c4877d026e153c2a49089011e0214018853708e105460b3804b0222073ca25878d0f0e1e5c0a8816704390b2e01f84a323790546047807d00b600a401881b3036a3b5c6e09091023a047c22c80bf211213d401f908d01ee115c8de408f80b60444018808f023604647c68f45009605447f581cf02ce1114846844f1ca603a4165908f0efe041c6e080390cbe422c2c9944b0f1a46f424e862f2111197e0a88feb011e046c7c68445211a0b2c847877f020e37040da877b089e394c08c8f45022200c432f80e929dd0b2e3bd81511fd6113c72980e9088a423404781191e8a059c08d8f8d039e012c02d811100621bc4845909129324224a4d878d05951bc60a88feb089e394c074808f02323d140b3811b1f1a073c025805b022252a43c6949b0de242223bdc1511fd6113c72980e9088a423404781191e8a059c08d8f8d039e012c02d8111095612dc258908b211e4224a54949b0f19113e222908d02021dec6e0844f29d11dee04781191e8a05447f5816702363e340e780ef036a1dec10d477f804a00740c284b7010d1dee3789089007e023c08c8f4502a23fac0b3804b00b61e6c3ce875f2936126c847818529b11bc6222908d011e00c4317d4992121111622290928b3712b40434567812252f2222c031011e047408f845702a23fac07b81191e8a059c08d8f8d039e012c02d81110ace1d443c38445029e422c2c494a9211e061425d83868acf023c0178031007e00f484490430ac618dc09e8262888b12bc088808f02363e3408c8f4502a23fac0188167039e111222bc49b093e424c22b908a898706d401c80f702ce533a22bccef19e2128c25390890ace423a0a8c08f023e0474012803119de33c40c084c3211a0544a6c88531b82115c25184a7093e424c844908f2116159e2b7859b0e21115e08d8f8d02323d1407e8e5303c6023401c80e50096016c22b908b297a1dcc848875f02d6159a22bc11b1f1a04647a281e30072) (ReplayFast.packedGroup 6 0x151439c85a9040a569487b55c383663bc2ae0c04500860e42a08c179282120de3698836aabb1b0caae55bf8342206aadec6d90e9556ee879917ea6bf1b349af55b98426083c04d80de8167022c07380b2aae718ecab955b7a78a2192adac3cf0d51556e31d955aab6707146c255b1a98e4ffaad7c4950b4d56b602380450c8d53bea779542aa9714c4aa555ab9b3e403426d9008ab5308bc17d555d84ba4bbcaae92e68f8f1f1c43555a780ae151ca07812aa987530c06144758a0e11d428455a5a332568e34f8710ab4306849f5559f8bca555a8ccc353233156762de8710ab37145c309559984ea4ef2acbc1b91b51565622d847cab2706841ec5591857e106c1ec558f89822092ac6c50d0c95562e39985512455562635382faab0f1b2c3714279810a09e2ac2c9e926fe280aac1c25d142156065708c1f062309ac188557f8d961932abec82d2ac11a0e29180ef0dca1a0c270455d807600fc2ae557b8ff61f8422f55798d82190aabbc07b289948460188033242155d628d847caae711640d355718aaa40e2ab7c0d7021d55b635c8626aad7151438855698b8a0632ab3c72f22055596019846728b9217638c885ca9971c64a6545598a621562ab1c6cf2aa9135604f84d4aac3116c9154017802e06cc0df8f8d1b82557e04a81ae9ddb40240df8eecaabb114c096855caab711640d755598106020433b5557a7d64ee488b55558a361b82413d22b104e1b82aa9d0af287e3bcaaa8c1b31f35553e7cd944f1dcd553612e953f005a4a3aa54c2b5295e52a484982f8a82f198ca0b8668a7470d4c9d1554b8b66156a9e2c719278955262598470a9fb38f40f88f30a7470adc9d15043856a53f436282b50c3a443c12e9042a9fb1874361910f29fa54faaa3c2bd04ea08eaaa2c04500820bdaaa1d2ef2a7a1902aa0c02d0062069a23ac52908e954fe88792d32a7b12d423852e78e524b9aa9dd14704210b6605686bf05b154e626084e28183041406055379de6376c0df9010aa6b094417f55319c6207c4791552d838a4042a95c44909a954a671d81f11e5d549e0ed81df1c2954960c19384aa4306ec7b7551f85720d441fc83daa36b1b3c8da551d857e0f629f3d3e7232a0f6a31fc1d51f1913f6394863e89d713ac27e86a8aa3314cc2e955159f36400c0da8dccaa1f07040e18d728ba713142e95509a98602faa81c1c103863592a80d37f035153fe947809505fd53f622486a8a9f3041406254f5889211daa79c4532455441e36886e28c7f1b0431f91070c8153be12a8034a9bf537c7f55191805a4642a76c44908e1505620d9414a9c73db40de8d9aa9bf37040da8f8ca99f01a43f88524a99716cc39b54c99fee3b7c0d98f92a98f015c2488034a2eb45d42e954c1820e04eaa5fd229064552f603f80dea97301fc24a54b38146025428354af85fa53a419154ab8a66174aa54c2fd29d24bc2a53d3ff0d361142a50c05300a2084aa4ed4fb0c7e5266257947696c32d8435385dca92f0c941d4832ca90f45548b085aea8ef4ff433a863ea8eb190487d8646a8db4f9c8ca83dca20f0954883545d8c8e4ff412f481b857e106c1ee468b898a1a2c41287d510362142a10c09501854d3e1a89421023644249a7838ca8430d449da826101020a640a1838ca82f12bc33b53bb8de64eea942c2b725094ef636e93bd0649505615f9158a7db06849f654118232056a9ebd3d702be05e41c653f38d0a1d2a9e7c6b50e3a18a28ccc70f06aa46642f0454d8bb617742a693bf89a600d29dcc54b09a217629d6c4cd22754e8e128823aa23b14ac88e537ba6f64e029c5c4af09251c963929366a6ff15148a153518d8a4fe49a882fca6f700ac01781a8a6f31adc3568bc08f670cc415387b305b14dde01582b7251d4dae05683ed1b5d025e0618097279d4cbe2079367265e45fa3dcc7b910d53dae9d691cf1ed50f861a683e1277d4d9e1d88734801305b4004536585164de28e5c73b2395216e387885aa6c31abc844535f8d5e3bda27bc4a509ed458e0b69162828b060c0a251b7858a46da9aec04f293948ce02b9232a0b31ca482c47d1894e1f422ddc4a10b7516e607685b88b2b16cc2ca53558d1e525a9a9c07527454b5608c92d4909f00ec427508b869e422a293c0530a4d4d360b794a68acf03b42b3534781e24dfa9a0c0ed29794cf607694bea65b05aca54532b81da52ca983c283290d4c160b6935ca5d705ac9c552e185164e822cbc1070b2d33c60bf8cf0a5a312e49b3456189621582952c13d25494af614c94c680430a6c01052998542542a8adc29522b54a4e141932ca4571ab49f952018d1e51d28ffc1b528ed47ce25793648adf12d42b751f181ce4d828f3c2972655476e0769340a3a303e499e51678d5e4b428a4c6af25d520ee0b2883a9057010c41549ab935a26aa8a3c093295d45160c09384862703fc18951218952505288cc0fb28b922162598884a21f1ca494c510389564892849c22f22cd0e4e2548392a11f01148a3508d880a443c8b9508b855610141e048378c2e20dc8ce5089a4f21d2a2dec3550b7941fe0df8ee0a0b3097494c84fb27f1410e80b84eb05f519fe33c867f26b106b614e81aca02b0a5c12f4e53853e19da678c59f02b90e0e0c181490706534a0a9c47102a611d2476c4a701f21d42431c10701892166393864490af))))) (q (q (q (ReplayFast.packedGroup 6 0x2296964928b146a28ec4d680c3143616cc1f995c490f71abc20883ff2c324fdca008719114a21ec39e88650f8a586c45888ad2c4121ee208887d10f65882452c40f08220ffcb0c92c922b222ac45391b685b34ed445986cd081e104497f937f07fe1c6435782d9114a1cf44338865103e1f14b0d8a492aaa292a452c40f08224dfc2a283ff2c324fdca008719131226b443e887b23ee492401a93bf10ca1c0c30096030b4a12444c942d9a5fe4dfcb0c93f70e324b249459159146a22ac4d688a9114e22940618a1b054a46dc8fb83f3015a1824300860510ce367c6eb8dd90f6e14842da82d9066650da9dacb5111654da637c9142935f0ae44d752ff882e2d926eac72f0b512d4638c95f8916722cc1ff854f0822103c6ea8abd132a290c5a892c90bca554c5284dd5a6fe2d445b2c1a10b5a1a9c1ec4b518e3226545388a4323ee4b244328a51148f1f14b0d48b39166291a55ec4170342089ca50961927d2083c03a815c948f2af444e889b27de291a55ec719157a2d1eb0d87c7258d2af655e91f710be43cc3a591a10dae2d64580d2c916312af62a78b5125922c3c8d088710ea648f439e929115921aac5e882b92a99291e4ca89678bf627d2459d37f2b4222cc38c95df09ae56844b3937f0bca133438c854f10061f14b0d910d27d6450c9dc81a30df21c3c93f8a47084e2af4595896516ca46842a493b510e20954128875322912af62fc954b14a204b494f4a47a7724434a0090c125f215241f988e292cf56142fc89949167232c2fc89668c5718ac6ea92ff0d9a103c1ff87190d5e22cc113873d10ce219440f88132c06291c55e956310ba2e0255ecb730bee2dba523c7190d5e1cf443287c510ce207c3fa882d0a9e291cb0d8abd15ea2c04575956114be2bfc57b953f230e2a8a55eca472942153c9b495612c1e2d1c5d495cb157a461c5c3560f8e72297cacc955512322d045c291170e524664b155369a942245c5bc959914be445c87b820f09a64da252fc72f0a8a4ee424886010b49291e4e7955513a122ce20887190a9e58dc4c38a5510ce219441687f50f8a204cb0195612c36297c52e8a471166217452c48b38e52295445988b5130e1ce4b158a572332461caa0953f143d4bfeb0785e527724dfc207841107fe1c64357873d10ce219440f88030f8a204cb01961b22861be43879633044e5284b1c8afb15d64bfcaa55639a2861c3c37c93eb26fe1b34b1c954b299617dc09683ab071a2d02b1cc91f1736566488b563394b217dc52b560fa6fe471e4ea85f713a13756207841107fe2984b0789db0e322c0c113963316f647dc43287c52c362d24434879510ce1fd441686bb125224ac39c854f238e18045c484c12be62eac30e87292c26572c55f83f3015a58e4270820f04224664286940f29d23752b1cc18f0d760b1c1f980ad2842072c27185551bb1584e2a287390e5e58acb0985a4a38f15145bd89db0bb2457c34994a9157e50848e35633a6fe583e5ce95d38bee2e2293bc6cb2ba518ae31587192bf249da95bc07b2c1d49de38c8b7b23ee217c879874b0dae2e22868c6af24ed2006432881310b918ae38c95f926fe179439c87190a9e24ac4ed89292c662e7411395570a6216cc8a186230cf61be43878701256e18ac2138419071a2c0c09691a11002552a315d0c1203a43440e0862b1df558de8fb8a54ac6b119c2805633973a17e453043ed87da58c6153833105b145ae1f595d7032245aa1dfc8710ea619f41df8740874b0ec41d254ef8e5253baaf3c8130e321854af3562f8cfe3bdab16c5330cf5554e1d8813307e2554ab0dc7192c3558ae30f92e2ac53097488784fb05ed4f0e36e93c2ac4f0ec4a65508990e21d4c948484b9dee1a141e04681824605821e0c745078119ee425867b0d0242221d1c2690745562e35787190e7a4b044338865105a204cac556258f8a0da2b11d4c70cd158869dc8034aa971c64aa5561f80f60d1ab0ec3510722046c9da52c18c2a4b04948561b87620d2c1f89314ac330d640d183d6ac2f014c028820aa62f4c5c43255f7867a57dab0acc710b4d584e1a991990922445a971c54525c5572e887953f25a6097487d802d00fa0a7cae554a9867a52a2b08c2ab2119583e0aa82232b71583601781a6ac0720c4b01560b852a0c8ab04c6af0e7a219c43288332c07204cb015607a73a0582b02c3950e69580e39a83992afd566615e9598ac030fac90a95d6a4ef217493b8854abff146c9ea55fd87de3bdaafdc17d02b957e63669360abef0ad49db558b8e32562aafad44f028e0d641eb55f38e32446aaf8c29504f957be135957ea68b06848ca93d09097212c426887110ca4d1231dc63b035d57b604a9504abd7104c3a5535988121b641579358abd318ec0d3543b8322102ca1d874aabcf562c42655e583be397aaf1c0190f39578634e82fc8ab72194401855aabbf21944399345a68a1cf2aeec46708a14efe9dc93bf0bb1485642f90f322264f1a327c6d30c9d205e1f486bd242919f640b87530cfa52aaaedc34d2bb30abc1e355d787d61d02aeac2f70d86098aae9c73523461b8aae8c8652521573e3568824880f101c7b55149a2921cf2ae6c6f70c3a423c1c555cb817e0bda225d4f50896178297fd2ff2995572635384d109a651e401a55c78342457aa77d5ad29dd57160568dd8ab4b) (ReplayFast.packedGroup 6 0x53459b518f8e261cf28b7c4af053619da8a4c6af2749308e2ab8257282d0f4e1e991cb29fe09448cb4a99aa3245bc9314a0f8db210244369582872f0e5c3948a991846283a7b1c04f009a193a611ca99072e1ca4135885d2afe463c8d04ba18e7a1abc5d54a99872e1ca45d08a99182e468443a88332bde306254cc3f5072e1ca438986fb1dfa2a648d0887510e220cc3a995ef24c62a6c5e885f926fe303a54cca991846104cafc4efd882e4f325d0c3970e521c4c2fa8ba1082e4a2c8a48ba990be43cc8d04ba18db22a6454d86af100e45dc184878e941f2ea436c84090e9621c43a99583141d0efe1df874a962f0fd41eb4099813217821cbcb1717420e5a5f8c5f117092e861ff87290e264b245f88efd16f2560c42f90f317413bf68ce917710e21abc3a9958317552fc60a689d8974346743a586d717e10e5e58b8efd162e4b24394839710b92cde9648ba0962f1ca459b8f63165e17c458b4f638e521be48a18b0d0e261aec8bb83ff162e23e447b85fb147e4fa40a68afe9dfb05349648b78980f1abc9ed485d829a2eaa403c6af2afe201c39e4553829a2dda1cbc6af0e261cf440386cb0c9611ecabf87290c9219bc35786170e261bec37c86f30e7a219c432885f105a204c39a885d0e6616c40a6839904d60e741cb8f632bce1d8c29985530b4a301c77e8b27173256fca0855ff829a275a905c09b241553ae04d81a697631c9c237850327fa44725cdc4b929d52e1e29f85e30bb12de65c38b790bee2e6a5d7d19b21f52e8e393864096f32ebc3578b790e2a2ec25bcd5ff175e1cf4433881f2c4a2e8c9bf8b792aaa2e1ab12c5f1170d57fe3668baea3cb00ac01781ae85070a0c8f255f78116032aaebc71108b217540d742e785ce0a3aa70c5e329c2184cae6c1812269572e1ac83dcab930cbc16a55c58186508416283daab3700a403d814090af128442b556da2020fbc120962510c9026604c80c28c9b204c38a92530e6655b43268551072e4b3a9e7d3cf2b1f481c9484825898a2092013c283004d561638695ccab071c7caeb552d837e54b2ab2c6c12ac91f4607687d08fe703b43f945b9812216e29a9c06d26a54bee1fd95f6a5d31ce4b1547238e464ba288dc72322351ae635c92faa57b08cc95e53e38e3a4f8a92fc71724bd50ae1db942aaa9b0cf4acd54f380fa19da959c82d29e51d163a292b2a99756e407f8212a3df483c8f795eea93f1ca49dc85db2a86095488b542b85360c5297ac08325e922ce1fd88b28d0703d434143c988060f229f9c6cf2bfd4eeea1080c309a643da971c7390e520d4c97152f580f614b294bc6c30e32153c1fd9296a5430d3c20192a0a41f0d3c90751b58d6246d294bc25d221e5534ae5937729f61a7415a873527fe0eac9dd4a1b888e11ca508c6cd0dc1227620295f8901305ac404414d880a0b640a64687902641622e8c72b0afa160423595c48b9f14fc2f185da8747070474542d98e2a57e20a6c2d929960facb1487152b0a10141a7889d1136269c97a85d1136e0ad419e814d1416173c4f486c505f20bf412880b923160e8c2fa8994874717a4395822708324fcc21f887307560dfc4098a1a829b0cf43959585080a14fc2f189f50dae1d2c43987c910260e8c0a6813d06aa4a5a0a6c995077a4ee415a889b113a0d3c343868d0d26177c89281a71406026ca15814c8d0f0be417e8251006a572404a85de8ba310141a786871416173c4f491051422185435a85d08d0f04940c791a110ea14fc2f190f10bb227a434984bf0d4e134c3439583251d17461a791a1024a21d42e88872a6cf1aecac746878c2a1adc9b343a38f9210141a7822708321a1c1d151aba93e0eea2e8c84d0ba24d9a50dd1ab0e6d173e8fb867b0b9e217c879911314350b66b1782d9080a0d3c38c962c85b356141de82d92c5f27ec1f594caac530fa4a6556218d3614229b3c6d9055e209282cc71b26cd22ce82c825d2c520aec9fd84391165586680e81c31bc5583e38b8732abbf14bc2f055c5827e021aacdc2b505f156161ef94caaaa71cbc1c9553f8a7a16fc2d385a90de61cbc1c98582a9971c544254027845a009c1235423832a174a8d1c2ab23454fce8bf93b5941617c44fa52ff8832083a425c34f080a19fc42552c5856a0c9a8d1c6cd2119324639786dd0cc52d4603e9422957b1cbc24785a485bf0b7c17586a894374fcc1e442d985b2286c2028b51080a0d3c38c96011415286e16c8a1b15792f1e106820f0832446255ec4050e3257e455e4687869e1a1a55ec34f080a1c6455e867b0a622f1c50186bb07d6212a55ec719228614bc33d4687a2864fac297818f109a1a1c42243a3867a52a415a843f0d1a0c941d583a2943710141a7871914361a1433c86cd0dae0f041f589f494370d3c20285890e3258bc3a583eb10e21d4c8fb95f92b0922ce2de9240824b1b6409248a98bee2e0a16cc2d9115210441ff8719114e1b3450d85f11166295a50dc71907fe104445386cd14b622ce11388b18d5e1cf443288130e6a468c3c742c18582036419448a985b21c64afc88a7974a22962f88b8890f71ccc37085b12b3518ae36091932c6a00d216cc62b11664ed416c840f08222af41ff92c527ee1c64357887b0c02179439e88650f8a204c45288a72c36293429885b329960e6c1ca8c911099229e4c29627131d)) (q (ReplayFast.packedGroup 6 0x178c9618a1917660fac4254ae982663c1215ec2bd154221162fd8bf6857b0af48af8c150bee2fda15ed3b912fe25f40d09117176628640c782bd170e301442287d510d6560a422c34f080a0fac1e142bd831e049459f82bd069e101450c8693099a2fdc36b88450e960aac4388ae90f9e0f0c1ef83e329fe09445b6557f837e3742ab5c0db24ba4b2aab0c3970e721a7c269959caaab1ce4ad185e0aa331854ae7481d8c2a1ad440e9212a8bb217c3a154178c3e187433953e586f216129abcef70e961bac9ab508b87d2422a9edc40522fd1f4e357873e878f0fa435e82ab0fa621a40ca873f0dd60f1a9e6c6690cc611349c5485988d21c9c12f945d10b21a4c33a84af08a14da63db88670e854c861cb855704ee0a4c1c552e785360982161c35705860f72941d28322014b062348584a4b713442285207828e513c990519f8d764992882c3f92a3e0d449739241220a5492377c09500690f4e1fc83d28d0b1ce4ab546798dde1ba434286790781374e6e9873ea32f083c04d8212a31f0e5c0228043071d45ae1cb83512b824f92844c14d14b13bb6334916f0cc50f4e1cb83512b820f4a6e9d1cf078d300e0a68a5a97e701341414b1990821d4c95c43d387a6547a586c5e5099a2c34284852b0275189eac78626961b13342f28500950f0fd41ed43d387a64a2a42ec6f90de617140aa85a8848707e4121472ba4b652b2326c3310f1d0e5e54384110e56193437c8a87228617ec4ef872b10ba193437c8a87228617ec1cb87132522217c879874b0d0a45ac9648b6e8e572c34395485d90ba0e5c3958a870bf62fcc9318bf110be43cc5fc8b1897e719341cb86f9150e450c2fd8c03160d2c067768dd2950f2a1c5f986f9072e2174395864d0df62c7c94888651026219c8a1871316022b1c5bd4ad7844e083a543cbf3072e2a1c326872b10ba1be42078ad72592450c52a8bf114c12b5e326872b10ba0e5c37c8ad7228628d256bcbf114852a1e395839721122a1c56b8a64950f0e5c36b8a86a1134da43264a41a592290277ec86710ca20cc409883d0732494a598c14d17051936326885d072e2cc42f885f52522217c879814d23422c9a607d1a114752cc61cb8b310c9a303c77e8a3c981f2cc42fd908916292cc6964864d17e6296c552c5fb1705193642e814d0e5621741cb87130c9a2a9429985f125824a44432885f102643cc6078b88954b1934395885d072e1c4c5528813174a2c06948885f21e645fcb02958a954b57441cb464da5924224580872b10ba0e5c37d86f311ea0fd420b8b172502500494589ab0332067434e8aa5247a219c432882d1066193459895b1164a446e2fb8b1496031c4c1cb885d0e5617c429992c125222194409885f21e6303c580464d8da61932607d60522fd2fc6ab0920724c52f662078ef6966f103c8cf48b1a34228e2395d08917b221745f8872b0e262c742fa814d14722be411383f5082e2c8459b88b097b32fc442e872b0df6303c5ec90899dfa0e5a607cbf1072e1cac6078a391dfb42248d04c0f97e20e5c39585fb1622300e8448bf98db257aa5f8c85d029a2fc439592c9171e17c45bf4bf197e24b24395871317e657e45c94bf3829a21725f8c85d259205343a4872b0df2450c5b883970d6a1cac9488867103e2dfcaaa8b9295072fc454285ef15052fc62fa85f917f12f6658f814d15f12f4e5bd937f17392f4636b86d915ed2dde37c86f30b492ce61f983e913a52cde36686d916412cbe96489ac964f28dc9648a5696471014582493da34226e23a2c3eb080a1d1242ec72b10ba3014366893d072e2a1e844874a947f0fac77b493d8e5621742078405147e2c8a42ec93d150e2c9c59a840f127a2a1c42e8c20964f2a1c49e8c210e2657e420292c9174d24f637c914312792c7e1fa8efc927b24f4586c39715af498c4338ac7905a446a49ecbbd0bee17ec1cb86f92522219c416893d2286446c5e9493d8df20e5c4d991430e2624ec49e8a732bf20ffc20293e9158d26ce356845b1366498a563cb9f26fe2df2543ca870be21c4c44e8bf6950f0e5c2f88b8b25924a445d48b1a947f4b245ca49e7821a14b24d9d1892ae9154eac686e0872f0e5c3948553175a0d3c38984052c02284a2a9c3970e521bec1fa855318363bf454e85fb17e5154e1cb872925922cec1fa872b18061c4c37d855307ae063c33e88f990e246822a9c4170bea2a721cbc3970e561ca42a98b1f0e2605348d08b9110e21d4c4d98a87082e4a2c47c49b38e560e5c39485fb17b123e696e8ad690bb1c4cafc43bf881e57e21cbc3bf10be43cc2a98729136621742a98729136623dc47c83970df61bcc1ff814d15fe0fd41ea940107ae1a741628411147e4fa40cc8b2f2b6217bc59349b397520efa42ed17f16710efe1df92630e522174563923d13cd2176394871310ba4da456e923d140d0efe2a987290e262c3459b83bf2b062e821dfc9d91366281c36c8409077e58b259bc7290e264a2ca8f83ff031e1cf433c86af0e9621c433e8c18961b498c3948713161a1cf43578bd0961b1ca4586951f03421c4c9bf873d0d5e303c2fc8a9a961b1ca42a99263161a4dfc0a68b850bee2e62586cb7713ce283c586485d8be24b745684553a5921ca442e87290df21abc8c78867103e154c59b814d17e1154e35791430aa60534ab18b84966f) (q (ReplayFast.packedGroup 6 0x1fcca338d308fe731d40dd84351a1d1dd630e8621096230520fdcd2b0c3e52ccab79583012a121c1c9936d0dfe560ca72870b0c3e34ac04a8487072616bca7a804703f634c42c98c9683f7251463d8d37192e07c441d8a770f1a07ec91d87751a4a2e0420487f2ab0734ac34f870b0c3a1a3c31086f70c122cfc16984730b0218342834c8dab0616342c78c8cab0734bc2c98c92aadf34ac37f870b0c3a187ca708cc9072614446638ccf110a332c2d2858d17c2189e35a871d0c4d53d630e8621012a13ec9559506a9cb014c09086eea9c34c546674f058e16187431086f7096a3c14a8b54b39a56046ca5a8577199e184408d94b50aee187c1c9936d296552d61698083028552ce5b2870b0dfe187c1c985a50236011c30e868f0c4234ec698858d128a4634a59949f88e612d469f536d8a22144c69640afa6da02ba96fc05125bd524608c918ca90f448c282544580524df299cc05126711bbe311862100821bba41ac291062e20d29f7c08d01e202ba9efc319296905660148158a7b30bbc8a340bd812602f2695d1d91a554f4607480f518a54dde9bb81cf03a2311a8c1c6e323061f4a9e4cd05073233a29d5c61f0c460a4413d5377990a078c62653398086188c310809b023600d21e0c2ab078133f60d988c896c31c3430e86230dee463c1c5838d23ce2d82617ccfd19720704617942918d94c5e99c8d3ca62b1874310944486031ad438e830125214a5e30f8623281522264448c66a47706640ce918ca45f05d44da51d98c3e18743374cd799ae31960df81b518c945b614f9416a0a718743118b5e8ce7187430f82a10ce53c169ef84729a1730cc68584db1a2519ce25a86729b4730ac65b82cf19651cae39587349a53320462481d71935335e8b68c6698730a2c1468cd69843114c2c14c1589e611ca603c61f0c42167424b4b658ae22d92602c5e908e52fde1fd826097a734b469484db18712ece1a683e506d12ebe14a883496db1b2c38e878e96cb12cc1694b61823248b25afc29704c12cfe34f870b0c3a1a3c31086f7096212cc283858108ed2c7e090949095d33184693830d19f12ace1b1836520a52a861cb95c1245d2a7e25b91d892cf089cadc494d87de0fcc44148c9a62e1cfa112c2252add21e635d871527aa47da400c1ab034e14fc01593be8f8f1c54603454da772445c2a6474987e21f4a1b7c3f1258e1f1c1b74723808a53920d8c4ad03624e32327cda31aee4e346d3401582720054123455f86a22c7a195c6c304a64dda11fc3b11b9100de19580370abe08fc32743af80a6015c2d7423f8e4610442fd937f0e7208fc5ed89f517761c7c35d83af16b20d44b15917717e91c8e37983970e46178c5c385bf235e1c9c59f92d50afd1c8e1cb85fb12ce2d642fd8bdb0bf64dfc1d78bba8c9f157c195803726fe2654538864f072e016c5288a89233e21943e2961b1541193e39188c91196151432791952aa91c8e4ca937f14e21aec381872f153e0af430b871523ee45dc432885f07fe43cc39192f900b629445598a8906960ec49e2464f9196068c46481a5231a4dfc53889950a8a1a1426e834907a20f341ab851900b62944a27847b298e2d7c54483f1233e2a7c0998eeb10ce219441987c50c9e0e6498a4723a34216b69648a428abf00dc28ec51d0bf217dc53f451d952217ec5f245198e06521a1d7d19f10ca1f14b0d82bc847f151439c85e30b7e016c2c0857d06a24f8496a874880b714fc2e785e3170e16fc57485810afe1c9c59f4037865606845b68b61042a4fa401b8879100225942d693c916ca4f443498939129a0f7c37d834906a256b435d8743122625d443388650e42178c41687f510061f1444d895b0e465654099961b262a116c11f85190a3a0ebc02d855e9003068410a880127d12db620b832a925748ec06648018bee2532195c32b14c2138e2fd8b8886570cac2f18b930bca2dec2718b9d17661546400926289c72db41cb832b0bc62e4c38f85e516f61aec4ed892b12520af45d792630b62219c4329613105a1fd4419881316f257cc8bb8bab252e2afc5c480ad0982138c27085510a1a4b3c1cf864e975f178c5c9871f0bca2dec9ec926296db0cac2f18b930bca2dec4ed8b49233e21943e28b492c362eca58bc33d05f50cae495892927722e242fd85f714c22e745e991250a8a4dfc8af89db0d261a9c0c7911706562c5c5c9949f16924abca278133233e3bcc43483fd0f2a094c0e580a708660bea58bd3b922be445c89284d30d4e1a4c2a285bf0e4e15f42c08ae90b7a584c12a823b175e1902574c5bf26fe506489a94e10b4e01ec8ab432ba2be4dfc2a29125277224ac4948ae90b7e2c5c59f857d10ba0caa59fc5bf22be4dfc2a294cd010612a489a8b770b012c5e2df915f26fe151489283972c2615f4a6683930962169c0fb861295d32eac2a2892b12522e4ca7a845b15d25584397866f21c12ba65c989db1692513c574454ba31a1ce41cb87110a9614fc9d5803486e70dcc9f0459b80ae166a50cc0fd12ff2d4421f497d8822103c52247df86a22c5a3abc2051bbd1d261c985a6819f01a43af87df0ee6033c241468b87d20aac20486798db24d5a1e3c3c70eae0f9c34594230e9219e2345c2ab07ce508c35f86ed0d150af615e8c210be22fda422c6bd07e61cfa15ec97f12fa211455093ef057a) (ReplayFast.packedGroup 6 0x479c218838a886f0c64030850708ee10dc2b6d47318a603b46794507a8c60c6403080e50d4200a4216843710910c6603080bd063215b423b8c4d01d6141a2b6c319017a0184014818b199d0c6605e8061199203b407c8c4d196e20d465a83190742330223bc0410c46188496f44238dfe1c2c23b85aa80c3108c05e80610ada18342ff8cce8adb03cc05e860f1991018637f870b0b52108c03080f1017a1844283ccb70ada334a030c42301e2039c07980bd0012114c34f868f0a0a33246478c5d19e634d441a806119ce08043d3406180c2039428392291951141e2c780090c3a045c0f38809151e116c53444778956511a211c423187603e461680bd087a30aa211c0bd1856181c61f40bd81de11dc05e94690ada310a1d6c3ad107502f623b80f701ca1874311804123ce1fcc28380bd19be014404988351a26339c2118b67195222144b087a518ee348c1b381d3109d2d9e311861d23ce337ca148c77260e0b1c3c9488581ee1fcc64784770a0e20d467383190f4f0e84691431986324462211c0f70fe6188c23b861d23ce337c283883519ce01440208093231a044405e805d0f4e1e044428c8f07420e7469184231a012216689804129ca2584a358c7706ce04d23f9c0e90fe611dc2b68c60904f187c31083868fe711dc04980e501be0c6441a856d1a4e10e49e447a584120c6406d456d897245b2240c443090111de07a80f727a2209c6798093031633d2004d1d900110dee30f8623050209eca2c40099a5600244428d3e85a703d41104137893e46f2004cd2b13e61e9400440c78c3a188ca2c91e72419002623b813700c6017c1408009018e18743118c7f05a650bc130835d06f60b1c69081c10ada4e0c621476781fe4f7a2b6c009026e0b4c30e862323ce4a5ca2c4477826e0024a3182d3a52e483209bc1371a79078e0da94f682b706cc5b341379a56187c1c980c71a5627cc98a8d3901ee05d498b861d0c4234cc027856d188600e43b3875b0ebe47b43cd821b039a056c169847700fe135c058813701120374630415b818e05d469589f3262a15b462187671a7203dc98b8d33009e00e43af879b043607343ad877d0012153c2bb876118fe16240f1930502fa04440ad456d9a66013c0638d2b13e64c5469c80f702ea4c5c30e862128ce13ec63f84770076153c5d740099a5627cc98a9317018e187431087f30ada002469e8d39188603dca3384fb18fe11dc239803b0a9e12a4699804f175f1d843ad81e30efa53949878cb096cf0454a42456d8502187c3118d05050e09ec6744009818e03bc3f98d2b13e64c5498b87670ada153c2bb800918fd15b606380ef007234ac30e91210ada34ca3b3c0c71a5606fc0da8c7f196215dc08d94b4816b1d9c05a4b6589421d8259fc2a1238127ce8ec8d3e92c3014ca4848a1894e14948f085b68de31bc419b482781ea03bc61647f982ea059c64947f382ea19ce0b98d028a0f03dca4741e39a7a525469940c7818e078c69f4283829a27520f1c60903c5031e69580c703c60a0c25a916d0ce6315434b86a10856316c1948baf07323142141cd2b096a45b430e862108e6078c02386970d3e1a84347805101fa1fcc3fc8827110a062428391c108d6024c14a828301b5209e69581e30fe61fe430e86212a2e1c2c37b86090b011fe607e8051096a45b430e862108e6545c34f86a10d1e06042bb91c10a0e451c14d843505f11fce30881e2850710ac19241e39a56334c25a916d0ce6538469580c7189a078c66984b5282e32e465b828d199203e4633816f0076188430e95170a9e12d42398051008e1a7c3478623052a0a6c65a8cb3285a01341418ccb110a141c0498035022204e43c091bd227e0e746038c848507013465b80f918ce00ec2d884a71e0a1fcc14141e38c4218740f147f38c3a188c16392e71b451e9630e8621096a3014a8b446b8c4618840288093006a1c2c38681fd03f204aa203c2bd152630445968b67173e1ab420340c79a56031c3d2846a8f7b1ab441347a58c3e34ac1c9861126d91de614282d106161ef23bacd390a1e34ca313c88d029a2282235c61f0726144c66341fb89421e92063c0c70c3a189c4f940c79a5607ec063846b199e1874310888528ce3c14669446b8c3a18846158cd703c7333c2bb951719a5031e0fd8d2b0eea182406380470c3e0e4c2358071096a12cc59f922d02220464042843d198a51640f18cac88d71a7c30e868f0c4211cc283860d05a6153c30f83930e16012406380470dee1604235806f050248b4088811903c632ac6148ca71902128401c80e70bbf05ac2c8876083c701246988c3f1a76325c01c80e70942078c0b59239265911ae38582d30d1e1a7c30e862108e6141c08587f30c3e0e4c2ef80470a4e11ac0439447195a34c469d8c970b221de44b0819512411fce023870b0c3a1884041808100da01ec0c482d30fe611ca3bacd2b0c3e0e4c0fd87748fe71744235c70b0dee11ac2c0818129b205023bcc6a10e1a2a1a3bacd2b0eea1fcc30e862118f62d94a338cad0ef2135c695861d0c42527a3bcc70b0dfe16943bc8d2d1a5e30543fc87d08ef334dc0f585670ef21fc43e88d3a98f718246568c7b037610d468d4c1581da4cfca5d81cd2822325a3f9c7750c3a18843f98ca9086a344c0dd8c7728ce34da3f9c61f0726143c653861d0c42)))) (q (q (ReplayFast.packedGroup 6 0x6c12087150862007c1b5814d123a4b246558906872b4404433882d0d710dae218807500e601dc03c836b129a0dac964843107e609040a6888a86d7090400f8615029a1c54909886710ca1afc1ca884d0a5e14cc1b592c912462b1c8a1891686d7090400f86152426219435f839510ce20b4af3843106d6244a1cac2410756007c218861506d61af438a8349072a463c77b86d712091afe120801f24262194409925286d744041f783b1069656da00fc43104821c5400d8075008e01dc43f88651026220c1dd801f12aa24341d883ef06d61cda00fc241029a220c43f885f21e6219440987c90d7e090438a801b008a011c00f86450c861bcc37c86fb0d1a1a54360888f112e24044898903082a0f748bf818f08222a6445695bf1215225e43f88651026090438a8897113f0ec439b489788620fbc03b807511060eec43f886504821c54023836b8f8a0ec41a593c506d6155467f488f92b2241c33183b1069609a439b83a70b62052c2c785a912a5007e441887f10ca204c120871500361ccc00f85b320b2241a00fc87f10ca204c12087150e6a0ec443f88651026090438a87330b62220c42f90f310ce207c35f84310d7a007c488890112121b7415f841512261b34371917f277a0cbc208915b065222b48aa85a70406206a441c87f10ce207c21886bd0482011402392c911064bbc360814d1252245c36686e10a362462441c14d124d21fe21886bd25b6090235fc4310d7a090438a927908621af412087150e7a21944098867106609048ce87150e6a0e6441e44318482006c21888d918f6053448e4431848210c49648c7b11a62d1c43f46b787e221fa218c2410d6e0f7c54784308d6f090438a8041008a1adc46a82b5067a24a417d87d30d8a1b0c43389172afa249a35bc14d0483006c4ae871f048223945478c7b057a0f7c49687d30d13217c87993da8483006c4ae871f008a011c35b884b125a4b2420a891504821bec3878cb312e21afc2f0889f0d261334323893b0d1225da35fc043079a068444f88cd0266104477542418036257438f86b7109624b496489150696105415f86bd0e7e21a43ca82c7008e0f740c7889f02660dbc0e58241015a25dc49d86c1161a32b235bc3ef07d22454964892c8863053446a43c7815a04cc6b8401b91b61c9c1cb86b7058e24bc020804500360ff41e38431124e32a448043c78d7e178c46d83970d6e24bc03a807300ee01e4447890b078e220a447c6bf0bc6006c35b82c711b60e5c1fe892f0e4e0104022888f12d632a444b488f8be20f1c44746bf8d6e24bc46d839712a2006c39388c3058e32d436b84c10bee247c4b182ab23d2207200dc01b12a2236c39383970e261bec49786b70d7e010c023927f07be1cfc4338865105a204c46e85e32b7e15fc46185b10e6e2ebc2fb85fb117d237648586b912d5006e15f88db0df61be4379801f00ee173446e85bf003610541ee8c470b52080c219801d865245a4191401b857e007400d924929260f6a46ec8db0e2624bc8fb8867105a17bc39383970d6e242435c896291b71cac35b89510e2a236c46e91012622242c1f492c91245237639589510086011c43288130e661cd42d883ab0b061c3c8c78c0491b72d9c46bc043008e14f42df85828d6f011402386b70e4e191c361872b11ba17c446b472b8086011c29f85e30b091ade4a886b70e5623742f188d7118617dc46d472b8082011415a8c7b067a0bec3498b87029a248a35bc07700f219dc4a485ef1282010c023892f12a233142d8853d0b060e5c35b807500ee17c41dd8cc711a64f3c1d8872b1dd1331e63d8cb4998b1c5cb0788550ea647da4a8c9510bc632b6659897092a3230c4a3c9690bee2542497c0430082011c656892e92672d9c4a3492f926a16fc49985f7125d24d602180470afe178c49a85f1125d0da61d8834b06d132d60a68918996717c44a849498be22522395c71506ce0d943954cad8bd215fc305850299570d2c1d8956c995309049b54ca78de6160a64bceb51b4e323e0dc8f78990309eca4b4c7b87ee2a3a62dc1e71c21314e7e383671ff5314637987010b09311e15f801d003606a41ee4c3f9ee64c647924c3b9d6e565c7bd4c2da04e55c475b4c159ace3aac0da8e96982305cc7724c079ef215547474c0592160ec44b84baf92a20ec448243c18d7a0f02057c08b01ce02bcafb495f8bee25224a3c95f0bee251a5b3c5ef128317c44a04a8f867a551250dc60f1f79230e02180470b7e15fa196c05500a21a9c34d832c910b213c46085f71175213e2fc85fb1289202645d85f111851fce08091568de31bc410f47a78952286a13cc0df005a00ac04e809f229609e424a47a583320d6440d4687820212aca5184948b574b849b7934c8ae70c2c19b456d83d2356a2b2d16925e209da283d325072e534a235c5650ae61c42218c9dd238e0e5c21889d300b6275c2f889d08863274421889d5072e26ec38985f113ae4dfc4e791f7086f1a1c4324431872e26ec38986f90bde275c8a189cf23ee219440996268633144c28890d480c302f418c8c8500c20024229869f0d1e184464780ed188e141ca74431986321844218843d063110c6218831900c201042b6846b26b510c60308319086e10c407280290d1e1a7c0048453017e141e304850088630604386861d0c461bdc23b81410ada) (ReplayFast.packedGroup 6 0x6c2e84cab803656c2654c01b2c4531ee00d96128c57006c3154c4780364f9a459c01b116530de00d9116980b006c9df4bf380364d125d9c01b2b492ebe00d95a69753006cacf4b9b8036531a27ec01b09f92d9e00d95569647006c9f44b0d80364472563c01b23312a8600d93ec8a4f006c29345bd803616f22a4c01b0a9106b600d81ac9533006c8db465f8036197a547c01b2861286600d93ae92ef006c9444975803646524b8c01b266d151e00d854692df006c904496b8036472a4b4c01b2259259600d91d490b7006c42d4963803643ba4afc01b2325257600d918a92b7006c8c64671803619c24acc01b226d255600d913892a7006c8974035803600d2043c01b010d2546142828d20cd2536142828d1c8d2526142828d20c9251e16882cd1b65250617e82bb0572069a49dc40f164524e635a871725223bf48bb49358e161c0438386f92c0d24ce00d84b723a524be1f89282925b03fc50c46838d621a0a00bc1c1002d1ece36887b2826f013c09b472581de1c92283c1850a0d07ee02781fa92530d4455045198e1e1462493c03d17e5248e3569562923f1c845d943418d364f32112c34104491d2639087488ab31c642ac48078e2a201a33ec71f0cf902c60b280b089031274240488186a2220248ec2952a65246607395f6922f0e5c94f44dd872e13721c5c39707150e461cb8390871b0e5c1c6472d872e1cb20fcc1f927e124561cb93e292270e5c92f4911856a52ba486c397269d1ece35987b292171c7cb1649098066529a483c39727ad24161cb961c8e531ca4aa149038d6255d2480c62325c523fe00d84bb053e47aa469d33d23ea234a173c38505cd04d614694368163044c09a401389b61e7c3b480b1000e004c35b48fd872e529209bc0f7026d078e26d81e291ef2ea48fb48f587d64a82479c01b08de150c8c59193017214222b9c285249a15ca478cda9206a136c81348ef82ea05cc39b48eba2864fac266937f24da161c25584ad227a140c30986c502a1239e09093d324b90e3e1cb838e91cb06cc9a648e391c637bc2508de891c7127c2538dea91bb002461b84db1a45236e049950491b3006c5cd446b830a11ac28343818966111c1c048d78886127423048d589b64d1a469c1df0435234601c80e70ea1062e243818b0afd233639d835127c1230e03f807d0ce922fe38a871f1801218638a872110c122b62fb85fb151922769f594e883c703bc0f1489b8946436a44bc03b00723572449c0f90ec1223e186830b20ed0cd672d8e510612399a16bc54322550b5619e92f10646424c3ae42a78d660a9c19882d6815302a419a82d4910700b401881ae91030e5c1fc838a90ff1b1415d80b905f5205e10292588edb0254a8093628e5705ac0a74725836a1db48ff46e3884e4be236cc01b00a6481235fc0ed0a1e034235cc71f247e52aa35bc03f09b6128c93046898d1a1a7417f46798e2a1e3a326d20f239e43d2297cd47037e37fa26cce3d06163f9a1b5c6a70a090c661b28fc480f306fc0d98d8880ef0c64735850d1cd101d676c8dc3037e3fb2039c71b265d01161cb910880830d349ac401f8bae06ba00dc041003e1364022852f003619e444e88ea808b1c4c38f871d06d62552020c4d90082006c35c807300ea239c1f7804480eb14bc26c80410d7201cc00f86af0d9a01d4483840f10fd01d629784d900821ae403983310d9a1c7c3c74073803e14bc35786cd0036234446c88d3081e1c7c35b8ef6808b007c00d804511e2236448387210c990116297801b00ea01cc03b80790e3e1f4c432885f0f8a43cc022864d11ce2204b0d88fe8c9b14bc366864c808b006c8d088d08083010402282b907ee4fe226cc4d90cf3103c33c43ed8f720fb233cc01f0cf257e429746798e2a1c7c4ae44d989b21ae400d88e711de007c478926310ca204c82c88fe89b3007c297801b09b223bc47888eb0d12498a26cc01f0a5e136448e856b8e3e0efa26cc52f0d5e102402183eb003e224c29783058e3e57e2023c1332a95010e2048678803f007c39588d71265007e182801f0bd215ac49a401f803e230c499401f8e4e14bc02180470bc615fc46185b1003e1afa182c52f060a136435fc71322e11366182852f0e5613642f791710e2a25c226cc8d723ee1c544b4430590be43cc182872709b10c1635f885f21e60c1426cc8d70e56468400d88f30bde23d2182c85f21e6219c40f882d0a5e1abc366801b072e239c4868915245645fc37186e109b20c14a8c401f928e2194409960f003d1afe35f872710be43cc43288130036468447b872511fd1afe42f90f30036235c39586bf234223d235fc85f21e6006c2f791a111e514be35f89130e4214bc8fb885f21e6006c8d088fc8d7f1afc4ad839711ae1cac4b285ef12dd14be29788170d7e01144ad89391226238c29b86c512ea1ad436c801b081e23f236cc721003623f436c8f6b1dee24a41ef82b928f119e615786788a5f14bc40bc6bf00360114441895b11fa24e429b89750e3a205c35c892891170fa49ab48838d7a006c47e8913081e1b6443fc7212bf91afe00d88fd057a05348d0892910e61ae43e289132c36226a35cc043008a0e5c1fa91088a5f0e5c0218045057a05342979109125114be1fd83f511a910c6366841126c10dae02280470d82191a120c6cd0dc5007e4af89628037)) (q (ReplayFast.packedGroup 6 0x466612a8390982337ac608519581164cf2698c16f02da059479041e980a234c20eec1d103d207740ec8e0e9c5b095c1db83149aa30a5c14e83149a8f351c07780f71b89351e6cd80f31fe5039e6a38e2d01ce366a074c0e91aa203cc0768d429aa336940738e3681d303bc07b80e91aa10936126838e9d0305cc0b38e809db7014407d80869cb3476c8e88e589bff37fc2898eda9a8f03bc0748d46a3071abc38a9182a3270d4c1aa85bd173611428c7d2130e3a4d0a8c6c09b1bd20c8c14a9168a3171b746f4512d82da44b28b6c0eb1c6d44fe02b84a9010d44f608b81e728a144e611b911f072108660b682189c33012470c513781d603c46a1512f861a02ba2efc04b0bbd44b60b881651e593a260b381751d111f8e184830d1bf91e0610291a488bb111c01a415b82da4c3c0ad8781001a1f8c22e45678d1e1a7c28244818a1e159c9cc84809ef3369c0de8f78a25715c46384379872e0de438840c185d20302841c04d009238aa7efc04f009a3f7a823d04721060a24826504785160a348235061a0c244ac142906aa2574214830c287051a4182176c22f05d94476024850f093e033a18bc317222f0a4413b5109a59600d228cc3590a31441e208840f1469441636f86a8a1e30af4ac08b348f9b30540e187cca1df02b498550dba802105c9bd4d8d837606f46ae4c159b1a30520f4cf151ee6075c71341d183a207a40e981e51c21074661f81d1039e385a828c1d518b741440f58c5aa0a3387c0f88f0e9e6f0a141468f368027128c00949d9829a0af2485c3511306242c42f90f30e961b5c4e8490b86a2260c387834920a227644e9890b2286275a4ecd05106a21c3c37d85e92522276429b846f27c941461a889cf06a24142832c4650069414695c89dc930710144c18d249f5b09ac4034983880a0d448e3840506a2277438a89db0d5e3eb44c1888d07fe0d4c1aa8703044e4144832960916f1419636e9273173603646f48210a0a30ffc197906516f241449395065ac06210cac35051844e2e6c247919702aa25ba7d6c351080a27744ed8fad0b621f1a7d6c351080a260c44683ff06a61c3c38185a90b4a05548ad84af12de0c8c4e88203158e17c46914fa982aa088a782c66f095e0e4ca3b4efd88d2191277dc15d04153b661fd94a89307101476c4403880610044c14ed986a210444c34ec3835e496c01a48d992be44ea0c3c18702162362760c2b51d33187436186a891170aac4454e97a22643cc1a78405278d207626386cf103939ae3668e5a8d171af43454e5b85560fa484646d58daa46822e0c53d0b82160a728c11b26352a7e0288a9e9bdf127ca73423185c608c412f4deb82e205d40bb8ea88b73143c2dc9399090537a604d80a1065100560b783650029379e27d93629b87128cabd85249b670ec415e4db18102587a6d1ce991ee606fc6c74d5ba03a3bec0d98fb0954710145514237846e09ea69fc405139d34ee71b8fe106163fca69bcfa91f5a136c6c74d33837206d4756422384460632698c0ff010d34be8cb81ae9a57015414a8086826b05cc09a4d0f88b21c4493d81ae928f251c6874d27a96217d42fd89f099ff17bc2f889ee945328a46d09007038a3ab2514ca29038233fa692c40f1355348e20289d69a3701fc04283469a1f41441678dd695cb103c2088a309547103c5514ae3807e00f401c8db095bb10445194ad19ffa3f2c1b28eac95775354a6c81ae87c7083497f80de86370c6c91386a880830f8c0204a29aafe3baa46fc8df15ca2b8c0a6871515762b4456e84eb086228a2568c5f115a1340e1a982609a03038c070802b00fa09da1e2c2af08120f12659c4d119650d7e1af93da8fcf0d640cc83d68e2f12bc33a46298e2e1f9c40986290e6a08f41d5838a99ff3ab40e18d6899eb07146ce4cf3a33609da673c3bd006d337e14d82a1071d2cf636986cd1679333e1be941895d710142078aea998f0a7414c82f696cf13cc238492987ea24a24bdc51101a125e614b838a92e713149ee91f692db196488f42db8d760fcc9b482da92af0cc4883494b8996114249bc141005e097a487c0c3018a00a498048fb807200fc6f348e1807200f401f803b1d8a357c27d8ec086df1aec1b748c58962041c2964899812a069a43bc4b10a591db697a86128db7020ca3b44df807200fc26086b10a36137a31bc03d007e00ec76186371dfd157603d876c89d7105c591436f807200fc985430192960c042f8896c86030c0447086bd11320fcc01c836f0e7e219c434879510ca200c3fa894b0076331c0e58937031e133487889572bbe15721b7c71512f50db636182b907f2547c12e910529fd0c0644c836d16f213ac01e803f00760c044b992fb121e1c841a6836e86db13ac19e803d00760fdc9648415249246cc48782d50692090c390843f07560db43e2886512f21d2444c44eb90ee24dc35d88c5129623ec36d85f112da1ed45bc82af081213ac9ab48778dbe1b144628877007e0024667896d0e7213342f2933116cd231646285fb1295333e2f8894a998f00e401f953889d70fac44c4473806608c42758472998b03c414291fd27dd258613e827f010a00cc24a401b8036258254fc01b153d2c7e00d8b1e996b006c91d454b8036152a659c01b2ac1166e00d859a995b006ca364801803620022a6c01b0a992ec600d8bb08ba3) (q (ReplayFast.packedGroup 6 0x386a714c1d503be38a29b4cb5102754d8610994a1024200d288ec30d22394d667f4816f1d4d4d5e02780491ce54d3e88c8210a69b03d407b90a28ab71d0c38f855aa68f26a40a6899a81a30c3406853458e2a1f4a068c0eb01a247e68fc8336a687196c4b053378b3e084a972c73b25c94cc618680caa65b1cec996532f8f2e1dbc0688e7aa65b0f3465a8710816702cc19889189e830e6c1cc8f40a1fb0c2c6dc4e09a4461772583c6ff0dfa43f48914ac38a1a1444704458580ae00d44ae84470b091a2e39393a68a43148428f8b0716de1a2c5614fc79f8e3f141458fe89fdb3c7c7f4839b1fd94c6633b866f00fa0a549c980dea4df49bc78453178ebe04dc98ac0491ce944a65be9611159533fe177912900fa09824ffccff13e217dc4ff5307a60e4c2e2f885ef17cd4c1e5f785f7181946068bf918104814c162109419041d4c06346869506494bfe07b80f51f21418e0d98cae9df309648314ed19dba3be4a458ed0a56b4bfc95a8eb7036e3a7a95ad2ff03824ad297fcef3202206cc7d24d1d9a3a06dc6574ec58aae09fc1a9838a8473535c1ad823905f10d867798ee706c23b12971c6ad0d66237a96fc7e70fbe050296dd10b250e0f62965d2cb03aa076c78c52cb9ef6079c79752b99b0a079c6bb525b823606ba904d44d26f9200692d88009acb3594871513784a6191a6eecddd207940c671e85132061387670e94fc944328841f38a549b5b06fc6d64def8a1a37ba6dfc1bf1b7d039e89b80e69cef40bc2898e3a9acb144c73b4cd799ae06d40d98d649b23482474d8d911eed48269048d91036a35b2904d2091d653cf62de83909a5b00244da8f3d093a34b281fc28b050e40fa902c19d20330d5c01a4dc19b82406287ec6c505ca1aa203cc07921f934a69bb8d28a26f03d489b516d837206ec6ed50bd8d8a0adc17d50958d1a588261fcc3f22d9417e840839b21293bd60db81b31de931de7e081b51bed30ee82a90bd1e15305660a8c3a911f515c63b4335911e0cd482f90969be313749024de1a06a3c2c0df8df09b8337840df8ef89b37424495c8ff69ac7366c6e08d6303863b5a6cdcfeb1b36071475352c1859e3f3270ec1df03b63872941d3b9232137060df81c11b8149ee78d901286d71a541b55065865250941b543418a6e0d048d84f4586a2571276fd27b1dbe376c0da8fa49dbf06dc9414237a23e08dc1c74ddd9e1a06fc6fb4dab9dbe3fda1a0c28f068131966328daa9b2f30a46cb8ea080f3377403c81b51ac5365e0df8d969c1b3fac0ed8f449b2306cc0df8d909aab35547064edf9b8e06fc76f4d039a060e32183c95f20ca0c1a884d4010fce4422681cd0306294ae60e18dc6a0bf0c3c82f51d38e1a1c2c8e952b583763dea950c5bd07194a7ea008034a4370e3418a870d089d466e0c293849c33012c70c50b3809e012c7944e59a0c239643af4dc59b8a06fc76e42c981160b226c6d0b32336421260ad21b1d3e06d46b847758eea31823e6c7cd182a3634ad98e8e9bbb01e47494cd79b1606fc74a4c65aa1e37740df8ef4985306cc0da8d72984f335c6158c65184e06cc614529d8d8651da944c29f03d14a0e0e18d94a4f740446d481bd1ef53a2e6c081bf1d1502d605a915ca4f327741f289cc83cb3cbc80e81e51ef5223e4478334a4e71d7c3df833706120c34715526f837e37b216bc09505ad498634786a105fd497e34786a105f9496e01181a6a19740f46fb81c32195494e77781b31f41493681e90cb03823c3291fc693256948ee34695e0a153257485451ffa47647fc75b523baa6e070c0e08d70a3ff54b46d44daba0263ae40e28daa9d0340d48ff8fba9a633a04698522d8576037a913ceb91b5606e47be521185c24a72904c1b91b4948160c29244a3ff06cc7854d55837e35528fed4f1042542a639392c10069418e39393709e973d2c85483a120c5113e179844ea0eb1a4cac44307806a257422842c981960c2c1869074815f0b2418380aea3e3013c0248e5686c70d8c7518ea906c23aaa8f5c17f29e142f61b290bca3b7476c75943199d4e0c647f451e99c6e144c81551e18d5e4f548dd51db9ffe0d947e651bb8e421f4a726c04f009a012472651b7897646ea6b5c03b007e00e46b54f5faa261e0c8db4d479a8e3d7a872c89b21ca127486e4e19809e386275ec28d05123af2698cd311cfa05a475451d588a60024a66926ea38f0a0413e9060a167466c8e350698c3e19bc6695067809a012c78e4d4781ea351a7afcd4701f203c46d24d5f807600f401c8d5e9e9b0cf4a654f1b83aa076c78d4c8b83b6322a780c299077507be71e8f3103de407a44dc49f1135314e62990be917322e48598f5f073a41d245cc8b91e9a0e6479f48b987360e8483341dd87360e8483441d183ba074245bc03b007e3c0226fc8b709be22e27ebc28d050a3f5a8e9c12b12b5472e31092109c27012c709505783be383a79ec03f01ee415a72cc04b1e7930fe07a8e5883a330fc0e88e1f03de3c3a8b6d16d1cb13a060b68e809f8f0a241468fc6a2db03e48b64131813604c28cdc289051a466c827509da13a42928e3d19b209146de3118710a3370a04a0e9060a13b128c84e50498516412282bc4a313692346468876f23e13cf6027804d1e79384e02680491c25314e145905686c7314c1b183651f913b1e774828b1d8d) (ReplayFast.packedGroup 6 0x26cc5d48b7293672e344d99187236a2e6455b832f208522a649085e3170e179c2a686a70d362dcc8fb88f72bf2219c57d83ff103e4732425c3eb11522eac38f884a975356645d44bab829a2fea454c3eb0bce22a4a489308915305345e4455b8bde22a2298c55b08320ffca558bd1295e10641ff94ab17a21d2c439887110061d4ca2e8b890bda2e94a5a8b930e3e14c491e8741252219ec55f83df17560d24aae54b588322c0c2f382bd16f652ce38a88f6a8bb0ffc20c94ab05b25172a57c3ff0e9621c43a994af258e2d22a57d1710e2a5172a55c14d057a52a61f586af22fe010c76cc8710ea643e22adc55b0cfe5174ae98ed90bee2dfe38a90d116fd3b662f78ed90bee2cc276cc715044e173c2f18b872942179c0cf93b90a9a1a4c353869b0b7a17dc5b788f722e22bdc4338ed904ea551c3db8ab5064a08f41f980ad2b9151762fb8b8a97071c8421b87d28ab717dc33f85ef17063dbc5a08b891236156c39087490d5e1b342f1935f10ce1534207881f2b322bda33fc34f07d63a5c202867f28b923ce36288f2a39b09d48e691b4900b2014aa545b38c0a36422adcb4116fe2e245c586af0a6204cc2d9855a97231c7c38e8b909edf0fc41f58b40968b0fc41f58b4497072d545c183f11edd529e88f907488131b142278504878b10241e254a588d2160aa51d1870fea219c9d8549f8a824a8aa4ac41729291dee076877b267d0cb626984d1065a00d2a4bc3ff292b068410a8b22a927105c9454bd98e422f62a48ce9710bd523e38a87d310ce21944198813291d224e0bb84a11125523e41c858d0e65522e1f593b09edf1c844254cd799ae3dbaa44d26f205d3e9e7d381b703763ae27d3cea103823df277acfa71dea404aa42c4170fbd37c639d8df0a8f351ac65e51fd8e424d7a6d1c27327251d1e1f586af0e8d35a63ea886b276134ce6d18d331b4206cc6b450ff8e161bfca3c4f6f9d5236740dc8f6e878b56f487f83c49a8b47f410847e38fc606fc6a254798e1a2a3caaa48d18092234206ad16901a909be13783229dd73e7c77581b91ba1413e77e904f05124212a39c3dd07f9133639c86930d361334a84546d9ee2079c7914f298b1e16347945469a7e23dcc0f98f0ea8cf38c40f58f708ef3022c3bc545799fa44b475a5451a7624bdc5444c218dee1c2c610800885bb12bc16e8d2a8acf00242298566a89b400c75b83651fa1359e01d80391acd3be63d38ef9227d511e14c825ea8675474ab553c5a78a2912825cec1056a50ca4a8c289051a2544147904aa86312c4a7652a98afe12c4954542d896a34aaa0ec309050a50d29f8c1e703da3c92060c0c105d200ac80a4e35809e012471a53ef92ba4a8c01a53ed8e76105419e927f087e0bdc91f923b1d824af29f4cac7071947d68fa821ea4b7025492d4801823620029aed35d0f3944de3619136a7cf36c421f53e588720e2a955c3eb0085331e21f8cc707753c8695593629a3b05ac0bb8f2099a3347466840b581de02d29f1c7010af9100e2018d24a7bf0a0c50253ddac3243029ebd2af13960f944ed53d3820e4d8a85fc07f29e541f684e875e9ecf42245494b39a17e41f41ce8f66933f2ce44cf53d1896212ac2284aab87e62aaa9e6c3e9268d4d561f483ef13752cee57f814d16752c3e9aa80952401258e0d0896295930adc01a4401823657a21e0cb7b161e2b2438a8401078109361db824ca3270e5c2a29192a78f01e47e3828d19ad4f160a68a32a2f31a843868cb522f14efe9df82bc8d471a8c285955a988333440da8c40849b0d4c1264e8b9d163cba9dfc14d13b535566aa8e3a96eb05345ba50fdabfe2832769cdbd1da606fc7f24ecf9d9e351687e8309061a351287ed0fd1a993b3e3f181b91c433b3c184830d1c413b3e713830b1f091f8e3f18ecf0616381273ac417041d374e736849d1ce9079635e82ab1ba5074e0f281d303b2073c7d841d39e32074c7b050d9893e128c86c4da9a77e3fdc0788da8a77f03d40778dc6a75f314c1479060a74f3a941848eaca713226c87553838d3e2a3c87b537784260f2c10651dd80565832261c00908a652246698d39188632c42618c98845b08b48ee44cf899e037a9b8c5110a1a38d29b5d36b2a514c6e0f58e32a47310142078adc875b127c1d645b9893e16e28c9d19325d11a8e34886a30a09418e282825312bd415e4fb814d13a14146221849d090902ce3cb87990ede47b40594f6383663b8a661d2391076053c08b8e8e98b7414462d81db20ad32768318c9d03da330a463cf63118d3bde38a8ef6a583048498d4da59b4a4b047f94919861a2462956c997029a261a009c0f30025234e07b88d2a40b549ca984ec5a55a3b128c7c199240930460b68c10a0a3063c82846b58d6a463a00fc0a3003d25ee076897a92af1acc4ab48eb8bca23aa456c5f1115948260b29388a093040c9044efd851a4122716c3fb1c593a263938efc99fb05b47444b6789622d9a265c4cb2bb9239e10188e6963f014458f4c238d62558a12ec25d18452ebe0178bae8ae701342b94b618e4233f242cc54110b12c5e15a8b16947f102c51f46b781e61ada464c05316c121e639088c88d971b2c43c4cab8e5e32aa459c39711652ece1cb8bb299531cbc6544c7b872e31ea831c1d503c2329263ecc7d20c633429b7c41308162b729b5c1db03be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d41e147b9973e2de457d8fad17391c4e38d889e8ddb0fac6b4920e8dcf05345d246db87d62aaa36cc433212d1ae61868daa8d0716342c98f588ccf3d6c857839d20e5192e7fb8f93036a371a2e9d0032aa23b9a2d9cee7200606fc6e64595a9c606dc0e18d888b0b372483f8ffa8aa730541e5921c8a6b2cac5949603165913263678552878f1c548b843bf87e20fcc55743078dce45d2174c6bb10f10aa6993931126122b2a135c1a112ea2a8211fc5b3182902b6298826b015a568411f82a905d217c42f78be485d34b242f783be85530ba415483f30bee2b6a174d2c905d226cc60542e98d9a0c1c2fb8adb181a0ba4592430797de2b3c58a82e98662460a11fc531015a56841358227047e0ba41f983f10be22ab2174c531044e09ac05695a1047e17bc5a182270be24ec443288130f8a219c40f86af16a62f9c39086cd171a586c5ea423f847e0ab61f983f1156108fe11f8b63181a2e0c605423f936617dc3668bef16aa2b3c35e87152376219c432881f1006204c5c6804717ad02b6298826b015a4b242af823f060e2d0c26486d8847f17bc11f85f705530fcc567423f9366446c2fb86af176e2b3c3a187b92c6102b6298826b082e089c11f83c7015a56443e692df03064f9a056c227082e09ac1e3961709d60f7c21782ad060e0ba41838b430d5e1b6440d83490be22d4c5da8acd015a0aa2156c42f08660f7c11384172c2e13ac2f782ac878f030c0629147005201ec77d42ad9366246c35783c7057e0fb440d94e9069217dc5f78b550cce0aa61d88d9d16c2362a11fc53104d6105c0e6818f033206740d082ad280208fc1838535006a110415484c98be20fcc566430795b60fcc2e9423f8bde068411f85f707e22d5211fc26b0342089c4d981a11236066420b9401033a528401a942103421cec1e382bf24920c1c37d870f099210e42fb8bef16aa199c11f44c98dba10fc9c991330526542c1dd8583010616521f6c6dd06510ab629883cf08660f7c13581a1031e105c0e682ad07da174c15484c916861abc35c86d9272a17c43258b9687db17bc4d9891b272a0f1e88d85f70d5e2edc5aa8acf07da1d0a156c531082e089ca5083df04d650840d0819d0332063c0e6803508820aa42c2944f0bd617bc2fb8bb716aa2f5c1e38ace8553174c1748b430d5e1d0c432881310ce207c3fa87150d9a17c45a98bb5128624fc5668973015a1bb429d892f104a1a0c477821f05520ab4af146d98d5e1d0c43387b70be222a45da96311599174e5ef8adb178a528c6054585882e089ca509179086606840ce819904d6174c2f789b307be1abc2c287130e7e219440985f7260e41645aa45858d5e257401a83cf07be063c39d92e512364e4c36e828f0cb2161474486c70d5211242c1812d0e8621a43ca81cb0bee199e5db80ad159d174e2f783df0342174c36689212612217c87991a12235174e15e8bcd29662cca2cac46923a916162e3860127ea42a48ea8c5084d7105c11382b925160fdc3aa92f90fce500437d870d091a09ac9f6833d05aa4d8c21f94dd00a21b1414c92bd231e23641dd84670dba1b6a29ac5f1128912361a2897e84d71ed41358b73077f0efc9834307abea0c1a1dfc8a90e2a0efa174c5f117cd09ae20b92f90eaa089ca50918f0e1a1c0c1a486fb07ee50043f387b525160ae413595f5060e23644af86df0a6a446405d848d1a8a084c15e80830102052c36c9169087e0ba49fd86770cce11ec2f78b6917fe0ec42ca45358d8a4d4491d874725d9123688c80bb1a8a084c04180810db210fc17493fb0bde4c1c2fb8be92b162f5a183c5eb13b247fa135c41725f21d5411394a1231e1c3c38687030df606741fb94010fce09ac2f492a3060e37c42c2426b882e4be43aa94a1231e1c0c1a4818f07ee50043da928b13b22c2c246826b057a26cc29a8bab0ba620645dc8715259d2ee62f88bf4975717b45dd426b8bde09aa5ccc5f117792d3e2f88bb884d72d3c88d826b100e4c1a5a7c5f717d512361fb93ff091a11348bd940305ee0d0c72982770cc52c2e38786fb24761a241a194cb0f0650248f594a493b353a49b1807b1a8924865a78b0b0d5e0fc45ec40f381e6533a476c14d15a5224e0a68c008fa708441078c71113a34ca3a3c4330c0a47fa369c71f0e2a2e522dac14d1779156e0a68b1a8a63156c29885b512422e5c5b983eb0da605345f346d38da617c45e48c0c8c971abc3698be7128624fc38a87d323061f1c403886710ca0a14419881f1026192c50888930e6916d62da8b9d17022de45cf86cd0d5e1c543a391708b6b27642e681cd0d9a2e645d588ed0b692f2635787150e8e1f4a476c3eb0d5e4ec43a3c867103e20cc2a945b58d5e0fac5f38943127e2f543a391830bfa1f1c40388670f5a16d4142881f11da28425d5c3eb0b9e063c5d4c40506bd2e660a68c12972f30242f88be296ff43242c78f5490971fd4481455b8a62212c2ad85ef136717dc5f6455b8ab60fac2f7891b8bee2fbca478bea909714c433f80370bee2de45c5891b291e3dbc3988b7f170e14fc65945318a62212c4d94b8d8bd221ea5b9cc0b168717c45f249b38cfe24865cb85f1170122a658985f11649212e42589d91739212e39c86af0d9a212c5c08b9f12421c544548b8d060a45c41ff840f10ce219457d87f5103e1f1436e961b1686) (ReplayFast.packedGroup 6 0x220c8f28bd7040e557c13f86fd0dfe046c5d58d31187e169c5a48b11094e384c60986df072612542f59387095e135c17190610fa24cec8ef4be98c122f1c1f1440987c602b430486010b4e015c097842708722d448cb820f26c6379c413888323ca13fc379872f08120ad424a8f0505f20214a894409815a1824300842708110f8e05686090c02169c02b812f07c610cc2109197041e209c44191e50e5e102415a8c13072612542f5850b010a50e2204c20f232e169c02b88270e5e220ca5c896687c7180405685a7025e18241f18429084e0bdc91f84091106081c0878c130bd6513c362850504462fa2204c3e3084e10a420c83ff015a182430085a708f604bc3e6820d171a1bf4397840917574abc8bf8875106620e41f58b7888131f34056840916852e368d7892e8813347417b923f2476351c9008589039a2e342f59471028e102408890fb2026087c3cb8787029e3d725c6c589039a153c2bb8b8d028200c401494bd09292e360418baa87c702b430486010b4e015c0979197041e123441386fd07c625d619e95b887c7123491d82f7247e412cadc412f8c0218240568589039a0ff41f1815728321b6c0b8812f228e557c1088b83083210a421391d112fe2dcc2538c090bd6135c5c6821f0f3a1fbc4ba85249813451c8e8854f0bd20314061807d0056097c13b88a1045a27647e3828b051a005c75f4b7396e6403a116c03b007a3afa097c60907fa0f8ca0c86010db605c4056815502ae014c0e687cd040a080c8f281af003e03a40448b151ace35ec21f8585202a04bc181822512de0cfc24d822d0bd6135c604848f186a0a2c75f8fc9037e36ba61acc35043e1e5c3cd876f03f6032c7304c35a01a38c471a8511299d30261fe8c090a0a2af68e08c64845b16240e6854f0a7a2af46a2412f8c120ff41f194190db630d43e691e5040a073405681550406055c6bd843f202a161430085891a362fec30f872f18ca394c14f862504ee31cc2f584d70d8218ec585903f1142359c58a80e902e204bc10f879b03f61d7c25390c6825f03a46cf8ab11fb240340978e31045a3f22639c53d0e4e343a61acc35197e06fc6394d7ba83235a61dd82a118c935166af8b150b0a05c45fd896f067e126c13d85b7114220343b0879b05160a1c10f8fc297f7346c578d11118c90f8e3008609015a169c02b83e3228e083409d888317ae01fc42cc72f09290f8e5fd84270852180430483e317f6109c21484190c0202b42d383fd0c1207342f584d710b21cbc247892f0f9a088c8f28207021e2aec1408af119eb2d142f88f6e95e334c46b18d47162a359c5d28cf515e22c4267ad15b18c921666a380ad0b4e0ff40e686db10b24794103944f04fe2e946b18d31162a359c2c28b11051a2bc625394cf286e2bc242cc7cd0292051c041925487c7351c05685a707fa16240e6854f235e1cbc36d8cf5040e1f342bb8b431a3a0f8c33788589a3b05d468e4bab9a8e02040b1867510b12d0e8078b431f452166809821f0f3620342db84a717550f8e6a9885907c600b40148d4490b301fc03e88590929354e019802f1a8b1254041814099eb169c106888318251b6e1f886da982746bc397953f092a020c89a4bfb8c0202b42d3805707fa18241099197041e451c41381af0de61cbc08d8bfb0bd630247828c6498130ff43608c018cde31925fdd53f01592d2e5a58f2297eb142c83244cf899e14125f4d12104b244fa5f2cf7d1d7206ec8094bd7812a209a5eacbc920012f468de94350f3a087c7fa4bc982de05cc75a4b9f9aa62e7c71c4bc58946437a3fdc7fb009e012473847fb8ebe533c3fd94d10a2239c25dec4a1094a43525ddc557212645f25dbcbb717723b541438ec8977320ec6bd81bf1e3d2ede1468f37050a20ec76547d18fa239925d5c4a521852c5658a900e904f47944b88157035d1a4668785a50d22209a5d2c04b009238525cfc1bf1c152e367188f710a221dea0b8cb8d1d5605c48074b9d894e128c86248a1809a0124724412f9c623aac8078511025e04cc4504b978aaa22825c6c17502da3bc25c1d25320192dceae18fa296c74d8c24694208cbb19741c94b61a8fa32f2588d0ab16223d5a5abc72f0dbd2d5667a8ea896a700d42a3845096973a0c0df8d7c969342b47ac839d20e12d0e0da8dd89683375c7d081b520192cb674a81b71d512ca67598f2b204620ec8198b290f112cae0dd8ea696531df497544819ee238c4804848120152c9614d825e96430a4c8b448279106125425583930d46209c2b34b159de206fc6ec4b11873a41ba585c6530dbd2bce57981b703823a6a579cf7703763aca578c5111c612b6e7d38ef48a6b14d415e4acf857a2b34963886510be1f1488995db2c362e4a566c14d16051ae68ff85531aaa10cc35c4acba0e643041878e62956338c4803830f1fb12abea0c94270b512aae1c991549543400477281bf1b9527662538760936701340248e4692ff3e5477081b31ff525d628889439c0606cc712493f8a1617aa497c149028e4c949a94921a802479248dcb5916822bb48f78b5691532c24590851b162114fe29f8580913f06e4779484d82f64e7a2c5c58b109920960a68b78903305345b847b9a3f2032a29ad2af169214d457846ed857a2bcc3768b4a8a6b483c8e7931087871c84963886510be444c3dc834d2bb2)) (q (ReplayFast.packedGroup 6 0x2ec17c823912b61a9415b8547006a32ac13f84411296122c23d940f010e1cb414086250c9e087c3cc879b0f3a1f6c3e086610d22426c28f833a8d232bcc929451f973a147c7b746618ebe117c02680491c95193e1b182df8dda4cd4412427385c20b1c0568589039a084421f80fb012653a423b82e52a0e135c27688e1269e0c0c1f182df095e0b7498c8953272618941408495088209cc32780f525fe03dc330464f8d2203e47fa8ea70c9e3fba348d03320463acc327c55509ed09ce170864f0de2087c3cc879b0f3a1df43ed87c10d22426c1398ed11f22239482246918ebe117c026905a8c9f0b8434484cf0c9d1a263449033094a408a344c4a709464092267c3370f7e1f84a1a845f009a3f7216fd04f099e0b7c81b80f525fe19860d98edc899f0c0c17082c7099e1bc410f909d0f361d7c026866126ea3e040d98ec88cc3327c0d98c6a899f0c0c17082c722a233549ba84cf0c9f3f547e28319124d133ea1a804d1fcd0f8e1728477012645541f1823b16a50f8ea74809301f60c7c9ba8b0707c50d6e29282f1894e2f1216fc0f901ee3fe2151d0332056408c7e693651d6509ce7cc8f631ffd0336213842f16a20eec10882990126212400fc2b52231003e1719419015a05540ab8053025e0b1c30086090b12073416f842f086610846a38273040647940d7801f021e0d6c04482e1001e0bc417f855705461c8c83084cf0bd6153c77c8d6b0cc2117432780cc8cc335ac84e86888c9f117484186a2899f159c32783930a090bfe978909306450a8e2ab84d50dbe0a8c2f5853d1842169437e863a8547159c31d86f50dfa1c1c348400f85c20284044810f23ca351c16380ad0b1207346af82ff10fe0bec2f586c3284a153c151872f0b4a123c3d38abb0502133c3309343001e033422e8dc4819b420c8199023094a0332007c00f21361a26066804d00923912007cd4708ba420c34480cd0732003a344d08313b23f8a330cd5f1a8e19846e09037043e1e5c3cd876f1cf2032c024830d20f919866a38661213a3fe410f87970f361dbc406933d0b6e2e7a330cde50cc2087c378879b061a203458b8b9e8cc3357c8a886a30092002c5888b9e899f0b8455084cf00921d844ec84a5216d133e6a48e01037e38ba151cd5f05c2043c6a380ad0b12073413f866f209e0a8c043849b019a013402490831c8a11763f186f085c330446f58bd4819b351c3a8875f0ec21dbc3cd8b9f17a2087c06685111a7509cea0c80ad02aa055c0a58053042234cc66b87d1099e1cbc22e82f105c2535c344822501b24e4c9ca86dd04e60e245cd86610cd6021a344cc270aae13542d0864f0bd61a24010916f0c6a160a344c39917563662327c72f00a617a432786630042418c8b7464f8d32142ca07863d2241135639788530b4a19a4010853d127d117639780791a66351c1638589039a0bfc2d2848f08ba17ac2a784d5044a0ad49c98273010d135623d8d9109aa4d0c1cc8d99043e1e6c4068b171f0e06d46dd44d59b222ca432744cfa83201e41468d911a6608446138d47015a05540ab814b00a60b1c2c481cd0d1216845a482e1223e0e4c6b584cf0606089419286f1066e1c8c28591510f7e17aca1a880d0a9e01342db8fe2899f0e4c17886df099e17ac2c186f52422113426a4bc98496021a267c393099e141403f9224969311ec03c828d1a8e0b1c2c481cd08ba17ac2a78bd716920c0c378864e969301e46a382c716922f225ebc66f0e4e1b0c7824bc9851a193c3788309175730a47c5464f9abe0a346c8864f00161a8a22ed0750d8a21fc85e845d0a092d2603c828d1b22351c16395f104fe08ac85e85eb0a9e193c594c21f0f3620346148fbf162f129c2db464fa2a22c443278c8f1d692c462db88111fa63ae43d493a08d47276481d4689851a351c16386a305e2447c34483030de2225c8a78fdf28691a2688f82c70b121a24010866f118618d494e84cf0b8217aa344c689007600e46b946a3851a351c163858920ea357c17f85a50dfa1a8c1818b170de20cdc362914f0f7e17aca1a880d0a9e013c2db902c8d470b1c36f85630d1219bc461922d1d311a26146868909ae17ac2a786a322a23f7ca0e87611fc51f466f58bc88d130a3434486a3843e1bc43ce8309026e41e2344d1511fbe533ca0e850d20f1158e13f827d005601f406f42ff8a7a17ac43f90bd0a8d0b7e1719419015a0554029812f0c02182490087cd040a080c44191e506ea331c1a1896904ee0b7c397848f0b4a19a442986f90a7a1a3434485630d4617aa16fc2e3025e02b40aa860928321f341028cc70686055c0d780a1091a080c1ba801f23ca0b7c89f89530dbe0bfc175911504c50b7e304812f015a0b8c0aa94190f9a08146638157035e02841018375003e480430086df05fe0b7c37e83e38e0e169217fc2ff0d863002171c12f058e180430480ad0b1207342d3805707c610243e882e3085e10841778213232e083c07d94e9104e06bc4418de709da1bcc37e86ff160e044408d933b23e634c488c84951b1a0c0c9ba849b16222d2459480f520be3d1a594d1db16512d2607c80f71fd92c464ba804d0096419c3788f3492eb1d44a1a875f0f0e1e6c0a7821f1e3d1f46214810512e910262d380570e5e2f5c5e342e38c12102421f841907fe0f8c05686010b4e015c23d812f17d2) (q (ReplayFast.packedGroup 6 0x12c7a440b3843e1e648f68ae30165005e0078015033a182420b94a1015a180400b842f16a2436c097821312e21c0c92480de825f003c00a86090c02005c21780ad02aa35a200bc19d0332105ca509179015a1cec0e6843f079e0fdc1e680170b4e04bc223803504760914a9f85ea89d3129c6f2844907362a82122c4f909d20912097c5a70b1204bc16e8153090340146f2839b1e610bc6406875f00963cb473e80cd1e4d054e1708d5f1a8e087c3cb879b0f0e0bc4240815317723b1a240cd470901142e29e8ca7235d0bc61788dc108920e6c41d8ee289031d7c02584499b0606fc74642dd85ba196c461412f8b4e0b846af8d470b1208ec4b88547006a2e6c37985830bd6142c9fd83250cde471c09790670d121d443c38eb910763cc2097c2e11abe351c10f87970f321e6c3c391ed025e42745dc875f009639fa097c2e11abe02ce059943705e222e2059c04d0096001c7998d791e7e235479d401785c2357c6a380ad0b1207340aa8203021e02cc7e38017025e50b48a88ff9089217ac2a785750902503c3b98e350ec22e7c80d9033061a09ba224c4d709f213a4087942d1f8e357c6a382451c6a01a43f884491b4a476c8f48aac889340c42924245888e12a48a58494825f08ec348936108921aa427c82450bd5005e7e3820305c2357c6a380ad0b120734344812f002e17ac2a7853d0b06120437987270ee616948dc903704de3fe4151ce3d061a3792137c97b1c79005e101858909ae17a45fa8017045609bca0793432af21cb2137c6891f8e0b846a38e3504e636941518ffe825f1a2410185890476420c9b0806908821ffc00b85eb0a9e16dc8128da70d6e40ca00bc5e9002d02ce101810f015a05541708d5f1a8e16240e6821f0f2e1e6c3b7812f016617ac2a78575281e54ac122942d209e0b846a384810672238c6e090a5123239e2122c23b0d224d8435484690d8d02ce101810f02aa13e427486a90d2250b40598efd1d8e054c6df40b38406043c0aa942d05c2351c0e6821f0f2e1dbc3cd8d5f016614bc024875f06723712059c203021e0554a168d47039a357ca5080b3048a126c043826f04e21b7a19cc4a7173e46546fa42458cba0912059c4d705c2073410f879d0f82357ca5093610a8e111c2d2872f04fe0c0c3788339048a238c16780b31c850916170821f0f3a1e6c98b82448d235284191823b26c2151c2238b570b4904be1708d47039a087c3cd8203015a357c2c4812f0bd6153c29e85830de61c9c2d286c706d646e48278481213a46e42c4850489032034240875e8a0b087c3cd880d0a0a193e17890dd094a43a2282d437090316dc0248b9e86d70c8c11d936117361134882412f85c2351c0e6821f0f3a1fbc101810f02aa528426b85e917ea005c11d812f0502019c043827d091e054c171cdc5058b1494a6885111cad054e1448ebd051a36b2097c2e11a8e087c3cd810f1abe04bc0a9909d0ebe0124297415385ba34ac24d91f10ebd04be170821f0f3247b43cb876f1abe04bc0a98dc1048a126c043827112c2374c471808b266109161709437009239e20a9c21f0f3247b417894370092001c7368e4311aa355a097c2dd1a56126ca1b804f0092001c7348e6f1c8223546a74017840652849b0854712be252c282940f0d821cb200ac6091a8e003c20b94a1015a18042c481cd041e0b0c108815702aa50646af87cd1b2234cc21782e119ae4f1c1128017025e054c2f5854f0a7a2ca48a88c9713b216dc005881110161ea43be801504fe2aac40d401580f21cbc2d287a70c4a00547518d5d059e091200ac0151fa509de13b8d6f036a3a7213bc1bf0366364a0a9d1790bd2257c27c8152802f105c10794191a66089405681570586005c2f5853d0b061bcc37d85a510360f7413f82c51735089617183991b31054e39d812f02a60afc18f86a882a709dc13f808500fa1cbc06f82790b4a00b437c8152825f12d4695822524d1005e0568417041e055c16194a112be50646998d911a8e16240e6836b0a0a0f743609155002e087c3cd880d025e456c171c399047308e46b081b51d2108e60df81b31b0d04be1788c291f7e3edc75080cd8aaa16da00bc3991b3246e4913400f8c1202b409782e302ae003caaf801708520cf49a74017815a0b8c0ab800f2abe50640aa8053025e180430480cd04720bbc21f84190412155c00b85eb0902008456d4481815a14f42c186f30e4e16948b78ada802f0bbc19d8c3f05c202b42c481cd09ae13ec05d8adb0e460a6c72680870936120410f879d0fde149403b803f0596193c00b8dfe8c9f04d41428f828903393419d8c3f05c2120428f8fd704e709cc01d803f1d5d147e5958f6c86772bcc5c142738ff6533c4ec8eb10aaa01da11cc0ad0c1204bc171805302ae0554007955f019a50643008273084208e427d85eb0a7a2b6c19d86c3065611a417c82bb00690cee3d391fb0cdd08e609786090c020b8c02980ad02ae0554a0c800f2abe03341398421041230fc20c83ff05c20b1c2c481cd267608e42f5854f0a7a160c37987270b4a2b6c2579343217e021c140833b043e1a443cd836309462e7425381b71f650d8e406875f0b6e01340248e4e86774cec17083630d12420c3ad87610f463f8c9498fce8473506499d8c3f0eba180417080ad02aa055c02982c7039a135c2f484ff0172) (ReplayFast.packedGroup 6 0x40d2007c0ad000a184c2df9325039a003c95a8e81299210bc21080f90ba6083c1088157271a451ca7482ef09ae007c0b9821f0f3a1fbca688f0903663ee200fc4d72992174c1468e8101f204dc00bceb7205e05bc027849f0a1a533a007c0ad000a184c2df93250b12073400b800f0832105c2138205040e557c6988c3f0222007c10f87970f0e512c1d18f5a803f479481e92691fca3cbc1ce9002801f005c05680050c2617142e1843f26d201dc00780fb1db60a6400f94dc80ef3c041114017815a001430985c50b8616fc992842f0842005caaf888307fa003c0ab82c705ca0bbc07d94e900ee3b6a09bc03b007a3a8a03bc2810c26170c0e689670606368c24a8d3100ee23849a6821f0de21e748518137213d01de79790030736407200bc0ad10de52841ef8095031e029c30985c30b7e4c940e68199196a0fdc1e79147284204ec9bb9203266e01f42cc92e50e5a18ac265822b046219d461f93af26ae40f4133821f0f3601dc11d801711c209f43af8303265e093c23f90e280ef1e6c9ab93af051e18f419a9389265e1d7c01f8076846302b430985bf0e5a1b043129203264a07341f682310ade18d428084bf187e0914137d33b26ae411c133821f0f321e6c3d1875f21b230ec123905484cf05cc0b6954e849f14342888e72848b39dc666944d155a2bb43d98b58846319240568613240616fc99288531776005a067d37123d1005e61f903d18a6434c4708f0d1cf643ac85390e702da4472002c60500090056896945702d639f2007c2130422055caaf40058c1202b4300800f082e528400a800d02ae05540028433020a436c96d813b012a4be44b4803509164552002c601001a001400b400d882e52841099197228e0fdc97c90db0e0625c2002c417294245e439d858902aa506400283f725f20bcc21f86fb23564af2002c1cd051e451c108813b284201f45a884d709f613b427f823104ce0b843548625000a003401d803f1e0d00363279061187e003410f90831ff21d7c3b9903709b209ba006c7990fb61e6c3af800d0cc1001631282e1187e230c3248653000a033c1398245043e3f5c1278fee84e7254482e8287210109163ce87ef0f321f6c033852500ee117c22189490589033e72682e1187e033c8a7821f0f3a09145de90cf20f60e6485d4245859604dc25390d6800b00ec01f8005116e18dc93e8f02819f393461f875f0f36087c1398e37205634ec8f480ce802f105c3008223087e0fdc8a382132832005a111c42f16a24b6c09d82b929b9005e20b94a122f21cec2c481cd087e0b841fb9147187e084404a886f079e508409d84d709f613b42f484ff11c24e1c00b80590c861cb4827940f016609143af879b043e09cc81b40b3809e4c5202cc6551185005e1088157294208ec9b0854706d6114200ac00f0c12105ca5091790e7618040568015002e10cc14b90db04be442c97c82b9067a0bac8c79155089a12448824017802a003c20b86010c1202b42c481cd1a8e088c21f83f7051e005ca0c8b8d1cea1cbca2791350a9e15dc041808102c619d483088fb00b2419c8a8876120023f8c1cc901a80b3418410f879d00b2037a00bc00f002a088c3008609002e02ca111c42f0532436c13189af04bd02ce20b80ad1a8e16240e6843f04460fdc14780b320c21204001c2e1043e1e5c3c3800301be13a445c40df843e1e6c06f875e800700ec01c8003029e356206fc04d00963d0a059c28f05c202b42d38d470b1207340108723164a4f0428588c3045618942f5864909ae02cc0338bb70f121e1c3ed8797043e3f5c7538fef1fea155423140b39ad60b846a380b320ce1a248de87510f1a1d9406f826d025e0b0e5dc8ea6825f037c9d3830910763c9206fcf1d10763a92059c21f0f3a02cc02cc8b900b20b2c25390b91eca0e6c86640b38f321f6c3cd875f009a012c006845f1e75005e00a800f082e02b43048155002e10fc86d8cc7288d005e0078417002a1824300801704062eec0ce94a122f21cec0e6842f079e0fdc1e680b301be04bc132d0611c9a0b846a3821f0f2e1e6c3b782650ebe0ce447190a5059239e2132c03b007200046a0933d1ad9091644d8bbd21d1037e05684d505c2351c2c481cd00424f0414d86750c6a126c2e085eb09ae037c1228fd71fde3fcc127cff528de3fc2122c21f0f2e1e743b787ef05c61f8c4a4894d0d7e254206fcd6b1c9a0b846a3875f0f36087c1398dc11ffe0e647f040b38646043c056815502ae5284391940f0166037c097cde51fce0e6480240df825e35ac087872320c20b8406f412f8c7a15d439640df9a8e073410f879b021e02b42c480df010e093c396854f06c6141484e40df8f321f6c3cd80850936099c3af86250e4e00342f584d70cc102ce01a82651736113431c9104802f105c3aa82c31a66511c147822519ad00560078417015a005421987e7002e50645c681410e06020403d9249252a0d1a00bc609002a10cc3e680ad001e105ca5090db033a151c300801722aa169492492950e5e2fea00bc609002a10cc3e680ad001e105c3f390db2942067401a8b9b09162bc200ac00f0c12105c05686010b1207346a38015002e5064a279133226a2e342d3854f0aee15e4041808102c61cbc57186751b1a354c13d80b320ce45443b0903a81672b8c10f879b101a02cc84e875f0b6e)))) (q (q (ReplayFast.packedGroup 6 0x2fec4b78c65095e01d410f87970f361eb440685fd0b6e15545618eee80eb03a4067900d1d5656ac5cb4059840a2d8ca0c8b15160212940568155040605c400880e900a616240e6872f0b4a123c4b78c65053e19dc9a188a100b2087c3cd879d101a01d4a4d85b705160a1c2aa8eba80eb49c431a940e80b32ac48068eab201215544544011a83235a421f4003800a02b43008605292a089c9bf805b0a8a10cc217842107fa0b1c008820f042609142d485a7289e53a439794fb044e351c0568589039a01641818003223e0b743278d8d02a635ac17082f10f7e0cdc03a8f1f07363fa2001c3031ad6351c17093011e0a4184327800320ce1d44a1a8787058501666b582271a8e0b842c481cd12ce158c46191c70c9e000c83387510f0e0b0c0979434802350640568157000a52541fe8421085e10cc3008605044e4dfc02d8011056a016487b82110d360cb444e832504ea529a02cc2b506060b8416381cd040630fca12832307da4bc417f800d26c601fc03e805922d200cc23884952676193c059904f286a1d7ca068ff88023089c2179419015a055c002949507fa1084a50843300b600443e990f704221a4c35384d109a6227417d803519ae094c1c48224847308e46cc4011a83200140568227084252849c1949507fa0b1c217843307be1804302937f00b61ce42e68589039a175c10182710dbe484416280111abe2ddc1518265049e4864568891a84cb30fc17082c7043e1e5c3cd87ad04ca0214140847108f200cc361862f1c9a11743af88e30bfa06fc6ff4265a1f609f4132424f987e0b841638fc7229e093c042847108f200cc361862f05c5093e87d827d049d0a8ea0c8d5f040630fc002819f05c202b40ab94a1058e15140e68ec3226e19bc827864f01661d7c3cd821f1ff20a8ca1a40118406043c61f941905c202b40aa81cd29f6258499d801100ea0bac140845d0d1238cc2b98fda85d7254c6f24011840630fca0c82e1015a05540e6831905020bac22e821f05e614bc3cb80110ede501c99e905c85d74cec1754319a676043c61f82e12942073404389530936122c8e3824f186e08ac17942c585ca0bd435442718866089c3028203187e00142eb819f085e1804a0c82e1015a05540ab842129424e0ca4a83fd058e4dfc02d85450e7207343978a5f0b4a30dca7d848f04560adc162810f1ad6021c140827104960bcc344908305d61d6c7568fcb1ffa1e8c97042f39ad6117410f82592136426425290a085d730fc170868905c70b2418c8aea8593420c93942c5987e0b8416381cd05de0bd499d914b0d520dac58586fb1b1a193c12c821f04e7093c80f42598f321e6c3d1875f009a01244d98e3f25c237f2127d08324e63fe2122c6f30df216a211dcddb113e3e92002c227000908c678690ed0aaa43820c5c5a700ae1cbc9ca8970801b0ad417f82fa800b00340078005015a182c0c58edf256a50645c68423041e08342d386fd0e5e451ca7491030d0e0c8480b418b801a4c1400280ad001a3054007860b0b120734219842f084253241708fa90ba6083cb0b821102ae451c04994e908ee442c17282ef090e14a458684e70cda368c1f185a30b421254220818b18fa472a0c5cc15012619b41818487267653a427384d70316451c163828d0dea1cb49ba8625046203d481c9027185a13da118c6f1099e40e42529026801b003489a80ad289e4fd4a0c800510ba169c8eb8c12801b02b4002823b001e47fc9e984e72982182c22b8231082e0032118c23127a50036a50809521b61f9c00692f9227600d4101915509220b5436f423b8842003c00280ad0c16528411d9419171a513c08d91970b4e1bcc39791d71aa600d211dc421015a5284007860b047610bc21980051b5616cc7d4828d048a4a9c12782c707ee479444182591b5209cc080820322ae169a139d21d039a4d846aa8089061a1ee212cc8830a522c3412c8827035e1cbc0ab95ae84b31b14051887f04b211d2127c0ad000a003c3058245047610cc21785b31f521084a5083df07fa1cec1e783cd033a32d412785a70406377435c8005001e12e490e851707323b4c695805922fa09cc1d882bd0d9a4782139caef0be22bb2127c0ad294212aca078213020219b4043852d1b461254ab293191bb90916056800f04760014219842f0c163ea421094a10de61be42d485a502ae09141fb8883035e0284051824f255221fc586829b1bb9093e37a872d049e3a62122c3fd033a0f3c21980ad001e08ec37c860b0de6169437b86f5000a1084122857f0e4e1e9c22384e509e21aa4127d1f31bb90916056872d1bba1be437985a90406055c2d286fb0dee1bd431a82dd0c5a0daa11dd3d329820fdc118d55f1106055c30585290b4e102424a4223a03a06d46f140179be606d481c400f800a02b430985bf264a003c8ff8433001e02b400286130b7e4c946d591ff085e10842d9921d051a005c16381371bc230540e68157271a080c12780d11aa9005e05686130b7e4c9460a85b3243a005c101813787363a2a00bd32523fe0ff46d585b3051a52846a38de1182a02b42c481cd0426480c99b8599265a1cb400b926f02e6087c24f850d26b9005e6a38897207a005c31988f0801f02b400286130b7e4c94007813708664ad209bc6130b8617143c98077885252844b4401f849e359200bd003002e) (ReplayFast.packedGroup 6 0x33922cac5e30bca51822b1c56318720a2466c452f8ff214ba2b7c56f0ce6332a2c2c0090946129469a458398f252322c0c00908a622222bcc3eb17224a445d041c38386332a09cc555027115ce6248c4d036631122b7c17702ea32e22b1cc3919d5156e34f86230c4206942a445358e161bfc2d480090096318c649855515050d8ea2f8009007e02f41b187610ee634d499e8c5e8a5f332c0b58c848a4b01340258c868a3f002401f851f0ff634d228fc009007e01a43ff91e30aaa16ec63a41c3987a070c68b41bba8f251ac64d81bb18cd1416a3e8b61185606f464d45018242226227fc37f087d13e6012806d028513b626a8a8089d337ec0e28d4289cf033c5148ab1061e380c0df8d4a89cb06ac9b9915889b301c4037941689ab053452b44cf850e0a2c82044018d3a1a9434a8400897f06d46de448792ba1602240c083010219d223fc47f07360e646bc8f11036a3c7223fc463073a36e47ed81b51f0911e62ca94de88eb48ec17b923f22f6098a239c8af0762233a231cf251afe06d478a42c3809e012c16190b288bb516c6158cbd038a319a17dc3f107e628720f7cde505f607640f74457918619bc05f8647005a54f21ddc083010a0eea227c9431c61038e071959b01c111366d98a50889319643374441884207449e283a306620c620dbc4410a3e06dc0e08e9288833fac76b81b31f19108e08d889888132d0c7bc81c3036e364a1f1d24f27890f3e04189368747287c0a68a2e86d7412c147433994aa2884846432d881e4f1218cc2bd029a2982020c001148629440208a6085ff44240ce803485f711247984265861a0c2413242f396a203120b8c17112fd0bc6a0c944f264a0524041822a84eb09d47a58f53073a41b2175ceef1bae06fc80642e38a7a091495d85a6801b5094006427784ee325a16fc8ed0662156a165cd97244d0b265678534858b156c57b42c39d0e06cc78b42a39ad648c48108cc2844b0894557427da53e06ba13acf4b07360e6479c427384e6070c0db8d7484e735dc0de8f0e846b08d4ad44271a38a43020eec1dd1e823d3a137c42f087647fa133c53d0b4e09142d495530af909963f18e2a84b342bc7cd81bd1b99093e2108ede846703d437841538b0a540c0a9422b8a8a169c2d4872f108d089629e892e82e32cb40e0952082a72d547fd412f8a22370a068c42128e5033e6db8ecd037e3f62059c5a710b216a203ac73b2b6900566428cb907363302008ccfd0029000e34f84cc800302b4002937f00b6151439c8227292a0004892915f0d261a6c34f944f0022000c03a85c30b8a01dc05991ff20ea1084a50854d04a6092c33b8ddc8167089c05680050e724dfca4a8001224a1a4c34d869f00b6457ca2780110a8a000c03a85c329d2519426682130a9a01f4210832b0cee493203ac61300b316a4ab385a68007001439c80ad26fe089ca4a8001224a1a4c34d869f00b6457ca27801103364ee40298155040608142a6822b0006170c305938d2a9233c44b4805920ea043c5e44059815a449434d873926fe089ca4a86930d3e016c8af944f00220b1c0cd818f039a13345b1807d16a20bbc02c86250e5a19dc3428d8d283e01d499d8c3f0166087c8728258816730fc810827280b30b1c056915f289e063c0e6805900eb099c031935900ea3ac46fd80d11d5901d60b7900280b302b48af944f267630fc0c785cd0b1207341378c3f204238d47e391bd1046033c2fe401187fa530c8ff4003800a02b400080530a9a457c102820300b6513c892869f0d361a9ca4a822726fe1ce40e6861328624f4c8ff8747243a35ac21783fd1b56039c19485b305c20b1c83a8557051a08cc129824b08ba1cb4164940f093619dc8144001800a02b402d85450c0200042d485a70e5e000ca2781490106211a001c0ad000a016c9bf82270c02181400085450b521bfc39785a729f60044001807500b210a47a64059844e18043028003000202b4002937f00b6169ca7d85890a8a16a437f872f002201d43e685d708f6525439c82f72476016488f80b3040e28a482583f115d502ce10992c507fe0fc416f4075815a00142d385450b521cbca4a85890db6016421c84291f52084c5fd80ff067e254c632405996022c540b88d6b0f9a351c6b18059040e10fc63284af24a1016625281cd04262e942138585051a04d43b085551d55004639c81cd29d2083410985d7289e4d8ca1084190852109c03e80e511860b1c13e91c700221b7c22740119c26193c170933b01be3fe426c94348003000c00280ad0c021814113937f00b61ce40e6805302ae50649c1801121ee0cec3e686930d4e1a6c26884d3113a1334a61928f006a01fc072834516a2094c117823308e60b8485f872d20c22f94327940f043e39343cb879b0f3a1dbc3af82cb0076000470393411dfd004600280ad00a650640aa80030c021814113937f040a2d8c008848d198e0d0c55e822700a602b40aa820526fe2d8c6638969033e055ca4a854500b24ecc5bb8ec3097a1cbc89b866e80b3014c0568155044e08149bf8b63198e25a4a0c84af18c900461138605015a00149bf8601000608145b1941900a64e0c0aa949500b6151439c85cd0db6004421c858500b253ec9d9872f17f60cfc87d8c6480b302b40aa8203040a2d8ca0c817100222c5407480530b12073458084a500b2)) (q (ReplayFast.packedGroup 6 0x1c34690838b077d02d699c810f0c46188408d8035011216140c19525229a334c4ac854f05020d8a042c5670b0a1bfc385870d0dee55542f591d90a9e34f4658913d1931005629780610b0a002401f86a10c3a1a3c30f86230c42498433794632282149431987510ede005408d9339006a02240f78cd2802b187c30e866f0d421a3c31191410c66149403085050191003e0058567000a1a7c3858c2108ba17ac2f0855b001e4764042905308720052042c45d0a5e00246908cd31a72310c67c8c9905a2136c0ed80b4801f159c386925f161e10e41c6400b800a003ca14800b18e2006ca0c85e90126021421c88c8810b006c04994190e1a18743118085071602dc130807d018902dea0c870d071615bc05e8c710a9e04640bc8585001200fc229861f0c46188405b825723b212f413d84991a7a517c31985890ec1021608c86ff0e161a84347861f0c42518c17c80c500fe12542d295fa8017003ca1480050b0a002401f86ff0e161a8438687050c3a1a3c30f86230dee018429785a9010a031c33791e708720e2c8a085250c661d4400587870bd205240a38083022248cc6468cd3298a3262063c005001e50a404286a10d1e0be4a3191d9193251fc68240858e161bfc2d4870d0dee555435083db0c3e18848a38d29041a12646468a25131e2a3452c83f3032a328a007c0050dfe1c2c386861d0c461bdc610800f29ca06ecaaa85eb09ae021419791e7072210e4634862e810b53942c2800908a61c3437b80bd018e0e348ec8d8d0109031e05e94e50b0a002494b91d9018e021669e8cd318fe056c658400f8b0600142c286a10e1a1874347861f0c460184068800f065e19bc8f3879307220b1c21c8c6922821684095862e801f1c2c37f800501a216a404a80610b0630842c28009007e114c38687050c3a187c31186f723b2003c1c68d8d01a6098c1c480850a4a48cc3af945518fe34b43cd821f0382322a069c00908a61c341c686f71b1a018401f86ff0d421c1430f884900fe48cc6908cd318fe51240e08d2c801f001406891d9012a01842c18585001200fc386861d0c3e188c06983910ba6109c97c940b0a4a031c3af879b001e06ac0e6821f20d1003e2c180610a4a1614004803f018e1d7c3cd85e529d2003c4da821f18fe070490240d38d4250bc069412b99a6070463f40d396a22122068c0050dfe1c2c386861f0c4206ec09584771a5216a410684990b810056386839118d226ec0a689cc800b187430f8005002a03446388ccf2832153c2f1838501a64ce407481390cde50242c48159275648320f7cd39267a31820acc56f0b0a002401f8d3d18c201243b04139a67203a41c28ccf0ade1614004803f0ac647641fa8cd30356073410f879b0ebe012463040d38866034a06fc009007e1d840268ce881a71a8400d869f014a50641c2856f18e2153c2c28009007e114c382868f017a158c21091d919a64b540e680d901a6087c3cd875f0f3e013c46e8bd304f24f22068c015000a1614004803f0d2e1a8430f862300c214bc217842123b210cc06893390652471c13f8cd31c3a037a068c37b0985005600285670dfe1a7c385861f0c421bdc61085eb21fe178400a91a5276612540419126802b10cc217842123b2005404d86970d42187c3119229248e01f464040158e161bfc2d480610b0630842c28009007e114c34b86a10c3e188c31083290932471c13f944928aa26d40f780de801f18748344005800a50a421986ff0e16187c310800f18e2006ca0c85e9012610841fd8211018a504403f84950b49003e21091d9041e4d6c350870d07ba083c34b8c5b06522ba49e2400b8e161bfc2d4852f0e1a1bdcaaa8585001200fc30f862129d217ac1068c5b0a9e1264a248c8d0ec229dc9b68c5e800b10cc61086ff0e161c3437b842f001e5394aaa85eb09ae476400593d9071e00549ad80052882221a00ad3d90ac61c341c780bd0b061614004803f0ebe1e6c9ad81cd000a087c2c0400b8842539430e86230422002c3158cff01020562005c0bd0d421c341c7856301a20b1c00a8049001615cc62a8c45189e16ac62440158b061614004803f00d21d7c3f8879b002a08842c040158012114c44785730a220d6a007c42f088204e426b85e50c3a188c04a8cff0ac61c341c780bd0b0a187c33784210592451c1fb81ab039a003c00a862500963262164c70b0dfe16a42c18c210b0a187430f86210426126429a8c8d115a147c5f0893917c504e6217861d0c46110404a8cff0ac61c341c786ef0222063c38586ff0b5202f42c18c2107be1614004803f08a61a5c350861f0c4253a42f59363151e156c03f807d0932505ca249455191a10843ad89b5065231fc3be82c90786101c09c87c688831c2c37f8c210d2e1a8438686f72aaa04ac8e985eb0842476423b80b9232e0f74194844119f118ce682828719d118be30e861f138e27245b689ca816f497c12b9465010e02dc4ad4625801200fc8df816d0c4918ae00484530dfe1c2c382861d0c461bdc5fb8f5e8c4b05cc636415b8aaa056a2c0c70d071e30842c0943c859b0b3467045bb801200fc68b8ca30b7630cc66e8cef19ca1294167804d1989174e00484530d1e188c14c880e817b02f466480f9196d1706646898e8193002401f875b136a47b46648c9b019230aa2ddccbd02ea345a2d0ccdd124e) (q (ReplayFast.packedGroup 6 0x27f209ac41122fd035615e89e913f6154450140a98bd61ce409a8153015250ac06a85d50bae46940c68a2905860a840029541031a28a4a158397059a1b3415386af065a0e8c1f982a910ce207c120832f087e0b6c04d81a71e7a0a8c22c42db800a47741cb9425064644e459086592ae50b0e002910d03461374a0080350e62195c22842a7a516443c19690bf067a48a4006418da6c6508488790be81ab2b1c9f487cd195a0e4421c94e901a608f40db82cd279e035406183a306624f1206ad10f05aa2cec52e8a9d14da0fac32640a9826a054c2f583df085e10cc1fa83fb01520a9c8d2818d07920014a1095410bd60e5c39c82c301aa026c2de95d70e6219649c982a5082245fc43885fb0bf21f3c8b98b8081ab582c06a42c386c645fc438875327610a9e8ee85eb0e720b3436683a30552219c40f8957278a463400283a32a820e5c2de95d7071e0a8e3988659047a4e4c15282db06710356002942501aa0c8c09382370caa57a209cc8410ea60aa2054c2e1158e02a4110935b1ad609dc6c88cd700f234cc6a381e1094e0a340f68f751b0a301c26d89310bf6533a054c38f047a337c1cb82cd0d5e1b341d182a910ce1edc40f82a70152090437093c50666030c13b84a702721784aaa86a70d361cc432c8324827309dc1708935027235ac1619437054503561c78cdf021e0c8c04382370cd6423a061d4e901860314191802b01a9054e1ae85eb0e720ffc213842908420b8448b8315071a4fa4a159541083a46942de85d70606104c0c6809b1ad6351c6b18153021e0a3439194d51c32126ca1a9243237a1f2c1da83f3029a1b4c9af42f589d238c2150c1f303c23c8c73e81c51aed04d609a82f5054217ac1e4845590c210c2209d3632842230c85f86dd1d810a862f585d70baa0b34366841316c60a84172c32f10c21e3a150ca29059a10fc6b183ab05422d441dd925105ca21848b8886510261cd4220c40514c50b96166910d0346500423a8035164a114432982ef2452251c198917d05c9104e1ff917f10ea21cc40f87c501d21ac450884078a360efa1e4c2bd0787053401b42f587860f7c20882f487870f7c16688610e821abc4338865103e1f1450883bf0bee146c53443bf949629d4b0d8a80875f28c451d804714710dee438875328a10d8e209835a85eb0bd428e435b8bf617e458942f590c24d7a179c5fb17cd0bbe51285f714450b964548a3b146a154452242cd857a2a44544855114e104d62f581350f9a311ca7480d306321b3443091710f1e217c19790f30e960ffc196843f05aa0bca164c8c3099901060f787152bf2010209ac42f0866108409a427983c251a209ac5eb195a0ff416382e1026a034c6b582771b22335c03c8d471a66129c146840d03da0784a1a8f751b0a301c26d8930826b0ff416382e107be0c64366886128a21abc9af878f10ce1fd440f84df142203e409a85e10d360cb418192f126b609dc66b84a708e60a34a1a413586321b34430878f0d5e0f7ca288867103e284407c87f509be0b8437c893502720b0c13c935b04ee335c253828d026a0a8e79482a284f30c6443083df26be0ff413c800d247109e61fe82f505de0b9422b83ed2471088611081ed03c207d470f422184424c6c7b9422183aa077c71341ef94c62a2c5078a448387547c7a241c1932e263c4c485511319060e38f935e82b3056499a874b030628520ddc5fb0bf227ba0c1c87102b71d4c8b893a90e3e27020acc6cd0dae27d209cc4af0b0d04ae099887881d3299c1828a7081a753a40698c5a81bf21c43a9930881a7057cabb816081a316fc28540618bd20182064c681120d031e0ea93f0817b0d3c1e440b787ee4fb205ac3510a9502969b08210810b12842ef40618d822ec200dd3011221005635e888a800b27cc302800500a2015c38586ff075e13640298601191a1dd44a2401388560f52007c10d096e06b2002c6050c020012005c1fd25a9001630480048013055c05640058b0a1c34002800b001e018463894190bc602140098b1f01d2029405a80b700262c7c00d808928321c3430e8623001215bc1c592e7002900262c28013163e03a4004803f252e517c8ec8cd31a7a516491740b5a832070c05a8439017902d6386861d0c460e2c97380b4817b31c42a794190232205c94b84e5015a47642c48cd328b205d406f4013a8321c3400980b7a0a64f92009c50518e2153ca0c870d0c3a188c05b856f071656149738012816f1a8438683db0a0a518c94b85bb23b233e41669346810b006c04485850c3a187c930866f28c615bc0428b1f014a005405ad47b19a502960048453197a344c6198d0b0efe3162042d26128c6187c30e925f0cde31c42a7801b0d3e1a8428280a5106a004e31980091a72004c6214061801e002c2b380050d3e1c2c3118621184211742c185eb0bc22c7c09080350112476400accd31a72234c630400f8016159c00484530dfe1c2c30e861f0c4214bc2d4800f010a4ce424c8c8d002a278c4f78a0117a64db422a845b18be215c62e40158c42187c38586ff0b52003c002800b002a021424c8c8d0a5e01842c2870d0386476405a9053087230bc1c593ab099e513c2a780de816b188430f870b0dfe16a499c84990012114c25e8c8d0c46046c01a80890a5e01842c2803f0c3a02d405b908f1cb2334c3b981ee816f) (ReplayFast.packedGroup 6 0x1d7c3cb821f22a503a696983fb1c5a0cf407483ff05aa006c04d9193227100461cb8545158e0b2c04c85e105424ba4a748e2d056a0cf434d8427046e0c9a006c5eb0a8a02a4433885f106643cc8bf83ff054200341fe942118c900368ee83030b12193c16382b5067a0b346b5800d1a8e026c0d3811102420044122818b118e25d4632842f1b190b36a749363064601f42b242a1859602642f094e9067a1a6c978422b818a030c2f583d10d5e068c0d2841525921b340548867103e0904070822a848356645cd93c284574b2405488650f8a219c40f88330fea07be1df8139899229bc8c38a2a818b03140f7832d05b103162f583d101be02a4432885f0f8a43cc8bf83ff15ca441c1f882db07ee2d8c20382ea818717ac05680c50272030c0adc4110d9a57e416f86eb28761b4a061c3d1082a038406181598822379209cc0d526de57e4a5486d281ab037c22a40c581aa0c0c0238f67027217dc593814d1501030e06294f900fa030a074d17f01d221c43a98579261104e67b380a910ca1f142fb83be808f17ac96483d101c2011c05440e1882a4b241fb8b63016d035606a81ef065a4f1438a88f701d1035606a80df87ea0d44022838d0532109c371928128021a5440740d5817e45fc4be871522e22194401840f075d02fe4388753015321848b8409981320b2a023c8651006219c3fa82ef05ca2a045258a75008e29da03ac34b02660fc417440418bd601d406f804101aa17ac36680a9017e0382054c6af02b2056c05440df98e215142d485a70e5e12bc33a822b01024e12063d46d03aa076c789404180ea17ac39c80ad00820f1405f80c7270a55648878005270a020404186750236069c04d95592a4a55042008c710542001404080830cea037c21f832f1b621b74af486ab027210448c0851c82730b341d1824107e604e206fc1a701360ffc06f92050a3a0b7e1f586d32bf1037e16683a301d245fc1f980de85430f7c2108433070a0fb439486ab05be1472063c0ad00822b1c056851d015a31c415080c707fe1b343a588710f9e17e42fd88f517010dee1f586d285430014366837b072e1ce4150870129a60e0caac910f05de0fcc5a081c10e2a19e49af832f07fe10fa150c6cd06f617841f1844905de0fcc5a081c10cf20cbc21f837f0541112691f833d0d5e0cbc196918087c71b341ff84290e9648fc43882ef0ea64ca21bdcc710842031c1bd82cc818f51a406385f90bf6078469b8bb486f70fec35786cd07be0bbc15488670fea207c37081c109aa0b962fb918714d10a8635783970bc2555434986a70d364bbc85f844924460c9c16f40bf800a0e5c39c83f507a20d4448282a10baa4e142eb87112ab21cc4318865112d501066388149028e513ca1f8083010201ec01780290cea19c405f86932446316c16686cd07a20f8c02082e5087d01061ff842900821d2c97986db06f50f8e35383df084210cc1bd83ed08ed0f46623842119590f369888a72878b243c88790bf2ab216521e0c0c728d2076c78a42c9a8d2076c0f0846280eb17ac03a84eb079a0b241e093be866734fc8bf42c989d6000463d866f221e230c0628545066650ac1648675033e066c257915523323b0a199cd6b18f619bc88788c30a8a07341ef8421085e10cc7d482e107a2063c1f1820308260c8c19982bd159a0f1401b43338d5e4ec4433886510be207c40990f314220ccc1204413852a08da199d17f127657c42908aa30e2a099419987350f420b14a1b8511073238aa1f1c5a90b4e1c0c66f895287a343dc107869309a2134c0ab94ee879b17ac275853101aa0f0636680e181c20d8e436815282b717dcab189e2815302a44f7415982b62102070cd3f0d5e054c433881f2ac6415a054c9f713da15444ef407581c20b7405485eb01c201d42a28363058611ec2eb841307fe11cc1e8841508ba2c2c4b5862d25d205621b1cc4705b901d605480e1084210cc03a82dda55a17ec82b4075800a17ac2a283f5195a175c1e6845d058611ec16e83630ca64ba4316807486c7230ca5f840302b10b0e2d285a70e5e120489340e1800a17ac05485450e720b0c23980e12856104c164836301060ee4ab495590cea0c541c681210c62455432995e886c7449c2d485a70cae230c4a942c9800a0e5c2a28ac70f9a178497482c881c311cc1ef83f507f610bc21980e12a820f8c1a491550b7a0b7404d832306c60af438a83c111ee2b321b1c6af05bf4ec4433885f103e43cc12084770bf60d8c16f86d288ef0cb48bf43e3872e337c1c7845d25d218c433a949d0106499a070c005072e151439c8ac70bc2337c1c7955525d21a4c353869b12da230c19294c301c201e41108ecf07c511ce21384290842245c1c693e9285610741aa9155034e0b7425780a1013619d43298326858717ac16183c888271514623910d034650042eb841288bb1cb4974866e8587115416142f583c207d417a445b8f9a115ea7482208587218435782c322e1104e01a8451095e2e6c1dad251222210fa1b1c6cd0e8628fc42f90f30bf62fe457b43399716146c5be42c390ce219440f87c510260b0c50842db8d5e2184154886710ca207c3e28813142210c4161c1c1077e146c82c8a48838329cc28d8a80815302a40e080d5054f054c151c85f21e604d2150cc470baa175c161418d8ea6054e8b8871f0e2a))))) (q (q (q (ReplayFast.packedGroup 6 0xb0400680d100024a9435785e3015a0a9438a917110ce219440f8813060e0e0e5ba8b310e2a45c4433881f18450c1e29e8397082e4a0446683f504fa1a54353927708a2122ca3b8bcb17d6248c60b419f8e2a45c442f90f3033e2192152c0010d5e2f3c5f784c1054a2e9c18383eb29210a9620b92c92502233459a82a5183e103c41b42c1801a034400080ad07060b0417583a30be216d21d1c5f116dd0bae38a917110ca204c433881f0d5e105c46683f524ee2d3a160c71522e2219c3fa80010b12153c16f836f009a053438a917110be43cc433881f00020e5c90f813f0a7a4a943578b790e5e1694248848f0d9a17c48bf83ff081e2bdc36e896f2b320b0401a404d8e2a45c4432881310ce207c35787c7100e1b2cac38735009a0a1429182ea87070e0c5cc427d882e52141fa819d04f90e0e00086af05be0c1c42f881506f60654a1186e90e890dee2f88b8a860f4ec494883f307d62eb48878ac085bf13143578417290a4a040c782a50d9a0b7c374830685bf1314357917112e64afc43340d181a200342f182df06c72a54193c5fb17d90b7e06885f5059b17c453f40d1801a03442f182cd141a1c542188990859b17d42f8898a81a300342f182df064e0d8c54b8c030bc62a5c38a917110be43cc8bf83ff10ce1fd453580d1059a461c11292f9144d0d8e00682df064e178c19686af0d9a0d8c5d383eb147e102c9d886eb24290d8e21884110e421c748bf8b6b183621d496488cd221e1eec87843278bc60c9c54b871522e2219442f881321e645fc1ff8c03059a0ce682c8a4e864f178c193832d8e2a10c2193c5f918190b7e00685e305be17d417785f114ca17c406882f18be21352068c71522e2217c879917f07fe178c166822505e20afc92483dd086603440d4809b06460fb4134880714f9034608d812101a10bc638a88f7146d089637d8703044a487a177c5f115010bae0bb89d885bf17d416f871522e2217c879917f0bde1c548b8886510260bac2028a5885d70ffc16682e9a0b22932172c33108f10b7e2f78a92859b4a941fa84e50fbd09ee538919f14a10106002873b09ba4912006c5eb001a010413d89e9059a13ac9df42cd932a27ec931885f21e62fe40cd89b725924efa13dc041001a17ac13d9495059a0bc463d815310ca217c879917f05420b6e38a819e859b5254096815310ca217c40190f322fe0a84141954b054f05344e942a1880a277213dc00d18e2010436686af0bd609ec2a285a90e5e0564208836282b3265c4c981530e2a45dc0ac886484f704b41538997131e263440281528083010415e83c30bd509060a68b92833731c40a48147289e01ec01480dd18b503a615e812d151229c4961926310ca200caa58a9105e20c6447b85ac8083003463885eb008213ac00080ad18f6169c63880af10ca217c879917f07fe083c9c295250106020407480778e2a01da074c3ff092a00cc13d8405067222e2020c041001a31c42f5819b0a8a0bc42d485a70e5e11ec1508241023603a49c242a184561c548b8886710ca217c41990f3107245fc537807711ee2902115ca8b043a0c1496484408337010400685eb0456066a120cc5b26b60b242108f1b1efa404c0de92b8845731c411583d118b64d6c16483ff08420b7c93d422b98e2046c9c2944f01d301ec0748e1c833704b42f5819b01be513a074c09b2721037e07492c9043a1c548b8885f01be43cc607421d951625f4182419b825a0f44074c0af01aa3d9c06fc8651006552c2fb8a7481ab2a4c2fb8a80815f4ec41bd9170801b010400680af01aa037c9df40d5801a02bc1cb85eb0082035406f80e90e2a054c432885f21e645fc4c192e900ed03a606f819b01ab054c42f90f301be4f6c4ee40af801a17ac0578ce7277d02be2f58041001a1abc36680d50e2a03a40e684eb02a6219c432885f0fea1fdc40f90f322fe0ccc0cd819f0e5e4ecc82b847b0a3613048da84e10a2a44bc05782c705a24d9c1fe8d10833f01dc8bf419b8506062e2fb905681d303a422a92ac81d303a438a86af0bd60f440d181a50d9a054c433886510be207c879917f07fe100c120843102b3580c4c940e98e2a054c432881301d210c44c740e98bf22614b13898c81ab2184afc8405086227742758996801b17ac00683c880eb00045448a7114a2113403a40c3884e108410e8bb28023077c227400d8bd60104061800d09d6000463d80110832006c9dd8de50133319436683df2762219c432885f0fea43cc9ed86d300ee2b0489491871715006e19e83fb1c5a44e400d40118bd631ec00893bb018a3794551893b18f61c541f9932710ca217c8798077a7b6580c5bc40118bd600440cd819f0bae151439c92d307f63b149d18c371d86122c36f8099256e01dc21f83ab01aa24ec38a91712692219206ad17f10e21d4c2bc93b081330fec213921b018900462a2809907f62b6a006c5eb0186151400680d5031608ac07491dd067a0044166815880230044062422b8542108456d418b883a04e49b78de529d2140470e413988ae0b2a06ac0d5001903a6a108159018b10846324011a9d24d8c03d91271c39003606185eb018a08ac357800d0022175c07483a328420fcc993886710be1fd4419881f21e645fc1ff8c651ad6162432785cd085e10cc1708d470272462c8c94139918e04e42fe88210f5a) (ReplayFast.packedGroup 6 0x1cbc20c95990422083c06c80090a8e2e6c2d240778396151c486869509963c1427e402f801a02b42f285e9003622fc0178a95152e2a148688a8c805f00bc03ac5f9181500be45f8430803717d42f885ef14ed003600d800d08a600bc03a93bf02a6219c42f87f521e60ccc481905680eb003401794fb0bd6006c03b93b30b4e1cbc2758c71077a17ac03a83d10346495c17f8861006e10c40ac4077805e17ac00d8077164609ac20d83df135a46844388753044901de006801b005e0ef42f5845300ea01dc43387f5006e0ac44f1890313dd01de39e8153258501d635786bb13d100be00d802f0bc60bac87e404d829a27aa023c04d16f101162028d24805f00342f1801b005e114c6939485008900be006801b008e15dc2f18453082e00bc022c07513ca282c4e293a9008a219a03ac5f113ee27d438a9171086e26fa023c5e30036349a017c3f5005d011642589f0805f06649458045122e072c490829902b5008603d80dc803700bc2f5800d008e008405694fb0b4e31c48aa800118f6052400d871500ea219442f90f305b60f0a03ad171044a47dc1f58b7a803700040618c7b057a02bc42f90f322fe24ec00d93bb01310086023800d005e53ec2f5802100ea2ddc8aa92e9063202bc432885f21e645fc03b844080eb0034017802108a6035438a807910ce21943fa880300ea17dc28e890314d101e68b891f714e1011e01785eb09d600bc2f580470baa0f4203aca750ab229da023c047001a00bca7d85eb27661cbc2d38519004201e41e881a30586449c92b807b05fe4d8c430807522e21abc062886710ca4be43fa8833103e1f140f74047801a0084017807905be218403a91710d9a02fc02388650e9622c45728a47043901e6a7d8c7100f2169c09685eb01be03a2017c021001a178c01780cf08a605c40e481c3036f0af40db8ba68393000422981c9029a229438a91710be2219c416922b07462e1447b92fb15ed072615e837b036f0faca4893b082e305c40db81c387061b9a0dbc2bd15c205f48d18ba682e3459c0b885f1029a2dbc38a873d10ce1fd48778ab482e3459c15e817d055246240b8417d87d60fcc56041718d9a17c489490ef15a5033e06783eb14c60bc452d40cf82e2217c879831922fe11041788c02805f00342ba85770bc6008401780cf000202b41a8951f25160fe41c88199033a081412882e30069033e0be80cf01c20fc45288a5315ca0b620b8d3090799033e070817d036e217c87980cf02e229c452882bd14861c6c47b417181c20fdc9bd917f07fe03442f892f922162d8c246915524ba1e9c51b86c319e6139a067c0e102e2033a070c3f701c246ca0b8c3ff221603840b880aa836f4ec413d417d86a24a2c1fc8427071900be00685e30042114c017817d00020bea0bec00122ce0aa4432881302fa0ce454b417d8552219c3fa80010be2288c8778a6482e3033c2f780d0819f45fcade8a42805f00342bb85e30042033c01783f505fe105c0cc90db008a0edc0e5815b88d20982067c0cf119a00bca10835107ea052463240cf86a2033c1ef95c5122e4b242138a2901a20fcc2f78a24819f00bc1fa92c905fe508402285570872109c0678d63145222b41848a368293337c87d413983e62d2a069c2f5145101e60a3814900620a8a017c3f503861f32010c00d02fa09cc01085eb0792056c010c1cd0a9e178c2ba80210bea0d8a010c1cd035600bc2c480790272088422d802129d210bc2198d5f278e09dc11f8d3305c2351c4ec85f50816249203cc421084e10a419d8171036e0b8407c828d15b6008418a8cf500f100be0e681ab005e327421080d30f9901e61598b73045a01244ec402f800a07340698277047e1f3416584a707be1084217843300424ec41648d3305c2335c6a3807910d205840f681e10f2a00bc9ce81c91d1e3da448e82cf06ca249c11c4273839a15dc63885eb29f60b0462d819b0b4e112ca748ac7059210842138409018e49041f983eb04e6163c55b42c1aa824e14151c08308e105f600683bd0546178c1e882c1006e17542f194fb039a0cb42d3912702fa0bfc22a432d85be115217fc3f5122d0b7e00294fb07ea0d4496484dd0e620e441c687d90aae109c96b866485830734638819b2a4a4e141fa8351259201ec1c5925d0fb23872151c5f505462f341968bce854707341b186bb05464994948930923ee0fcc38a8ae118360db45b542b38f9a53a422742b18bf217dc4c542a5a6aa266c1f28998844b4c4497b93091785072ea0082fe838f2f7c2fc8a7881a3103c51e40ab881e28ea006c225001a178c9da822501a2003400080ad072e4a9490f812d057a178c15286e7015606560a68b7a81571c548fb88690f2a217c889881510ca204c43387f5039a0dbc45283eb032a508c42881cb038e14ec29c82b1056602ac477821f0f2e1d342f8894e854b001415e87150a7a00041cb873b082e4b2494083f504fa0d4494586a708a2503c8b394cb0e7a10fc43283ab2691089615286af01a200342f1854f058228344f288950e2a1b348b8886710be207c879917f07fe27fc2c4853d009a348c50488f70e5e23344d885a52b3208943d2881b033a2e6a160c2a501a20034160830705be1c548b88865102617c41d7d059137d0b7e16f82eb8be2415a16fc2df05d50c1e2f889f6858300342f189ff054b)) (q (ReplayFast.packedGroup 6 0x21944df88130e250d261398045234219ecafc887106921d4c97c92dd134d0e9e1a583a7060f52541838a0c874f049c03b871f08620af21a5c077277e415c2f8833b009a4dfc87e433b8d5e4fcc93140778b7e27f403b85b113f61c5419d40778b7e0d2c04c949500ee27e21a5c411024f049c42f90f3080e0d2c2d884091302049c42f911310ca204c845898725922614389899686970d2c158898e86972654093885f21e6265c8bf83ff0816264c366840913021af443287c910ce207c397841b04e64ab420082bf130a4ef41a583b104d20e9c0a5934b2961106e20589930e5e26542048981024e219c40f8331131652c48da93b311d62622205c995024e217c8798865233a265c38a960288134ab439d812710be43cc1fb91a104e60b5620a92c9067a0b549ad82cc880f468413944038c0a18243008278824f26541e38996803f007c093432d803e0cb2200c01f125109e600f82788547007c1514241803e0902004c01f001108e600f82388397007c0e5400f803e003a13ec01f04f9061e00f818687fb007c24343e7803e258a1f1c01f27dd0f4e00f92a0833b007c0ce43d1803e2cfa1e6c01f11e50f2600f8932878b007c47f40b5803e02d21e1c01f19650f0600f8cac877f007c2a643af803e45aa1d1c01f07a5018600f80608727007c2e84391803e31ea1c1c01f188d0de600f8c3686df007c6024363803e2fca1a9c01f09f90d1e00f8b0c85cb007c2a441ad803e06b2153c01f1531071e00f865e824b007c50c4087803e25da038c01f238101be00f896e80db007c4b4406b803e259202bc01f10b5014e00f895e80a3007c4ae4035803e00d2011c087003f007c09280ad1109007e02b80530b4e0d4c03588bb0046015c0288601003d01ae113805100a60834a508125054e13e402b800100da01ac0378071082e2aec2a285af0e06109c210838c80ab10843e6402380d601c401182e500a9008e0118353101101560118884804b4f54a56402380461844a50402380aa04940358025004601c40e38417035e14c4172d37f0a59071e1a9806b00e20154465921707fe0c1445e85e70a590156215806d004a01540a0836280ab0144029820d05ca0d4c45a8125038e0fec1f584270c0a01520e3c36308420094092806b0046448c172805100a63b7c3d8820d06a6049445a88a307ce0d4c02b80530b4e071c46042e586a60494036806b004a008c028805300de0834465841511560d8c0a0951f07ea448c451834705c90d8e21081250f9a4ad427a946486a7015c02983530b4e213a1a9c60100a60144307936a80ab01540298666842b076c7194125824a21f42fd8890824b049411394a0824b08540c78124842b189c20b8214824b105c20c888d024a09ca153c5bf054d0cfe8c292a70afe169439387a6824f049c80c81a686774f2c8bf43339a5e083a196c3970b7a01e2190c90b019d0c6e3609476862b27340008b5a81e7136c07942fb83da079c7a941d1a5aa074211fcc5b25aa08fa154c2a90b3e4ac217ac3550719037e08c80df02b90bce37993e285e30dfc14742e3863a08bc93442e1a7364cfa16fc37700f10b6e0008272859b0bdc91d923f2095037e2cf859901bd0b2e25c8d2a83ef04840fb929a85935114a8842c38dba0e4a160cd1b13cd0a9636d82a485672b3415e42a9815e4582153c05324410a8e2a28cb321ed09ee38a935e84f300243094277900214fa139c9ab029a26e2112c353044909ae367875884c33b6409a424185762b2211fc23f1bf607ac747423f83be07546fc407580ea2a442fc85ef152901d62fa807484731804004422d84f20f020dbc1b7115a17bc2fa8a7681a31044068422b8882102c2088a62844b09441c5421d8d9e1b4416241ef91262e3a026c04d139d072612082bc838f1a0c5bf41c38bf20bca0dbc8ad038d06668b28321033104e609c8a28801318140044005800a21320cfc00506f1067600288d88333001418d4171800a18ea0adc00508d50566002850682a700145d74149800a4eb20a2c00509b903a6002845881bf00140a240d9800a503a067c005260502be002939c815300143544079800a1c42006c6af14210026006800900f2179487e85e50bd22834505815310ca217c40990f322fe01149649059138901e603c800905d5026615389fc80f3002400685e900ee1c7c2f889f513ee45c4afc8865008a204c96483ae80ef17c44f6402f8696292a004c02f001a17942f48099015222fc067807700f200041cb81b716621b9c8bf86d70d5e02bc1ff8867103e0364004819e81b310148d08afc80f3300c54b4077917e01e403b8865152e2a5454287c522fe0344b0d92c9149d033e438875300f202bc062c6e7057902a600685e90bca00bc04c80a9018a033c15e85f1029a2e22067c6af0d9a02bc2f8886710ca207c0678001072e4684162841901b20b6c004c72f00121b7441391971bd231c40aa843308720cfc19e896f1a0619ac23640d9a7b60dea067c5f109d902a603b80cf10e21d4c05482cc819f033c16640778002105ca42839707ea45ac8ac928b033224840ce8076819f17c405488650f8a02fc96483be818b21c43a980af057a4b0c988884507d64f5c2bc88b3157d02a605491710e2a08aa061d1a1148502fe8d08a36813300342f285e90bea22fc2fd843117d901e68b892d88013) (q (ReplayFast.packedGroup 6 0x1240488d0d12f64e343b8811102321d3c01d8c6e804f009c68a80310c1a32ea018c0271a2a00c46ef92d5194231bc0ea816f024d00c60138d150062019e8958c6e806307340ba8d0d009e006467680f5004e34540bf805d007605bc10d87970fd21d940bd854f00ce0574a788071006232845b3808d1861019e0bf86190c2e162424284891a3e019c28980eb18ae338c14a8a9e82f701740e6821b0f321df43cb87e902fe186430b9163261e0444650815d0406162462b8513091105d60138d1509de3462013c027042d03ae30d861704da0c241858d070412315a013c4b1003233b40bd8527021603ac94d92d5004e33ec1e88d1e804f31bc01486170c2a347c14d82cb19b6338c1b2802706060c2c06d8c5681d707dc650828102f60064676861b0c2e07fc0fe8d0718ae03ac186856d0ee61ebc1368ce3285a347a00cc01902ea32ec0bd824682eb00640ba817f048f071c68f42178b62057a0cbc5b102eb085c0af416f837e06cc6188ca10ed634620afc0091a3100660b7801904f101c630d861902ba057c08881cd0e9a065a00cc16f1976344402e861b0c3205fc2598d1f053e4a240388c57020a01246188039011605d48f5815d2812044463787cd0032153c2e541758c3216242ce8d0d232a4e64222416f821205ec0b78023053e347a0b7c4b51a3d058e252816282d3186c30a8365048d059614f807082c7186430a855508c1037e07b821a80cb03dc07a8d1119da0a441e44063850a33b41e28d1e80bb017465d8167191205b4637811902e633ec0ba8d1500ca058c61286190c2e1854a0480df271a16242a785711a1a1ff4684405d80ca018c30c861500ba07dc644816502d231bc67d9145055a153c3d587d70561017602e80650c32328421d8cfb02ee05bc0b48d1518de322496a9409039a07f42c4859d18ae343428982e0856305ac2308d150ae23422156c61b0c2a5734415835d048e336a150ce8503e23812141cf5303e2397a11ac23503b6077c6bf935b1c2d08d67928da103e24d6c71940e1814e4f7202dc05b03d6079c70b405b9c4e07c478a400d856210c402d84d70be228340a689d70e7608d44d183f7001a4b2420a80e1067a46ccaf682cc801b09cc00691a0846b016c21882b10be2283426086cf029a275c38a86b122e257e44338865008a1fd440f87c52592138437289c505a20b3c1b4405b88620ac402d8283001a0a8436784d722fe17dc2fd812707464f7c1ff818d044e002413c8045224a457c1df93d3056a0cf4349869b046a0c92150c2a10bee17ec15693de85430a84006c00d10e90a868bf85fb07fe049c1b182a110ce498c4cf90f4854345fc02286b10d9e207c372832f0bf6049c8bf83ff06c60634113800906424e5c1df428380b610c419d89fc80b70a0c19589a90862135c2fd8441170e173c2f1812700b61a4c35384d3031e06841df82a113ba09441af83df251d0cae14184310d9e178c2fd844122be049c0d08e5b13b90a0e1418448855b52540934283850610c436782b10d62110415683210d96269421b8b2e86431c54358814d16f22844421883f2c0656ea156c7390b120e5c1ae854f0e5e4ba44668321130600549a3428388620ac422482ad0bee0a0a156c44b07be135c1cb854f0bf6049c2f18077170e173c9dc83bf24d61a4c1958f210559112e87a8867001b207c006444980b6110621885f70bf627fc2e793df0342049a21bc3310dca20fc8799495086d10c61588431001910de5fc812688632c644fb441b8806457a158c51b13ee1c548fb851b056227bc0c6851710be43cc13c8227026a049a158c51b0bde27c4158949520ad0e8ea4b874a829305241d141cb8fce072a205d1a901690a0e1fd8a0505064b241a8836d04e628048d086ad12250cfe29e826728320cfa204c607001109ae263826a80330064a41440783be398a1d3d4190b3e46121bac41700024a2c48694848697000450543219376275419089d2808f011c1398531146617e457d42a383fa09e2023cb051606162447482a315f216fc1d3822700120d2c57e937f06ea2bd43978046874f28cc1d385f515f90e9e1518af906f316fc29e937f0b9e178c133833f02f2449a151cb0516061abc38a873d10be43cc151917e86eb1514892827307860002151c2a315fa0d2e2f88af685472b74151853100890a8e56e871926fe151457a80450d6200048fb8bf110ce219457f87f52c062de43978901058a0a8c1bc851b08fa124422989088693154c15bc1f51aa9049605c8124855b0adca9a407380e62c245e182ad25922062156cbc113c20ab45338b4d082245fc43887530e9101ce0398b71029a2f0a039c07317820fd41a891a110ea21cc40f8957158a0db45df93790c522f0a039cbc1169a01cc5e142ad800227820f7c1ef13f20ab458e840f117e56f41a4887115aa1d4c42242ad93f20ab454292c900010ab60e689f908222ffc1a592c9082a46cc93f8b5d2322007c04a809b06ea1c84156935e869710441ef83f523fa2d721a4c34916ba1c844fc800107e22a14208935f17fd0d26945836d17fa1c741ff95f917fd06361a5818d292a049c9bf83a700ee16c41a488550ea6498c2fd89de86931c64399418d86920e9c03b87190b7e16c43998a0b031a21521a4c0770a660e9c38c834b0b6217c42fa8127082e27d41a491712592) (ReplayFast.packedGroup 6 0x8ec8b681bd1ae100c674f8d95025a029c0e2823b086a3052013cd811bc60e6c6e64019803e49fa007c59f019d001e63894190af60ddc06c9408800b0064013800f1a12309430b80491a2a12cc002803b060231bc0c2857102b21cbc2e540059a22001c65d80f7001e34240028c8900ba18640188c3100be018c6378113037e086c3cb87e90f0e37bc01f944a80c70194031405f800a322400381db197500c60318031001e342407d8de71a3100c60318007197634440028c8918ae075c0328c6f022600c40458c311a32012468a8d11001e34240028c890ad213eca7d8d0d0b26017a032c04900e23452031c007197634440028c891942045c0e7806318ae024401840639942018c044808d186203ec00780651a11018e0038cbb000a32240e78117001e3424025805d0c3618643a7879900c630c407d809300cb541c68c4063836a457202fc6190c2e0eb2024c197000e32ea018c0ed001e34240028c890096017430d86190e9e00c43c4850f029e00fe0338d0c8063186c30c892a801f186430a800f00323454252816308be118463784d70a9e34640188d1109b630c4824800880630064013c4091a31003e00784a31a22129468a85ff1a31003e0138cbb000a32240248d1500be31bc0c2803f01ea03dc0328ced1a22338c0078030807f017c637803f0fae012468a80051912012c02e806900c633b41468285051233ec6718d1f19b625541bf8b5080c70014644804b00ba1f5c01f80690502012468a805f18de06141e48d1100c6315c0f484bb1a3d018e0248d1500be31bc0c2802719761f843b487dd0fd200fc0318d0d011e041461881e3194201c6a6d8d1880c7186430b80c080bf00fc3eb80271976018c0248d150fb61e643ee87870fd20014644804b00ba186c30c861702261d34044883b0b12017c03480cd00e2315c676808b186204140588cfb001e06b468884ad1a1a0306287848281630014644828b050e0e6c66d8ce305da341a02fc02719761f5c3c287e50f520014644805f01ea03bc07b8ced186234440b7800f016233ec1ae8d1902d213d40608cda819b0014644806310761624025805d00d201c467680cd1a0e1d9c65081b30431033607f800519120e6c1d08cfb19c6255468f4071984a0a34142828919f6338c68f8cdb253208bc47e92fd12da0dc4028807880c70014644804b00ba073c0eb81d91942315c683876719da03d403482850512338c68f82e319b5012610b8027807e01c4013854f00c634542aa8c6f03024e14a2980491941018e03887e10ed21f5c3ee803f000a3224025805d0c3618643068d11019a039408480fd020601a46768c571862018c14682892656022c6718cfb19b60b1c3a682f1022631ba066c60d1a22062403887dd0fd200fc0028c89011e0474686408f8fae0014644804b00ba12b42cd828100d203b407c8c5719da4a2468f4071800a322425284a31a2a344468f818902160b2c0c38ce300630e7467d40278fae1e143ee803f000a3224025861b0c3200c46378113011e48243a6835d000201c465080271862022c1218c56804f00c43eb8785000a3224637808f0c3200fc3ee804b0c36044c3a6920906ba00043ed880b00e23284af684d72a5e315c30c8615004e34543068d1101da04ba038cc6f03720244618935b18ad00c63ee8787007e0014644804b00ba186c30c81810062044408d874d194202440468c57186203f49ad81cd0402053c683859307360e842c78d0d19f6338c68a82930b3500c60188d15271e3462024c35d0fba1f943d480051912012c30d86190c2a045c3a68091011a315c618914726b60b1c10082491a0e336c1cd837f19f500c63ed880b004f0014644805d0b1e16da002c05d0c3218540028d09006231bc08c94090b1201c4686938d1a2a1294a09803118de0464024802680e3009c0188c6f2812162408c80051a12185c30a90510fd61f6c46b80498a9e4df2018c02703ee32840028d09007e186c30c8115006207f462b804901221d343ee81631a2a180c68c4031804e0014684805d0c2e4c7c2c480310fd6202c8288d0d0b3a345425280cc8063009c0fb8ca1022a0014684803f0c36186430a87db02c634542ce8d0d009e12743a7845f0122023426b8c5711b630c2013c2391a3100663008d18800b0014003c6091a3100160038ca1000a4b54637801919da017465d81b3004e1e741694027800a009c68886190fda057c95885890b3a11146864007800a07dc6ef815e800b006467680271a2203e402e81cd000a07dc10182051976315c683830d23ea25ea002cca1004e34440038d15094e073400c8ced00ba30940188d0d0952111c03881ff03fa341c62b830d0a2225ec3bd877309ae20343d394fb0e4e153c2db8d1f0b12125c32b800480e3009c003827880cf16249364031804e34440038d15094e073400c8ced01f21864286858d05c20a8c62b4007806232840038066806307340138d11003233b430c81210eae47ac101938d1a0e162462b8d0d061a11149cc86be800f00ec0188cbb096605fc0e6801919da009c68880f900ba06cc03880070122023462b8c311db60a048df849f07023432038c115006232ec0d9803b039a009c688805d0c36186406f87970e9a013c0d88d0c806307340138d11003233b430d86190c2e07dc0ff81fd1942341c62b85b9061a)))) (q (q (ReplayFast.packedGroup 6 0x80c0fb8693077e571c9dc815726fe151400083c30e5e33c42d1827927a6018e0768c711aaa5224289921d049a018c1378237249e36ac13282c481db0e5c93a944310ee09544618ba281d74dfc8af81f71bbe1db489340e984ee173a012c6af0049039625d84b904f1038e8d292d50242449c2ae808281bf0e5c16f40d9a8a6066a067c9e5001a282a066ce211f020c3c71140c187720edc01140b98012449205bc29d12f102d62df919a807b00f49df40b1ac36049a054c0010119016e02d81f303ea07b4707409f83ea07cc70d408783e2399a035ce211f1d013e559904d06ce42ba009c2b9009e010408182b929ba01ac12580412bda025408182b9044e021c8c8801f0025021e00180b1228501ae020810305725374af680950856500494592950f061bec387835900d645ec01a84670996544c3298716809f10ac1ec404185ee013c05a809f122e0ae4020870307aa105c4d78701247e021c20185d8810f021c20192d50cde2ce2043c72f036d01d6201936a809f0ae4020870307aa0bdc17e8417009e100c38183db2b9a481c9fa928305e6158413c404f8572010438183d5082e49fc1ff83db0e0248fc4d782f7080610ac2ec80a90106436c397812704c61e0403e925d26d500de01b8074808302dc02782b9247e26bc17b9207008244d40408475170e436a020d20727020f6c04382630df6020402040b7809e48fc91d89af05ee1cec945951f04a2051405892c9082e4b5412e866f072e03a40d4809b080610ac8658e1d024d02d696485568163443417285d52771013e17b89af2476027c48b83891dda02a4215822726464a54025840325061c3c307804f0b5206da054c9af0cde0bdc04f891707120b1c21f80b708060ffc20b8083024e023413980a907621b5450b40a9a00a41ac6e7908521623ba40b687250ef2076c7ce8e5d11ce3d4204fc2b9135e0bdc95e842707a902760d4809b26d5024e08d84231281024603b808f8be2267203bc5e700ed022e147808a80ef268c2f489ff0a9e48dc03b8a07072a02341cb808f24d6275c22983e90d69023e96488cd04e61b545044051872e527c3628397250a014415d8241027a0ff2028c6c5250a0be417e8257017202ec0288392811b02344e285f1137d02364df89cb001a26f49bf85f71385022e334938b0cc5021601b88a68107154c8ff407187f202d2034c1cd26dd019e101920a80cb17fc20440638c221d1a02fc02902a5012e0fb804a80bb077402f404fa52a442c9fb801e809b054496d404b87ae0d6494d404985060a840e28d4d03e235fa01fd2d505ea4a6a01ec00d009900ee17d8f9f03e63c4a018c1f303ea3852007c5e908de46c436093fd068d002e005935b0016451c00783fb0001003e018800b001e000456b914729d21b14a5b92b5223200e619e84ff2a9900c69ad800a802f1084668400f80164d6c1008209178d002e01d8edf002e00040058f7b00620df47cd83851efe0a2c1bb8d9501de0e5c01c800f08423ec2007c173195e0e6c78c8c7128120364007854f0b123ee47de804f16c900ee1138016804316fc1334017802e10ac0058031002e00847c4803b1f260a146ca80f125aa3c6401c803d005a00a404e937d0a9e4c741928fc123e63ee430780851f7900f6a888016807710f400b40219b2a286c96a8f1901fa06043088fbb02d63f04695942d095e3ed47dc84db0886164427b854f0591005e005803125aa3c6476f801706fa3e6c010839b1f620c746804021801600c476f801706fa3e6c96a8f19073a3e2200bc00b1b2a3dec0778edf006200e400b802d0052027c04e924b0282051c7cd8083030a153c7de802100764b5478c81670096038c01e8fbb13b202142c484931f7100f60258caf010a3ee4a9184950b1232443298761015212949688fb4807700c40058edf002e00a49258f9b0042027c0158d951ef632bc96a8f1902ce0c5c32580e306060c7418f81d306d63dfc167823280430a1c145828d1f123dfc1738f92802f00c400b80210281005e018811f0222002c6ca8f7b01de4b5496585db002e002c01893250ae24b5478c8f7b02ce012c01d8fb51b2a00e42df860b1f76140c25184db01e629ac2f68a6880773b7c018800b264a15c47da81851b2a0a0454f8fbb0a06136c5398a490766018a00bd2cb1e323dec0b38fbd0b1e546c395400b8016093c215800b801610d4018800b009250641be8377070a0e5c638854f0076310401f805d2a2a00f4007801700ca05dca04858901b240bc219804f094236a43b0400fa83231c4007940880cb06d4024803118824b540e6800b28320e1402e803d06fa545401d803f06ee0e5c00b843302e636a410f879b03f637b463b80d9226100fe01f8063885e5452024c00b085e002c21a80492a2a0e6c111403f85160a3402e82e70c95009e37e87070b51002e0188edf007e002c013403f88763b7a01dc03b087600c401d800b00c6009e12c803f004e06f41cd90c080bf017c83b4063886a00ea02fc1dd1ec20e7485a403b807600c476f805f06fa54541cc8222807700c4a0c803b1dbe10bc23f9514807700c4a0c800101fa060401d8141086a10f421d802901b64c0497986db04e9017e25f8fe480bb3f440da8db4809336040da8f2e807f36040de8f5a807703f40c087df028200a41ac930d01b500c660a8031086a) (ReplayFast.packedGroup 6 0x15c02c807101220aac03b811d246e4efc9e69057103a02f202cc03d00af016402e843d009e011421481cb0fce015c0768541280210e40c6827900da111c23491550b4a169c5af838b074d01b62a092f500d9015e0169405085250042f4805308ca142434a818d00ae0f52036c2f30afe05140a0405d80b227fa022c04f00da100c19e8273068a0d0c02e811d00e201149df853d0d5e3dac046839300790176027806d08060cf421c842928024be4a499117235a506402e405988520d8c02c404f8872013a02cc4290fce10f402c404f8806013a02cc7b52b26068418982bf041636c40ae404f809e04741f389fe809f10a421e8059009e31c41078213232e513c08d831322b206ba027c18d00b210f413c8fa9009e0d1c06785f10199013e14b8d51009e02320afc1e12bc9056e1f48aa282b301c40a6927882a710841164151a6b6053e20191fe8293491c06e40fdaa2200a494d40db844e03f494d802901b504be101812e828f245c21292cc82670fa40f240b194fe02c453b85ef005d02c60588a7514fe100c5408133024e00842df8a7f14960cfca0c8749246e15fc43392b314f502c62a780b08267049c099867f164d04ce20782d9150102c653a813310ca217c3e290f309da0ef48d08b27149602c4540413394fe452453a4087810e3d82097c09b234d04ae0f08f2e824b018c0564121815a04760c593de81ab38a47bd81eb1c7500d63629285024a00d205ec14d142501c603889cf001a276a038c07113a102ee05d802280e301c42fb93de80e34dfc2f889d680871c9c2379137079a15f2009c043023a02f406a832f07ee01c418a83f10806004c02090112902101a038c043017a04741978070822f041c9e98529018101c6a8f83f70572010408b888105fe094408d80711ca2047e201836e822f0d4437140bd822e047406a80431276107408f8191055e02f43ea886b2915047e06a917f060a17d44388b95174e1d4c3a4831507f60de42f181150192470a08bc117023b010c000811d2926011c49d94a8823b000402194930a62018c35792ab06f62e9a021c0ab13521abc554811d02fa010c560411d8156047456c89a91552047c00080ad020a105c1fa83af15ce3b1459b411f815603542fd8ad2823b02ac2b58aa8815702ac08e833104e5047608e80ab023e0f7c05586b307ea09cc18a86cd17b1047608e80d50156048420b949504e6283449e887510e21eec3a99101062a103c1888a17075e4c2a090c0ab023f39ac4ee411d823a1acc8c0411d839a25f2055c0ab01aa0474198840d023e0fcc201841d084210ac2148feb1c1a038c31f411f8156035408e840d0662047c05580d5023a10341f9840321810476055811784c20352055c0ab06621b3487c8e5b10be011c8799495022e2c6a055c121023a100c0558b350be22c6a090c00107ea24ec210811f88061b6208ec2c707e6100c08e84292121047608e893b21810476055800106a2436c99090911596346c6d880b703d1038684380e10f26374208cc3970551045e8d085f11669045650280ad03862a4a089c13126d5035606a82bc8223356ca60808280f301e4a0d92710c89042e207804682130594a168322820b178c2f480ad044e03b207fc1f1042903ee15f928c81f306ac272811b05fd03de1a8840a81eb0d6401a40dd844207349ad822d25aa1f3406e83a9005205840318d2681bb08840e6822d193a10fc92b802901ba24b40808397055209e2079c4b9076903b62f585bf0011007e941809b003e046c01a8021026248d49238613272e1cc40ad404f809e0d82036c5c90b8e01b206bc36d1535034621092b481171c9c04540cd93be00344fa40bfa3fe108490e406b819a01aa045c5372aca022a055c06307ce14c2038ce510236025438082d71052481c03d8071027500be06a87150d5e1cf442f90f322fe219440980d7005e03449648338805f035403187150d5e1cf442f90f322fe00bc05f85f7015500be38a86af0e7a217c879917f07fe0f048d2812710ca204c96480f30bee00bc525871307e2162c2c780ed0bc63252079c81305d1035e06a87150d5e1cf442f90f301e613b42fb80d7211103ce9ed8a5a81ab03541778a9681ab035c06a40eb887a004a05cc4f31189018e06b8ce700b2035c18c82bd029a138a02cc54500b2018c0c6859f00020f0c075406380b2525411380d726fe151439c8009017209e49df915f27720efc349869b01464f4c0008067040a0cb41c885a300c50166113854501e602e402c827881e7035ca4a93bf057a089c9bf85b10b7e072438f819523ee219442f881321e61cdc079820f0426466ca7484031d160e6c90e40f387fe1064ade82b281e307cc74540d781ae1a4c075c4032249035e20d937f01ae57b407585450806183c3088dd5048a169c13394fb1e0a45140788df721d6136c87040f1846201ca06bc40301d64ee407885b10f8e100c07593b901e20634305841b0042466c2e285c3224a1a6c0c7937f01ae06840798bdd0bf62a2a079c1a101e60704208936b26b6020a079cde11e16508409981490629035e06b8b9507d62ea206bc403060a0ffc49d822b042600041df80d7049a008a078c5451baa169c1c3827881db292c53a802f0d5e0ec409540eb81da100c07540ef8706107c1e040eda6fe100cae3803d0806457c10291250d36)) (q (ReplayFast.packedGroup 6 0x194965802e810b4c4c018408188060204309935b182a04741a880850062066434a8a86810b100c9ad8c15023a4b24417408188060e5c01782a92595019e37d82a880c30fd40a3405988420f6a029c51901f60f72008c0110116385c0ef8f24808300ec0308053082e10a4020805926b600bc201936b234a018c960405980a6105c01d842900824d6c017806100ba0e0c0968403256a349a029c06100ce014c017801b0806103488592f900ce0d6401d94010e1e0dbc017805300b2123492e808b1ec2038c69340678076500497c910b00b20ae40008061008a072c246843f0082537414c806726c501e60fb95cb2535019e1ac870f0e061bec01d805905721cec362819d05f21e0c265846700f2194ca4c405986a21b8c1fc80592a3e068c11280850e02047a02cd49305720fe48ac842906a2547c37189171ca202c201dc3fb07ee000a018c22d041e00ba001c03b085600ec21a8002800b027c0434003800602a47b780050bf600ba001c03b00060014017824300b200c41414059800607dc01dc0050152000c01d8081005e01642fd8f6e80b300bc02c94eb00ce4d6c08d813881030014001802f010214049ad80748103020401d80050006028c0544081885200ec054814f0076001400191dd005e506489a920501020a94aea8092817b046c0a740a3a9d6046c0a8403b800a02a4001803b014600bc055c4210806487405381f300ce3a2a051c003000a046c0d380a3289e2e1c0d540a7856e487201dc00500064d6c28080a7084200bc11a8011811607840fa8e1080070014017803b018602f401d8005005e000c0639419018602a4055935b0021030e054803b018a001401d9419000600bc0a980c6807710d40018005005e00ec0f581f508563e7a01dc00301863894002935b015200bc215803b0806506411d40c3800602a4002802f03da10ac01d8e5f283252dc775402b9caa07b4711400381520014017800300562d142f98f6e800708a421e82a507be033406880030185034691f80c2819b33d405440c388061772015c5cf000a00bc01580a901864d6c062c4031829030e002802f005602a4110840301a102f69ad8421044102ae0548005005e031ca33941926b61f32054c00f00e202341a68005005e0564208921523750016000811d000a089c05483df001e415c367818d04f2145c8f0400581560014000807101520474027822700c6003c8dd86af10be031421f83bb017a4d1c0619056817b01c408e822700c6063400786af018a46ec43287c504f2013c0388227087e0eac48f823d05ee165c05e40c587fe10647b58272817b04741138721009e01c41a6843f0756247c11e80b302ae02f410882f72a9a4462061d11300e20aac1f0826b1a4502f6038818f2abe04cc17b93468167083c1998883025202ca055c00101520f94038409180c6047201bc02f082e10641ff86cd006e0054055807107e609ea01bd347024a52a455c85f1156900be0078037005d008e086802280870b6c20b827325160d441cb855f07ea4a043ef940103961f9c34a869d0d4e028499080bd1952089c04883750086025e04b85eb293a47fc8cd96148123105c13980bd044e0fd4a0087df250202840e5839706a21a743f3932119524a2c2df810504f2527c4318090817b02b4139401b801e006c05e8063147a098413940bd8bea00da00dc01b001e0d6c01740bb86ae03d2058c3f50081014e39d8052811707cc07f408587f203da036c55f04f901861fb80ea80730fec01c405d839a08fa007c05d0bea003a02ec08500c22f6c045806d000202b42df805d0e760d4408293e1082e089ca42949307ea09e4a60809181e6432a045c0b1010b17c4007407785820cd201bc5f10161003e04280c5077a003c01b8085001e01da042cce7001e0484007851c80ef02b4505400f857a018c03b8b6914160fc4390808b152a01840f7853d0822003c432885f0f92204c87983a50e2646740a585b11baa307203bc06301162a5404283f506a24b2459982bd17f21c5448a887118321d4c1b68077001d022e042806100c607bc0458adf0d7a024446692c914162cf459983f3057a103c77b409180c60d2a045c08500c6524c1a5408580c60312007c06103de484c39f8c190d76003c5e6404386a6119c021407794160fcc56f406180ee01840e6851c80ef018403183270bea0186030806d824e4efca4a93b480c3018418c80610e3e0af40368b4714a101b696480c310e21d4c422929101ae28b2030c001015a049402e949307ea105ca42941528020ebc0c7827f00c20fcc56f8aa70cfa23e2030c71f25ee001442f840321e6430483991a1073e2ccc299876280bb0af40a6808480a70fdc16a402b839a0362007c02b001e17a429b8253079a1a2a007c02b001e48dc29b91c9053611bc2f48c510afe17248db83470681010e360831b118612e4a43402ba39200ac02984bb0bd2010a029c5370056094c8e4829b08de1c9c2f483cd0afa061405d8060805714dc8e4829b001e48dc1e785e90a6e472414d846f0cea00ac1798185126d00ae2f4853723920a6c12f802b08de022c1a090950a56448a007c5e90a6e09548e4829b08de1b04007868b0afe150c25d80532362142408385c90045003e29b82550e4e04f409f8053001d01660af900703ea38c202bd61902b6042a027c04f008a) (q (ReplayFast.packedGroup 6 0xc8c1f684131bb9007e49d80470e2a0d3c099401d880601f401885170c2204040868107182a47fc00c83df003e00fc44191e5017e108405280a1003a24ec10e8024807f100c01886110202041c00c801f002a47fa00fc02f003e005a018c2290062100c60a91ff003210cc05f842f021e16cc09781368063100c0818031256a00ac00d403180fe01f403d8edb020602540188001003200d444191e5014a108401ec42707a500d62018015082e0014138403180fe01f403d8edb020600bc8938074805b00dc214803b006900ae01d81cd006e54ea013d0f31d2e4684023401f869247fa008c01b003206aa006c403004e073400f800d00224b546ef8279008200140888002801b009c0e69247004e007c20181cd25924d6c002800d243a000a00fc403004e0734941801f013607e405d843524fd007e0018229004e07dc00c81cd000a10d421d8041009a012407c95cc800b00ac002801587ea0112002c0050086089c00a801907fe50040e587e7005a000c00080ad072e1f7c940928b007e1a54004801f121a241404b825b00aa0d4a00fc001072e02b42df810523ae169a004c02d000600047628397044e239c678815504f20024a6091ff02860f8c03b401587fe007c00a800300020ebc0564015805e0ffc00f8015000a10ec06e803124b20042018c02f07fe052200fc42f002b00541fa80050006000400d802f00320ffc21a8403003e00449609419014d007e00180010036520400f4015802a089c015c411005d00561ff8041001e100ca008005087e36c468d803d00a61c0c1a8805107b20054018802a802b000400a4053801e01040028d1b1b62100c1ff940107ae0f54028872f29e200ac0568014805700ac01740518d3a4ffc33181c72512184c0d894cb002200ba01ec3ff000a10fca009116806349649f39126803f000c017812f01e200360289134800b100c002803b00320034027801b003e000c0178031013604bc0d4811b01e100c6002803b00320034027801b003e000c01783ff00624b54053400d886a0016027802f057e0ffc93f91b306b2006420181a9012a026c006803d0009014603d9228809f4b24022c001000500f6113807880634b24000802f07fe004200fd2c90006000401783ff228e4b04008400d839a000c00892d501a5000e007800d023a00540178003259209cc5fc88710ea6007c1e38114803f007c00ac00d023a000c96482732926468443a8871103e1d4c4ab83c713510036031800d002a0bac6914015831a00c4001800d00e21b3420186af002a1d2c9a38871007601143a9803d00a24e9404c400d8062000c0318227031a09e41fa8417007e013c8ac81cb0e0210fc35393d1018214ac00680cf0be2277a01fc417080100c6001803100e20104964827300c600bc5fc8875103e014c4ab827280630ef416e40038d9a023401891bb10ca204c433881f0e421abc00184030032349c113887a8007023401891bb10be43cc0018135005d000e1838002806300c4001808d00c601041f7808f134500c604683ef07be000c0208403134217bc4d183e7003f17e4017401980625254018801b034a068c00c8403003e4ee405d401988560062018c0630032000c08e8531003647743078031228a0064201843b086a0e34387835506dd00c600183970bc603a200fc019080610d415383d48033018c0078059007e006c00f8031248e026c201801b27720062018d35b023a02f4a75401f807e016400d935b005e007c08e94eb023602aa00fc03f00b600fc201801b07960164098827926b600bc0188739003e020c0f9812a803f006c00f919a80b706ec017403f8062049401f811d001a173c9f5820f070601cc1ff83df0305016602c802f080600c49b54059806200fc10640318062469400d405581ca19d201fc12503420242018c125292a0472015c7910021005e0d58016805324ec01494a9142e1b541394029808e1b545bc4027839a006e00780170856006c00b8027005e07b40f380290c123d82014c003086a00fa00dc017087a08a4013802f03da07ac0778031221600a4015805b25aa01e470282bf250e006c6a683310372014e2fa89a2805300c400b8229086a50ca013c02f0062009c014805b0097100c005402980a6349a013c0170062009c00184350095009e00b802725aa01841cb8055006210f4307802f263e4a6c0148123015e017c397803f085a00ec1c7950d223e0c8c03580691f5e3e3c7c28f971f56389c6c78177050a144c25088d080ab00c400b80550006016401fc43b007d016621a801680ab036c15f807880a7005c21a80310782000c0318017045200bc064805b0c123822013c027006310ac00b4027804e1cec39c802f0062064c0c88aa48063005c0178ca503e607d464180fd1895009e39c8d26802f00bc018873b0e1232740018421084e005c1c6811d25aa06340134017805e00c42018017193900c60298009006203540174053806200bc300822118b6017409692b108424ad40c64031805e00c496a808480634d6c0408053000600bc02c8119031a0154018405980c6002460a85f521f9014e9ad805300ca3054040806522be349a029c081010e09e4033859d00a603ec02c408781024d6c018827900aa0632040c02f0102021620192ca8103020495882788103020400180fb010a021c20a882e810f) (ReplayFast.packedGroup 5 0x1800f0806001c005800d0002001c0028421001207440174009800210840068007042100060068403000e3b7c002801b000202b41cb8009041a31c42df926b017209e2004c04b000f0014201811b000e02b48d2802f001a006404e4007800e001405a801103ee09e428b8c710a7a100ca0c839724d64b54102820302f2018c004873b0d4a1bf4384925b1106169400e9443002e005489f810d276e0ca46cd80570025005e352840307be10cc1948cf700271abc00980171421007638486a50e7609e428b8403072e49ac229853d0a560e4c91b8015086600ec19486cd19ee004c3de88df06622cea00ac0b70f1500260038005016a00440fb8279080650641cb8c7124d64b54031811b0012527c278806d02e1002600280b5002207dc13c840328320e5c638926b096214f496a820500c6046c00e801f0f4e510c2d280331106005402794930012010a00fc00500224b54a0c8c7103ee081405a827908060e5c93584b1003a4f4c003820300c6046c234806d035e05c405092d121960f7c219832900524d14013885e803b14f4397837313ce037c21f4007800a02d400881f704f2100ca0c839718e249ac25892d5040a080c0bc80630d1a1a6434e86c9000e4a044419443003a0084320801f23e645549f04021870a096c011843e803f145c32088c3021203cc01483df004900761cb837f076e0dcca3a4007800a00446389237016a07dc13c869d0d321a3428b840328320e5c93584b125aa081410181792502001c8aa93e10dbe01bc01c832325c609a45088843107e20c4879883d22fe10145bc4007800a004496a820528321a749408403016a0e5c638926b03ee09e427992370a5614f41c986c90d32145c2d180070586067c3c593f9065e4b8c02b80e10dca24ec00bc8410ea64d12008c017001a001405a82790806004200bc00d000a02d413c85a70956018c08d84030002005c0108143003a4adc02780b2803b073420b88830059005e00081cd001a100c13c85a726664f4c3f982130842109c01b9241071645bc8654011822600ba002c005001b10ac113802f001a0042002c01f0032005c015801d08060104002813b017d00ae00d801f8806007c95a802b1829007e01a8403015a007c10182070002006400e888300623a2c90e826f073616ca018c09b228e00ec1e981170182170c13c401f8032000400e801f006a00c404a813b11064794052803b007900c600f840300564ad200fc40323fe005400c8403182a4794441818f1aaa47fc00081cd086602fc210842f1b56039c18680a50b660224050828d01961ddc3e18337003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35876 : (runProg 6 (evenMask 217) (s35876,get4 s35876 0) p35876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h52 h62 h63 h64 h78 h91 h96 h103 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s35876 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,Z7439,(R u1 Z4 1)⟩,⟨Z739,(R Z4870 u78 78),Z739,Z739⟩,⟨(R u27 Z1564 27),(R Z5765 u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6890,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3982 u78 78),Z7637,(R u68 Z171 68)⟩,⟨Z970,(R (R Z5009 u103 103) u124 124),Z970,Z970⟩,⟨Z1787,Z6170,Z1787,Z1787⟩,⟨(R u53 Z2726 53),Z7042,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4258,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1128,Z5230,Z1128,Z1128⟩,⟨Z1971,Z6510,Z1971,Z1971⟩,⟨(R u121 Z2937 121),Z7146,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4733 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1329,(R Z5533 u103 103),Z1329,Z1329⟩,⟨Z2185,(R Z6760 u46 46),Z2185,Z2185⟩,⟨Z3417,Z7320,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3753,Z7461,(R u65 Z23 65)⟩,⟨(R (R Z784 u32 32) u48 48),Z4909,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5832 u120 120) u124 124),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6919,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4040 u78 78) u124 124),Z7673,(R u65 Z218 65)⟩,⟨(R u68 Z1016 68),(R (R Z5051 u120 120) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),Z6253,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7066 u52 52),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4388,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1175,(R Z5273 u120 120),Z1175,Z1175⟩,⟨Z2042,(R Z6562 u52 52),Z2042,Z2042⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7191,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z641,(R Z4759 u78 78),Z641,Z641⟩,⟨(R u27 Z1358 27),Z5560,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2230,Z6784,Z2230,Z2230⟩,⟨Z3488,Z7356,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R Z7499 u52 52),(R u68 (R u65 Z62 65) 68)⟩,⟨Z882,Z4932,Z882,Z882⟩,⟨Z1659,(R Z6016 u46 46),Z1659,Z1659⟩,⟨Z2608,Z6952,Z2608,Z2608⟩⟩,⟨⟨Z277,Z4088,(R Z7737 u46 46),Z277⟩,⟨(R u117 Z1065 117),(R Z5112 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),Z6314,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),Z7087,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4518 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1216 96),(R Z5329 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2117 121),Z6713,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7223 u46 46),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z664,(R Z4789 u78 78),Z664,Z664⟩,⟨(R Z1469 u61 61),(R Z5668 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2270,Z6819,Z2270,Z2270⟩,⟨Z3548,(R (R Z7393 u46 46) u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R Z7576 u52 52),(R u4 Z154 4)⟩,⟨Z913,(R Z4975 u120 120),Z913,Z913⟩,⟨Z1736,(R Z6094 u52 52),Z1736,Z1736⟩,⟨Z2660,Z6994,Z2660,Z2660⟩⟩,⟨⟨(R Z332 u103 103),Z4169,(R (R Z7813 u46 46) u52 52),(R Z332 u103 103)⟩,⟨Z1107,(R Z5169 u124 124),Z1107,Z1107⟩,⟨(R Z1948 u46 46),(R Z6394 u52 52),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7118,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4592,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1299,(R Z5379 u124 124),Z1299,Z1299⟩,⟨Z2163,Z6735,Z2163,Z2163⟩,⟨Z3355,(R Z7261 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u47 Z715 47),(R Z4839 u78 78),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1505,(R Z5719 u103 103),Z1505,Z1505⟩,⟨(R Z2347 u111 111),Z6850,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3635,Z7417,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,Z7445,(R u1 Z9 1)⟩,⟨Z748,(R Z4878 u78 78),Z748,Z748⟩,⟨(R u63 Z1568 63),Z5791,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6894,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨Z175,(R Z3988 u78 78),Z7644,Z175⟩,⟨(R u4 Z982 4),(R Z5017 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1791,Z6193,Z1791,Z1791⟩,⟨(R u53 Z2735 53),Z7048,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4278,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1134,Z5248,Z1134,Z1134⟩,⟨Z1975,Z6537,Z1975,Z1975⟩,⟨(R u121 Z2941 121),(R Z7154 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4739 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1335,(R (R Z5538 u103 103) u120 120),Z1335,Z1335⟩,⟨Z2189,Z6767,Z2189,Z2189⟩,⟨Z3424,(R Z7328 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7466 u52 52),(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z804 96) 112),Z4915,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5966,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2582 u52 52),(R Z6928 u46 46),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z242,Z4055,Z7688,Z242⟩,⟨(R u53 Z1030 53),(R Z5070 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1848 68),Z6270,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z7071,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4406 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1179,Z5280,Z1179,Z1179⟩,⟨(R u112 Z2067 112),Z6602,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2981 121),Z7195,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4765 u78 78) u124 124),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5572,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R Z2238 u111 111),(R Z6789 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3495,Z7362,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R Z7510 u52 52),(R u4 (R u1 Z89 1) 4)⟩,⟨Z889,Z4940,Z889,Z889⟩,⟨(R u65 Z1692 65),Z6038,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6961,Z2613,Z2613⟩⟩,⟨⟨Z290,(R Z4106 u120 120),Z7749,Z290⟩,⟨Z1079,(R Z5134 u120 120),Z1079,Z1079⟩,⟨(R u53 Z1888 53),Z6326,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2806,Z7095,Z2806,Z2806⟩⟩,⟨⟨(R Z492 u78 78),(R Z4530 u103 103),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1235,(R Z5336 u120 120),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7233,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4794 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1473 u61 61),(R Z5677 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u112 Z2281 112),Z6829,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3575,Z7401,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R Z7584 u46 46),(R u4 Z158 4)⟩,⟨Z917,Z4993,Z917,Z917⟩,⟨Z1746,Z6114,Z1746,Z1746⟩,⟨Z2665,Z7009,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),Z4197,(R Z7835 u52 52),(R u4 Z339 4)⟩,⟨Z1114,(R (R Z5187 u120 120) u124 124),Z1114,Z1114⟩,⟨Z1955,(R Z6442 u52 52),Z1955,Z1955⟩,⟨(R u57 Z2917 57),(R Z7126 u52 52),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4610 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1310,(R Z5393 u120 120),Z1310,Z1310⟩,⟨Z2173,Z6739,Z2173,Z2173⟩,⟨Z3375,Z7293,Z3375,Z3375⟩⟩,⟨⟨Z719,(R (R Z4845 u78 78) u120 120),Z719,Z719⟩,⟨(R u62 Z1509 62),(R Z5726 u103 103),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u112 Z2385 112),Z6863,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3642,Z7423,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3730,(R Z7449 u46 46),(R u1 Z13 1)⟩,⟨(R Z755 u111 111),(R (R Z4890 u78 78) u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5804 u124 124),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6902,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4008 u78 78) u103 103),(R Z7648 u46 46),(R u1 Z186 1)⟩,⟨(R u68 Z1002 68),(R Z5025 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z6213,Z1805,Z1805⟩,⟨(R u117 Z2739 117),Z7055,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z4294,Z387,Z387⟩,⟨Z1151,(R Z5258 u103 103),Z1151,Z1151⟩,⟨(R u47 Z1986 47),Z6545,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2945 121),Z7175,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z602,(R Z4743 u78 78),Z602,Z602⟩,⟨Z1339,Z5545,Z1339,Z1339⟩,⟨Z2198,Z6773,Z2198,Z2198⟩,⟨Z3430,Z7337,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R Z7472 u52 52),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4921,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1646 96),Z5989,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2599,Z6936,Z2599,Z2599⟩⟩,⟨⟨Z250,Z4060,(R Z7695 u52 52),Z250⟩,⟨(R u53 Z1041 53),Z5080,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),(R Z6286 u52 52),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z7075,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z453,Z4475,Z453,Z453⟩,⟨Z1186,Z5287,Z1186,Z1186⟩,⟨(R u57 Z2086 57),(R Z6638 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7200 u52 52),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z651,(R Z4776 u78 78),Z651,Z651⟩,⟨(R u27 Z1398 27),(R Z5578 u124 124),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2242,Z6798,Z2242,Z2242⟩,⟨Z3505,(R Z7366 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,Z7525,(R u68 (R u65 Z115 65) 68)⟩,⟨Z895,(R Z4948 u120 120),Z895,Z895⟩,⟨Z1706,Z6050,Z1706,Z1706⟩,⟨Z2644,(R Z6967 u46 46),Z2644,Z2644⟩⟩,⟨⟨Z306,Z4122,(R Z7787 u46 46),Z306⟩,⟨Z1090,(R Z5142 u103 103),Z1090,Z1090⟩,⟨(R u117 Z1914 117),(R Z6336 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),Z7101,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z520,(R (R Z4542 u103 103) u124 124),Z520,Z520⟩,⟨(R u121 Z1268 121),(R Z5359 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,Z6725,Z2138,Z2138⟩,⟨Z3323,(R Z7246 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z707,(R (R Z4815 u78 78) u103 103),Z707,Z707⟩,⟨Z1485,(R Z5694 u120 120),Z1485,Z1485⟩,⟨Z2313,Z6839,Z2313,Z2313⟩,⟨Z3594,(R Z7407 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,Z7592,(R u68 Z163 68)⟩,⟨Z947,(R Z4998 u120 120),Z947,Z947⟩,⟨Z1760,Z6130,Z1760,Z1760⟩,⟨(R (R Z2714 u120 120) u124 124),Z7017,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4214,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1120,(R Z5204 u120 120),Z1120,Z1120⟩,⟨Z1962,Z6456,Z1962,Z1962⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),Z7132,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4638 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1316,Z5522,Z1316,Z1316⟩,⟨Z2177,(R Z6744 u46 46),Z2177,Z2177⟩,⟨Z3384,Z7297,Z3384,Z3384⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4851 u78 78) u103 103),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u62 Z1519 62),(R Z5738 u103 103),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z6870 u46 46),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3651,Z7427,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7455,(R u1 Z18 1)⟩,⟨(R Z779 u32 32),(R (R (R Z4898 u78 78) u120 120) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1587 96),(R Z5824 u120 120),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6910,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4029 u78 78),Z7661,(R u65 Z208 65)⟩,⟨(R u68 Z1010 68),Z5042,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1817 u103 103),(R Z6226 u52 52),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2743 117),Z7059,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4378 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1163,(R (R Z5264 u103 103) u120 120),Z1163,Z1163⟩,⟨Z2031,(R Z6553 u46 46),Z2031,Z2031⟩,⟨(R u57 Z2949 57),(R Z7184 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z637,(R Z4752 u78 78),Z637,Z637⟩,⟨(R u27 Z1346 27),Z5553,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2219,Z6780,Z2219,Z2219⟩,⟨Z3470,Z7347,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R Z7479 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z854 65),Z4927,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6002,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2604,Z6941,Z2604,Z2604⟩⟩,⟨⟨Z264,(R Z4077 u103 103),Z7707,Z264⟩,⟨(R u117 Z1058 117),Z5107,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z6306,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R Z7080 u52 52),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z464,(R Z4498 u120 120),Z464,Z464⟩,⟨(R Z1207 u32 32),(R Z5299 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2100 57),(R Z6666 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7217,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z657,(R (R Z4781 u78 78) u124 124),Z657,Z657⟩,⟨(R u96 Z1432 96),(R Z5658 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2266,Z6809,Z2266,Z2266⟩,⟨Z3534,(R Z7379 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,Z7568,(R u4 Z147 4)⟩,⟨Z903,Z4970,Z903,Z903⟩,⟨Z1724,Z6062,Z1724,Z1724⟩,⟨Z2648,Z6976,Z2648,Z2648⟩⟩,⟨⟨Z321,Z4150,(R Z7799 u46 46),Z321⟩,⟨Z1100,(R Z5154 u124 124),Z1100,Z1100⟩,⟨Z1925,Z6358,Z1925,Z1925⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7109,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R Z540 u91 91),Z4570,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1280 121),(R (R Z5369 u103 103) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),Z6731,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,Z7252,Z3341,Z3341⟩⟩,⟨⟨Z711,(R Z4820 u78 78),Z711,Z711⟩,⟨Z1497,(R Z5711 u103 103),Z1497,Z1497⟩,⟨(R Z2342 u111 111),Z6843,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3620,Z7413,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3959 u120 120),(R Z7616 u52 52),(R u68 Z167 68)⟩,⟨Z966,(R Z5004 u103 103),Z966,Z966⟩,⟨Z1764,Z6150,Z1764,Z1764⟩,⟨(R u53 Z2721 53),(R Z7025 u52 52),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4232,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1124,Z5225,Z1124,Z1124⟩,⟨Z1967,(R Z6486 u52 52),Z1967,Z1967⟩,⟨(R u121 Z2933 121),Z7139,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4693 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1322,Z5527,Z1322,Z1322⟩,⟨Z2181,Z6751,Z2181,Z2181⟩,⟨Z3390,Z7302,Z3390,Z3390⟩⟩,⟨⟨Z733,(R Z4860 u78 78),Z733,Z733⟩,⟨Z1531,Z5753,Z1531,Z1531⟩,⟨(R u63 (R u47 Z2420 47) 63),Z6885,(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3689,(R Z7432 u52 52),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R Z7440 u46 46),(R u1 Z5 1)⟩,⟨Z742,(R (R Z4872 u78 78) u120 120),Z742,Z742⟩,⟨(R u27 Z1565 27),(R Z5776 u124 124),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u112 Z2493 112),Z6891,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3984 u78 78),(R Z7639 u46 46),(R u68 Z172 68)⟩,⟨(R u4 Z973 4),Z5012,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,Z6172,Z1788,Z1788⟩,⟨(R u53 Z2728 53),Z7043,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4266,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1129,(R Z5231 u120 120),Z1129,Z1129⟩,⟨Z1972,Z6514,Z1972,Z1972⟩,⟨(R u121 Z2938 121),Z7147,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4734 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1330,(R Z5534 u103 103),Z1330,Z1330⟩,⟨Z2186,(R Z6762 u52 52),Z2186,Z2186⟩,⟨Z3418,Z7321,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,Z7462,(R u65 Z24 65)⟩,⟨(R u96 Z790 96),(R Z4910 u103 103),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1637 96),(R Z5853 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6920,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4052,(R Z7674 u46 46),(R u65 Z219 65)⟩,⟨Z1018,Z5059,Z1018,Z1018⟩,⟨(R u4 Z1831 4),Z6254,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z7068,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4390,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1176,(R Z5274 u124 124),Z1176,Z1176⟩,⟨Z2046,Z6578,Z2046,Z2046⟩,⟨(R u57 Z2954 57),Z7192,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z644,(R Z4760 u78 78),Z644,Z644⟩,⟨(R (R u27 Z1363 27) u59 59),Z5561,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨Z2235,Z6786,Z2235,Z2235⟩,⟨Z3489,Z7357,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,Z7502,(R u68 (R u65 Z63 65) 68)⟩,⟨Z885,(R Z4933 u120 120),Z885,Z885⟩,⟨(R u1 Z1663 1),(R Z6022 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R Z6957 u52 52),Z2609,Z2609⟩⟩,⟨⟨(R Z279 u78 78),Z4092,Z7742,(R Z279 u78 78)⟩,⟨(R u117 Z1067 117),(R Z5127 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1877 53),Z6316,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2786 117),Z7088,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4519 u103 103),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1219 96),Z5331,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2119 121),Z6716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7225 u52 52),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z666,(R Z4790 u78 78),Z666,Z666⟩,⟨(R Z1470 u61 61),(R Z5669 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u112 Z2273 112),Z6820,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3550,Z7398,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,Z7578,(R u4 Z155 4)⟩,⟨Z914,(R Z4976 u124 124),Z914,Z914⟩,⟨Z1738,Z6102,Z1738,Z1738⟩,⟨Z2661,(R Z6997 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R Z333 u103 103),(R Z4174 u120 120),(R Z7819 u46 46),(R Z333 u103 103)⟩,⟨Z1108,(R Z5179 u120 120),Z1108,Z1108⟩,⟨(R Z1949 u46 46),Z6409,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7122,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z546,Z4598,Z546,Z546⟩,⟨Z1300,Z5382,Z1300,Z1300⟩,⟨Z2164,Z6736,Z2164,Z2164⟩,⟨Z3357,(R Z7263 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z716,(R Z4840 u78 78),Z716,Z716⟩,⟨Z1506,(R Z5720 u103 103),Z1506,Z1506⟩,⟨(R u112 Z2375 112),(R Z6852 u46 46),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3637,Z7418,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,Z7446,(R u1 Z10 1)⟩,⟨Z752,(R (R Z4879 u78 78) u120 120),Z752,Z752⟩,⟨(R u63 Z1569 63),(R Z5792 u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6896,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3994 u78 78),Z7645,(R u1 Z176 1)⟩,⟨(R u4 Z984 4),(R Z5018 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1793,Z6194,Z1793,Z1793⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7049 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z378 68),Z4282,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1135,Z5250,Z1135,Z1135⟩,⟨Z1976,Z6538,Z1976,Z1976⟩,⟨(R u121 Z2942 121),(R Z7159 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4740 u78 78) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1336,(R (R Z5539 u103 103) u124 124),Z1336,Z1336⟩,⟨(R u47 Z2190 47),Z6768,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z3425,(R Z7330 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7468,(R u65 Z29 65)⟩,⟨Z811,Z4916,Z811,Z811⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5970,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2585,Z6933,Z2585,Z2585⟩⟩,⟨⟨Z243,Z4056,Z7691,Z243⟩,⟨(R u53 Z1032 53),Z5074,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z6274,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,Z7072,Z2753,Z2753⟩⟩,⟨⟨Z436,(R Z4408 u120 120),Z436,Z436⟩,⟨Z1180,(R Z5281 u120 120),Z1180,Z1180⟩,⟨(R u112 Z2071 112),(R Z6622 u52 52),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2982 121),Z7196,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4770 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1394,(R Z5573 u120 120),Z1394,Z1394⟩,⟨Z2239,(R Z6791 u52 52),Z2239,Z2239⟩,⟨Z3496,Z7363,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,Z7516,(R u4 (R u1 Z90 1) 4)⟩,⟨Z891,(R Z4941 u103 103),Z891,Z891⟩,⟨(R u65 Z1694 65),Z6040,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6963,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩⟩,⟨⟨Z302,(R Z4108 u120 120),(R (R Z7764 u46 46) u52 52),Z302⟩,⟨Z1082,(R Z5135 u124 124),Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z6330,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z7096,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,(R Z4533 u103 103),Z493,Z493⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5337 u124 124),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 Z2126 121),Z6721,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7238,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4795 u78 78) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1476,Z5682,Z1476,Z1476⟩,⟨(R Z2292 u124 124),Z6834,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3585,Z7402,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R Z7586 u52 52),(R u68 Z160 68)⟩,⟨(R u27 Z935 27),Z4994,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1749,Z6124,Z1749,Z1749⟩,⟨Z2695,Z7010,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z340 4),Z4198,(R (R Z7838 u46 46) u52 52),(R u4 Z340 4)⟩,⟨Z1115,Z5194,Z1115,Z1115⟩,⟨Z1957,Z6450,Z1957,Z1957⟩,⟨(R u57 Z2918 57),Z7128,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4626,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1311,(R Z5394 u124 124),Z1311,Z1311⟩,⟨Z2174,Z6740,Z2174,Z2174⟩,⟨Z3376,Z7294,Z3376,Z3376⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4846 u78 78) u124 124),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u62 Z1510 62),(R Z5727 u103 103),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2399 u78 78) u126 126),Z6864,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3644,Z7424,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R Z7451 u52 52),(R u1 Z14 1)⟩,⟨(R Z756 u111 111),(R (R Z4891 u78 78) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u63 Z1573 63),(R Z5808 u124 124),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6904,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4010 u78 78),(R Z7650 u52 52),(R u65 Z202 65)⟩,⟨(R u68 Z1004 68),(R Z5026 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1813 u103 103),Z6214,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2740 117),Z7056,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4298 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1158,(R Z5259 u103 103),Z1158,Z1158⟩,⟨(R u47 Z1995 47),Z6546,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2946,Z7178,Z2946,Z2946⟩⟩,⟨⟨Z603,(R Z4746 u78 78),Z603,Z603⟩,⟨Z1340,(R Z5547 u120 120),Z1340,Z1340⟩,⟨(R u47 Z2207 47),Z6774,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3441,(R Z7339 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7474,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4923,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5990,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2600,Z6937,Z2600,Z2600⟩⟩,⟨⟨Z251,Z4066,Z7699,Z251⟩,⟨(R u53 Z1043 53),(R Z5084 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z6294,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),Z7076,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z459,Z4478,Z459,Z459⟩,⟨Z1195,(R Z5288 u120 120),Z1195,Z1195⟩,⟨(R u57 Z2089 57),(R Z6646 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3073 u52 52) u59 59) u64 64),Z7202,(R (R (R Z3073 u52 52) u59 59) u64 64),(R (R (R Z3073 u52 52) u59 59) u64 64)⟩⟩,⟨⟨Z653,(R Z4778 u78 78),Z653,Z653⟩,⟨Z1409,(R (R Z5581 u120 120) u124 124),Z1409,Z1409⟩,⟨Z2245,Z6800,Z2245,Z2245⟩,⟨Z3527,Z7372,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R Z7527 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z897,(R Z4949 u124 124),Z897,Z897⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨Z2645,Z6972,Z2645,Z2645⟩⟩,⟨⟨Z309,Z4126,(R (R Z7792 u46 46) u52 52),Z309⟩,⟨Z1095,(R (R Z5145 u103 103) u124 124),Z1095,Z1095⟩,⟨(R u117 Z1917 117),(R Z6342 u52 52),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z7103 u46 46),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z523,Z4554,Z523,Z523⟩,⟨(R u121 Z1270 121),(R Z5364 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,Z6726,Z2140,Z2140⟩,⟨Z3331,Z7248,Z3331,Z3331⟩⟩,⟨⟨Z708,(R Z4816 u78 78),Z708,Z708⟩,⟨Z1487,(R (R Z5702 u120 120) u124 124),Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),Z6840,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3595,(R Z7409 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,(R Z7593 u46 46),(R u68 Z164 68)⟩,⟨Z950,(R Z4999 u124 124),Z950,Z950⟩,⟨Z1761,Z6132,Z1761,Z1761⟩,⟨(R Z2716 u124 124),(R Z7018 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4218,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1121,(R Z5205 u124 124),Z1121,Z1121⟩,⟨Z1963,Z6470,Z1963,Z1963⟩,⟨(R u121 Z2930 121),(R Z7133 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4673,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1317,Z5523,Z1317,Z1317⟩,⟨Z2178,(R Z6746 u52 52),Z2178,Z2178⟩,⟨Z3385,Z7298,Z3385,Z3385⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4853 u78 78) u103 103),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u62 Z1520 62),(R (R Z5740 u103 103) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u47 Z2416 47),(R Z6874 u46 46),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3674,Z7428,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z7456,(R u65 Z20 65)⟩,⟨(R Z780 u48 48),Z4904,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1593,(R Z5825 u124 124),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6913 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4034 u78 78) u120 120),Z7662,(R u65 Z212 65)⟩,⟨(R u68 Z1012 68),(R Z5043 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,Z6234,Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z7062,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4380 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1169,(R (R Z5265 u103 103) u124 124),Z1169,Z1169⟩,⟨Z2033,(R Z6554 u46 46),Z2033,Z2033⟩,⟨(R u57 Z2950 57),(R Z7186 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z638,(R Z4754 u78 78),Z638,Z638⟩,⟨(R u27 Z1347 27),Z5554,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2223,Z6781,Z2223,Z2223⟩,⟨Z3471,(R Z7349 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R Z7481 u52 52),(R u4 (R u1 Z37 1) 4)⟩,⟨Z859,Z4928,Z859,Z859⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6006,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2605,(R Z6942 u46 46),Z2605,Z2605⟩⟩,⟨⟨Z270,(R Z4080 u103 103),Z7718,Z270⟩,⟨(R u117 Z1059 117),Z5109,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z6309,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7082,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z466,(R Z4502 u124 124),Z466,Z466⟩,⟨(R Z1208 u32 32),(R Z5300 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2102 57),(R Z6674 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7219,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z658,(R Z4785 u78 78),Z658,Z658⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5659 u103 103) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2267 u48 48),Z6813,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3540,(R Z7384 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,Z7570,(R u4 Z150 4)⟩,⟨Z905,Z4971,Z905,Z905⟩,⟨Z1729,Z6066,Z1729,Z1729⟩,⟨Z2649,(R Z6978 u46 46),Z2649,Z2649⟩⟩,⟨⟨Z328,Z4154,(R Z7801 u52 52),Z328⟩,⟨Z1101,Z5157,Z1101,Z1101⟩,⟨Z1937,Z6361,Z1937,Z1937⟩,⟨(R u53 Z2822 53),Z7111,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z541,(R Z4574 u120 120),Z541,Z541⟩,⟨(R Z1282 u91 91),(R (R Z5370 u103 103) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2159 u46 46),Z6732,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,(R Z7253 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4822 u78 78) u120 120),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1498,(R (R Z5713 u103 103) u120 120),Z1498,Z1498⟩,⟨(R Z2344 u111 111),(R Z6844 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3625,Z7414,Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3974 u78 78),Z7618,(R u68 Z168 68)⟩,⟨(R Z967 u91 91),(R Z5006 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,(R Z6154 u46 46),Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R (R Z7032 u46 46) u52 52),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4233,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1125,Z5226,Z1125,Z1125⟩,⟨Z1968,Z6493,Z1968,Z1968⟩,⟨(R u121 Z2934 121),(R Z7141 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4697 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1325,(R Z5528 u120 120),Z1325,Z1325⟩,⟨Z2182,Z6752,Z2182,Z2182⟩,⟨Z3412,(R Z7303 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z734,(R (R Z4864 u78 78) u120 120),Z734,Z734⟩,⟨(R u96 Z1537 96),(R Z5758 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u63 (R u47 Z2421 47) 63),Z6886,(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,⟨Z3691,Z7434,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R Z7442 u52 52),(R u1 Z7 1)⟩,⟨Z743,(R (R Z4873 u78 78) u124 124),Z743,Z743⟩,⟨(R u63 (R u27 Z1566 27) 63),(R (R Z5783 u120 120) u124 124),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6892,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3986 u78 78),(R Z7641 u52 52),(R u68 Z173 68)⟩,⟨(R u4 Z976 4),Z5013,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,Z6174,Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z7044,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4270 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1131,(R Z5232 u124 124),Z1131,Z1131⟩,⟨Z1973,(R Z6526 u52 52),Z1973,Z1973⟩,⟨(R u121 Z2939 121),(R Z7148 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4735 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1331,(R Z5536 u103 103),Z1331,Z1331⟩,⟨Z2187,Z6764,Z2187,Z2187⟩,⟨Z3420,Z7323,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,Z7463,(R u65 Z25 65)⟩,⟨(R u96 Z792 96),Z4912,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1638 96),Z5914,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2560,Z6922,Z2560,Z2560⟩⟩,⟨⟨Z225,Z4053,(R Z7676 u52 52),Z225⟩,⟨Z1023,Z5065,Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z6260,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),Z7069,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4391,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,Z5277,Z1177,Z1177⟩,⟨(R Z2052 u48 48),(R Z6586 u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2955 57),Z7193,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z645,(R Z4763 u78 78),Z645,Z645⟩,⟨(R (R u27 Z1364 27) u59 59),(R Z5562 u120 120),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨(R Z2236 u111 111),Z6787,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3491,(R Z7358 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,Z7506,(R u68 (R u65 Z64 65) 68)⟩,⟨Z887,(R Z4934 u124 124),Z887,Z887⟩,⟨Z1680,Z6030,Z1680,Z1680⟩,⟨Z2610,Z6959,Z2610,Z2610⟩⟩,⟨⟨(R Z280 u78 78),Z4101,Z7743,(R Z280 u78 78)⟩,⟨(R u117 Z1069 117),Z5128,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),Z6318,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),(R Z7091 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z490,(R Z4520 u103 103),Z490,Z490⟩,⟨(R u96 Z1222 96),Z5332,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2121 121),Z6718,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7228,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z669,(R Z4791 u78 78),Z669,Z669⟩,⟨(R Z1471 u61 61),Z5672,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u112 Z2275 112),Z6823,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3566,Z7399,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,Z7581,(R u4 Z156 4)⟩,⟨Z915,(R Z4991 u103 103),Z915,Z915⟩,⟨Z1743,Z6106,Z1743,Z1743⟩,⟨Z2662,(R Z6999 u52 52),Z2662,Z2662⟩⟩,⟨⟨Z334,(R Z4178 u124 124),(R Z7821 u52 52),Z334⟩,⟨Z1110,(R Z5180 u124 124),Z1110,Z1110⟩,⟨Z1951,Z6410,Z1951,Z1951⟩,⟨(R Z2883 u64 64),Z7123,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4606 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1302,(R Z5386 u120 120),Z1302,Z1302⟩,⟨Z2166,Z6737,Z2166,Z2166⟩,⟨Z3359,Z7267,Z3359,Z3359⟩⟩,⟨⟨Z717,(R Z4841 u78 78),Z717,Z717⟩,⟨(R u62 Z1507 62),(R (R Z5721 u103 103) u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u112 Z2376 112),(R Z6854 u52 52),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3639,(R Z7419 u46 46),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,Z7447,(R u1 Z11 1)⟩,⟨(R Z753 u111 111),(R (R Z4880 u78 78) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u27 Z1570 27),(R Z5793 u124 124),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u112 Z2498 112),(R Z6897 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3996 u78 78),Z7646,(R u1 Z180 1)⟩,⟨(R u4 Z987 4),Z5021,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1794,Z6206,Z1794,Z1794⟩,⟨(R u117 Z2737 117),(R Z7051 u52 52),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4290,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1137,Z5252,Z1137,Z1137⟩,⟨(R u47 Z1982 47),Z6541,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2943 121),(R (R Z7168 u46 46) u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z595,(R Z4741 u78 78),Z595,Z595⟩,⟨Z1337,Z5542,Z1337,Z1337⟩,⟨(R u47 Z2194 47),Z6769,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3427,Z7333,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7469,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4917 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1644 96),Z5982,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2597,Z6934,Z2597,Z2597⟩⟩,⟨⟨Z248,Z4058,Z7692,Z248⟩,⟨(R u53 Z1033 53),(R Z5077 u103 103),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1853 68),(R Z6278 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z7073,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z440,(R Z4410 u124 124),Z440,Z440⟩,⟨Z1181,(R Z5282 u124 124),Z1181,Z1181⟩,⟨(R (R Z2079 u103 103) u120 120),Z6630,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7197,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4773 u78 78) u103 103),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u27 Z1396 27),(R Z5574 u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2240 u111 111),Z6795,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3498,Z7364,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R Z7518 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z892,Z4943,Z892,Z892⟩,⟨(R u65 Z1698 65),Z6042,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2635 u52 52) u59 59),Z6964,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩⟩,⟨⟨Z303,(R Z4110 u124 124),Z7771,Z303⟩,⟨Z1087,(R Z5139 u103 103),Z1087,Z1087⟩,⟨(R u117 Z1905 117),(R Z6333 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7097,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4538 u103 103) u120 120),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u57 Z1242 57),Z5353,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6722,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,Z7242,Z3317,Z3317⟩⟩,⟨⟨Z705,(R (R Z4796 u78 78) u124 124),Z705,Z705⟩,⟨Z1479,(R Z5683 u120 120),Z1479,Z1479⟩,⟨Z2295,(R Z6835 u46 46),Z2295,Z2295⟩,⟨Z3589,Z7405,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,Z7588,(R u68 Z161 68)⟩,⟨Z940,Z4996,Z940,Z940⟩,⟨Z1750,Z6126,Z1750,Z1750⟩,⟨Z2696,(R Z7014 u52 52),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z4199,(R (R Z7844 u46 46) u52 52),(R u4 Z341 4)⟩,⟨Z1116,(R Z5197 u103 103),Z1116,Z1116⟩,⟨Z1959,Z6453,Z1959,Z1959⟩,⟨(R u57 Z2926 57),Z7129,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4629,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1312,(R (R Z5412 u120 120) u124 124),Z1312,Z1312⟩,⟨Z2175,Z6742,Z2175,Z2175⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4849 u78 78) u103 103),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1517,(R (R Z5728 u103 103) u120 120),Z1517,Z1517⟩,⟨(R u47 Z2412 47),(R Z6865 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3645,Z7425,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,Z7453,(R u1 Z15 1)⟩,⟨(R Z757 u111 111),(R (R Z4894 u78 78) u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u96 Z1581 96),(R (R Z5811 u120 120) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6907,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4017 u78 78),Z7654,(R u65 Z206 65)⟩,⟨(R u68 Z1006 68),(R Z5032 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1814 u103 103),(R Z6217 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2741 117),Z7057,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4302 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1160,(R Z5260 u103 103),Z1160,Z1160⟩,⟨Z2000,Z6549,Z2000,Z2000⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7179,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4747 u78 78) u120 120),Z609,Z609⟩,⟨(R u27 Z1342 27),(R Z5548 u124 124),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R Z2213 u59 59),(R Z6775 u46 46),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3456,Z7343,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R Z7475 u46 46),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4925,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5992,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2601,Z6939,Z2601,Z2601⟩⟩,⟨⟨Z254,Z4068,(R Z7701 u46 46),Z254⟩,⟨(R u117 Z1053 117),(R Z5104 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),Z6298,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7077,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z461,Z4482,Z461,Z461⟩,⟨Z1198,(R Z5289 u124 124),Z1198,Z1198⟩,⟨(R u57 Z2095 57),Z6654,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3074 u52 52) u59 59) u64 64),Z7215,(R (R (R Z3074 u52 52) u59 59) u64 64),(R (R (R Z3074 u52 52) u59 59) u64 64)⟩⟩,⟨⟨Z654,(R Z4779 u78 78),Z654,Z654⟩,⟨(R Z1420 u32 32),(R Z5654 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2258,(R Z6802 u46 46),Z2258,Z2258⟩,⟨Z3530,(R Z7373 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R Z7553 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z899,Z4967,Z899,Z899⟩,⟨Z1718,Z6058,Z1718,Z1718⟩,⟨Z2646,Z6973,Z2646,Z2646⟩⟩,⟨⟨Z310,Z4134,Z7797,Z310⟩,⟨Z1097,Z5149,Z1097,Z1097⟩,⟨(R Z1919 u103 103),(R Z6344 u52 52),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2819 53),Z7107,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z526,Z4566,Z526,Z526⟩,⟨(R u121 Z1271 121),(R Z5365 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,(R Z6727 u46 46),Z2151,Z2151⟩,⟨Z3333,Z7250,Z3333,Z3333⟩⟩,⟨⟨(R u47 Z709 47),(R Z4817 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1495,(R Z5708 u103 103),Z1495,Z1495⟩,⟨Z2328,Z6841,Z2328,Z2328⟩,⟨Z3596,Z7411,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,Z7599,(R u68 Z165 68)⟩,⟨Z956,(R Z5002 u103 103),Z956,Z956⟩,⟨Z1762,Z6142,Z1762,Z1762⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7020 u52 52),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z4222,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1122,Z5223,Z1122,Z1122⟩,⟨Z1965,(R Z6478 u46 46),Z1965,Z1965⟩,⟨(R u121 Z2931 121),(R Z7135 u52 52),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4678 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1319,Z5524,Z1319,Z1319⟩,⟨Z2179,Z6748,Z2179,Z2179⟩,⟨Z3386,Z7299,Z3386,Z3386⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 Z1527 96),(R (R Z5743 u103 103) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u63 (R u47 Z2417 47) 63),(R Z6876 u52 52),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3675,Z7429,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7457 u46 46),(R u65 Z21 65)⟩,⟨(R (R Z781 u32 32) u48 48),Z4905,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5828 u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6915 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4036 u78 78) u120 120),(R Z7665 u52 52),(R u65 Z213 65)⟩,⟨(R u68 Z1013 68),(R Z5044 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),Z6236,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7063,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4382,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1172,Z5269,Z1172,Z1172⟩,⟨Z2034,(R Z6556 u46 46),Z2034,Z2034⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7189,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z639,(R (R Z4757 u78 78) u103 103),Z639,Z639⟩,⟨(R u27 Z1349 27),(R Z5555 u120 120),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2224,Z6782,Z2224,Z2224⟩,⟨Z3472,(R Z7351 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R (R Z7484 u46 46) u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,Z4929,Z864,Z864⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6010,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2606,(R Z6944 u52 52),Z2606,Z2606⟩⟩,⟨⟨(R Z275 u78 78),Z4084,(R Z7719 u46 46),(R Z275 u78 78)⟩,⟨(R u117 Z1062 117),Z5110,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1865,Z6310,Z1865,Z1865⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7084,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z476,(R Z4504 u124 124),Z476,Z476⟩,⟨(R u96 Z1210 96),(R Z5303 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2112 121),(R Z6682 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7220,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z660,(R Z4787 u78 78),Z660,Z660⟩,⟨Z1447,(R (R Z5660 u103 103) u124 124),Z1447,Z1447⟩,⟨(R Z2268 u48 48),(R Z6814 u46 46),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3546,(R Z7388 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,Z7572,(R u4 Z152 4)⟩,⟨Z908,Z4973,Z908,Z908⟩,⟨Z1734,Z6078,Z1734,Z1734⟩,⟨Z2658,(R Z6990 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R Z329 u103 103),Z4158,(R Z7806 u52 52),(R Z329 u103 103)⟩,⟨Z1102,Z5166,Z1102,Z1102⟩,⟨(R Z1945 u46 46),Z6362,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),Z7112,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4578 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1288,Z5374,Z1288,Z1288⟩,⟨(R Z2161 u46 46),Z6733,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,(R Z7255 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z713,(R (R Z4823 u78 78) u124 124),Z713,Z713⟩,⟨Z1499,(R (R Z5714 u103 103) u124 124),Z1499,Z1499⟩,⟨(R Z2345 u111 111),(R Z6846 u52 52),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3632,Z7415,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3976 u78 78),(R (R Z7628 u46 46) u52 52),(R u68 Z169 68)⟩,⟨(R Z968 u91 91),(R Z5007 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1770,(R Z6156 u46 46),Z1770,Z1770⟩,⟨(R u53 Z2724 53),Z7038,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4238 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1126,Z5227,Z1126,Z1126⟩,⟨Z1969,Z6494,Z1969,Z1969⟩,⟨(R u121 Z2935 121),(R Z7143 u52 52),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4710 u120 120) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1326,(R Z5529 u124 124),Z1326,Z1326⟩,⟨Z2183,Z6754,Z2183,Z2183⟩,⟨Z3413,(R Z7305 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z736,(R (R Z4865 u78 78) u124 124),Z736,Z736⟩,⟨(R (R Z1551 u78 78) u126 126),Z5762,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R u47 Z2423 47) u48 48),Z6888,(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩,⟨Z3692,Z7435,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z7444,(R u1 Z8 1)⟩,⟨Z745,(R Z4877 u78 78),Z745,Z745⟩,⟨Z1567,Z5790,Z1567,Z1567⟩,⟨(R u112 Z2495 112),Z6893,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3987 u78 78),Z7643,(R u68 Z174 68)⟩,⟨(R u4 Z978 4),Z5015,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,Z6182,Z1790,Z1790⟩,⟨(R u53 Z2732 53),Z7046,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4274,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1132,(R Z5247 u103 103),Z1132,Z1132⟩,⟨Z1974,Z6533,Z1974,Z1974⟩,⟨(R u121 Z2940 121),(R Z7150 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4737 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1334,(R Z5537 u103 103),Z1334,Z1334⟩,⟨Z2188,Z6766,Z2188,Z2188⟩,⟨Z3422,Z7327,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7464 u46 46),(R u65 Z27 65)⟩,⟨(R u112 (R u96 Z794 96) 112),Z4913,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5958,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2581 u52 52),Z6923,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z228,Z4054,(R (R Z7683 u46 46) u52 52),Z228⟩,⟨(R u53 Z1027 53),(R Z5069 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),Z6266,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z7070,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4398,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1178,Z5279,Z1178,Z1178⟩,⟨(R Z2056 u48 48),(R Z6594 u52 52),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2980 121),Z7194,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4764 u78 78) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u27 Z1365 27) u59 59),(R Z5563 u124 124),(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨(R Z2237 u111 111),Z6788,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3493,(R Z7360 u52 52),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R Z7508 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z888,Z4938,Z888,Z888⟩,⟨(R u65 Z1689 65),Z6034,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6960,Z2611,Z2611⟩⟩,⟨⟨Z281,Z4103,Z7748,Z281⟩,⟨Z1076,Z5132,Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z6322,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z7093 u52 52),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4522 u103 103),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1231 u120 120),Z5335,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2123 121),Z6719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u62 (R Z3184 u46 46) 62) u64 64),Z7232,(R (R u62 (R Z3184 u46 46) 62) u64 64),(R (R u62 (R Z3184 u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4793 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1472 u61 61),(R Z5676 u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u112 Z2279 112),(R Z6825 u46 46),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3570,Z7400,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,Z7582,(R u4 Z157 4)⟩,⟨Z916,Z4992,Z916,Z916⟩,⟨Z1744,Z6110,Z1744,Z1744⟩,⟨Z2663,(R Z7005 u46 46),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z335 4),Z4190,(R (R Z7828 u46 46) u52 52),(R u4 Z335 4)⟩,⟨Z1113,(R Z5184 u124 124),Z1113,Z1113⟩,⟨Z1954,Z6426,Z1954,Z1954⟩,⟨(R u57 Z2916 57),(R Z7124 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4608 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1305,(R Z5387 u124 124),Z1305,Z1305⟩,⟨Z2167,Z6738,Z2167,Z2167⟩,⟨Z3373,(R (R Z7288 u46 46) u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u47 Z718 47),(R Z4843 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1508,(R (R Z5722 u103 103) u124 124),Z1508,Z1508⟩,⟨Z2379,(R Z6861 u52 52),Z2379,Z2379⟩,⟨Z3641,(R Z7421 u52 52),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7448,(R u1 Z12 1)⟩,⟨(R Z754 u111 111),(R Z4889 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z5803 u120 120),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6901,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4006 u78 78) u103 103),Z7647,(R u1 Z182 1)⟩,⟨(R u68 Z999 68),Z5023,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1799,Z6210,Z1799,Z1799⟩,⟨(R u117 Z2738 117),Z7053,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z384,Z4293,Z384,Z384⟩,⟨Z1146,(R Z5254 u120 120),Z1146,Z1146⟩,⟨Z1984,Z6542,Z1984,Z1984⟩,⟨(R u121 Z2944 121),Z7173,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,(R Z4742 u78 78),Z599,Z599⟩,⟨Z1338,Z5543,Z1338,Z1338⟩,⟨(R u47 Z2196 47),Z6770,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3428,Z7334,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R Z7470 u46 46),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4918 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5986,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2598,Z6935,Z2598,Z2598⟩⟩,⟨⟨Z249,Z4059,(R Z7693 u46 46),Z249⟩,⟨(R u53 Z1038 53),Z5079,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R Z6280 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7074,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z452,(R Z4470 u103 103),Z452,Z452⟩,⟨Z1182,Z5286,Z1182,Z1182⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,⟨(R u121 Z3039 121),(R Z7198 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4775 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u27 Z1397 27),(R Z5577 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2241 u111 111),Z6796,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3501,Z7365,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,(R Z7520 u52 52),(R u4 (R u1 Z92 1) 4)⟩,⟨Z894,Z4944,Z894,Z894⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2639 u59 59),Z6966,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨Z304,(R Z4111 u124 124),Z7782,Z304⟩,⟨Z1088,(R Z5140 u103 103),Z1088,Z1088⟩,⟨(R u117 Z1907 117),(R Z6334 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),Z7098,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z515,(R (R Z4539 u103 103) u120 120),Z515,Z515⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5355,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2136,Z6724,Z2136,Z2136⟩,⟨Z3319,(R Z7244 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z706,(R Z4814 u78 78),Z706,Z706⟩,⟨Z1481,(R Z5684 u124 124),Z1481,Z1481⟩,⟨(R u47 Z2308 47),(R Z6837 u52 52),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3591,Z7406,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,Z7591,(R u68 Z162 68)⟩,⟨Z944,Z4997,Z944,Z944⟩,⟨Z1755,Z6129,Z1755,Z1755⟩,⟨(R (R Z2713 u120 120) u124 124),Z7016,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4206,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1119,Z5200,Z1119,Z1119⟩,⟨Z1961,Z6454,Z1961,Z1961⟩,⟨(R u57 Z2928 57),Z7131,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4634 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1313,(R Z5521 u103 103),Z1313,Z1313⟩,⟨Z2176,Z6743,Z2176,Z2176⟩,⟨Z3382,Z7296,Z3382,Z3382⟩⟩,⟨⟨Z722,(R (R Z4850 u78 78) u103 103),Z722,Z722⟩,⟨(R u62 Z1518 62),(R (R Z5729 u103 103) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6869,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3647,Z7426,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,Z7454,(R u1 Z17 1)⟩,⟨Z758,(R (R Z4895 u78 78) u124 124),Z758,Z758⟩,⟨(R u96 Z1582 96),Z5823,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6908,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4018 u78 78),(R Z7656 u46 46),(R u65 Z207 65)⟩,⟨(R u68 Z1008 68),(R Z5033 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,(R Z6218 u46 46),Z1815,Z1815⟩,⟨(R u117 Z2742 117),Z7058,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4374,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1161,(R Z5262 u103 103),Z1161,Z1161⟩,⟨Z2030,Z6550,Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z7181,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z624,(R (R Z4748 u78 78) u124 124),Z624,Z624⟩,⟨(R u27 Z1343 27),Z5551,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2217,(R Z6777 u52 52),Z2217,Z2217⟩,⟨Z3469,Z7344,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3803,(R Z7477 u52 52),Z35⟩,⟨(R u65 Z851 65),(R Z4926 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1649 96),Z5994,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2602,Z6940,Z2602,Z2602⟩⟩,⟨⟨Z257,Z4073,Z7706,Z257⟩,⟨(R u117 Z1056 117),Z5106,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),Z6302,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R Z7078 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z462,Z4493,Z462,Z462⟩,⟨(R Z1203 u32 32),Z5298,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2097 57),(R Z6658 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3075 u59 59) u64 64),Z7216,(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨Z655,(R (R Z4780 u78 78) u120 120),Z655,Z655⟩,⟨(R u96 Z1431 96),(R Z5655 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2264 u48 48),Z6808,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3531,(R Z7375 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R (R Z7562 u46 46) u52 52),(R u68 (R u65 Z118 65) 68)⟩,⟨Z901,(R Z4968 u103 103),Z901,Z901⟩,⟨Z1723,Z6061,Z1723,Z1723⟩,⟨Z2647,Z6975,Z2647,Z2647⟩⟩,⟨⟨Z315,(R Z4146 u103 103),Z7798,Z315⟩,⟨Z1098,Z5151,Z1098,Z1098⟩,⟨Z1924,Z6354,Z1924,Z1924⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7108,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨Z532,Z4569,Z532,Z532⟩,⟨(R u121 Z1279 121),(R Z5368 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2152,(R Z6729 u52 52),Z2152,Z2152⟩,⟨Z3337,Z7251,Z3337,Z3337⟩⟩,⟨⟨Z710,(R Z4818 u78 78),Z710,Z710⟩,⟨Z1496,(R Z5709 u103 103),Z1496,Z1496⟩,⟨Z2330,Z6842,Z2330,Z2330⟩,⟨Z3613,Z7412,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3954,(R Z7601 u46 46),(R u68 Z166 68)⟩,⟨(R Z964 u91 91),(R Z5003 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1763,Z6146,Z1763,Z1763⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7023 u46 46),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z4230,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1123,(R Z5224 u103 103),Z1123,Z1123⟩,⟨Z1966,(R Z6480 u46 46),Z1966,Z1966⟩,⟨(R u121 Z2932 121),Z7137,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4682 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1320,Z5526,Z1320,Z1320⟩,⟨Z2180,Z6749,Z2180,Z2180⟩,⟨Z3388,Z7301,Z3388,Z3388⟩⟩,⟨⟨Z732,(R (R (R Z4856 u78 78) u103 103) u124 124),Z732,Z732⟩,⟨(R u96 Z1528 96),(R (R (R Z5747 u103 103) u120 120) u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R (R Z6879 u46 46) u52 52),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3684,(R Z7430 u46 46),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R Z7459 u52 52),(R u65 Z22 65)⟩,⟨(R (R Z783 u32 32) u48 48),Z4907,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 Z1635 96),(R Z5829 u124 124),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6917,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4038 u78 78) u124 124),(R Z7669 u46 46),(R u65 Z214 65)⟩,⟨(R u68 Z1015 68),(R Z5047 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z6248,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z7064 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4386,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1174,Z5271,Z1174,Z1174⟩,⟨Z2036,(R Z6561 u52 52),Z2036,Z2036⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7190,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z640,(R Z4758 u78 78),Z640,Z640⟩,⟨(R u27 Z1352 27),(R Z5556 u124 124),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2225,Z6783,Z2225,Z2225⟩,⟨Z3475,Z7353,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,Z7491,(R u4 (R u1 Z39 1) 4)⟩,⟨Z879,Z4931,Z879,Z879⟩,⟨(R u96 Z1653 96),(R Z6014 u46 46),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2607,Z6946,Z2607,Z2607⟩⟩,⟨⟨(R Z276 u78 78),Z4086,(R (R Z7728 u46 46) u52 52),(R Z276 u78 78)⟩,⟨(R u117 Z1064 117),(R Z5111 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z6312,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z7085,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z482,(R Z4517 u103 103),Z482,Z482⟩,⟨(R u96 Z1213 96),(R (R Z5307 u120 120) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2115 121),(R (R Z6694 u46 46) u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7221,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4788 u78 78) u103 103),Z663,Z663⟩,⟨Z1453,Z5666,Z1453,Z1453⟩,⟨(R u112 Z2269 112),Z6818,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3547,(R Z7390 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R Z7574 u46 46),(R u4 Z153 4)⟩,⟨Z911,Z4974,Z911,Z911⟩,⟨Z1735,Z6082,Z1735,Z1735⟩,⟨Z2659,Z6992,Z2659,Z2659⟩⟩,⟨⟨(R Z330 u103 103),Z4168,(R Z7810 u52 52),(R Z330 u103 103)⟩,⟨Z1103,(R Z5168 u120 120),Z1103,Z1103⟩,⟨Z1947,Z6378,Z1947,Z1947⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z7114 u46 46),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z544 u91 91),Z4590,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1296,(R Z5378 u120 120),Z1296,Z1296⟩,⟨(R Z2162 u46 46),Z6734,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,Z7259,Z3353,Z3353⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4838 u78 78) u103 103),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1500,(R Z5717 u103 103),Z1500,Z1500⟩,⟨Z2346,Z6848,Z2346,Z2346⟩,⟨Z3633,Z7416,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3978 u78 78),Z7633,(R u68 Z170 68)⟩,⟨(R Z969 u91 91),(R (R Z5008 u103 103) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1771,(R Z6162 u52 52),Z1771,Z1771⟩,⟨(R u53 Z2725 53),Z7041,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4242 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1127,Z5229,Z1127,Z1127⟩,⟨Z1970,Z6501,Z1970,Z1970⟩,⟨(R u121 Z2936 121),Z7145,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4712 u120 120) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1328,(R Z5532 u103 103),Z1328,Z1328⟩,⟨Z2184,Z6755,Z2184,Z2184⟩,⟨Z3415,(R Z7316 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z737,(R Z4868 u78 78),Z737,Z737⟩,⟨Z1553,(R Z5764 u120 120),Z1553,Z1553⟩,⟨(R u112 Z2491 112),Z6889,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3696,Z7438,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35876 ok35876)
