import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s41159 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 8560172043696106668064) (lf 90117)) (node (lf 1368103) (lf 981896874993221639) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 8265060181606887161914) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229124) (lf 124804904730646) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5033385995) (lf 3506497) (lf 990899681972748336) (lf 5033385995)) (node (lf 130304007577741) (lf 1135026961791287386) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 1080976068271833164) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958115) (lf 124809335210040) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 3457383) (lf 1153043564356943952) (lf 14161191059)) (node (lf 103916265447603) (lf 8855247897879028072492) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544182333624451366932) (lf 1135020364117508174) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141303419314353) (lf 1153011673955860492) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12684894357) (lf 94566053412869) (lf 12684894357) (lf 12684894357)) (node (lf 4228325425) (lf 7600896326860307644468) (lf 4228325425) (lf 4228325425)) (node (lf 1843423) (lf 1144037459111116896) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 999920073488187412) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597603) (lf 3162395) (lf 1153022670682914852) (lf 1597603)) (node (lf 3288670245) (lf 1144026464464650316) (lf 3288670245) (lf 3288670245)) (node (lf 99739700883462732043010058) (lf 981886979388637242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071984270166999206) (lf 124807187480602) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 9887797121270329483268) (lf 3440973) (lf 990899682509619256) (lf 9887797121270329483268)) (node (lf 96768433111182) (lf 1144037459110920199) (lf 96768433111182) (lf 96768433111182)) (node (lf 62128917192783) (lf 9371954907919625748556) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693645) (lf 17181925564) (lf 7315693645) (lf 7315693645))) (node (node (lf 1252013892092182534) (lf 3539313) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9002839869819446395028) (lf 8265060173910305767468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 1035953265466703956) (lf 53332287332377) (lf 53332287332377)) (node (lf 974899) (lf 8191327223218675843084) (lf 974899) (lf 974899))) (node (node (lf 14966595739) (lf 98961684070407) (lf 14966595739) (lf 14966595739)) (node (lf 14161633475) (lf 918833288083767348) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 1135039055815180400) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345131228) (lf 17181409302) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1171591) (lf 3326245) (lf 990910676283883556) (lf 1171591)) (node (lf 1400875) (lf 1144027564110495822) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 8486511182484352008250) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807751488355205487591464) (lf 140752723378208) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13892706443) (lf 3473749) (lf 14765490238) (lf 13892706443)) (node (lf 11879686289) (lf 126452897874022) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 981897974504915022) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211047) (lf 124809335406672) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563942553) (lf 3219847) (lf 14563942553) (lf 14563942553)) (node (lf 8120639513) (lf 1026915279752036396) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825607806998102042) (lf 8486511200076538052698) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1126034062429536434) (lf 1153035863346249742) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 15100813465) (lf 1144013269854748677) (lf 15100813465) (lf 15100813465)) (node (lf 918844288368394372) (lf 98964100251700) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 1022425976460066828) (lf 123709890961569) (lf 123709890961569)) (node (lf 1153061709118554334) (lf 140750106083354) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1253509) (lf 3391797) (lf 846777896827027504) (lf 1253509)) (node (lf 26941055131685) (lf 138547391594580) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 9372026955618059157562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 1022418282294476848) (lf 893003) (lf 893003))) (node (node (lf 10805715085) (lf 3342687) (lf 140751447654462) (lf 10805715085)) (node (lf 12148170899) (lf 138547525812344) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 8486511193479468286030) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 140754334498910) (lf 1974385) (lf 1974385))) (node (node (lf 12550627475) (lf 810742499852582956) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486450842) (lf 9298167914032467279916) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218701) (lf 9372026973210245202010) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523817079) (lf 6789194534027151147028) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528357437477) (lf 1035930175722176519) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 8486529193584326639668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875)) (node (lf 3293443) (lf 1153018272367902752) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286731) (lf 3260687) (lf 990910676015448096) (lf 286731)) (node (lf 1384615) (lf 1026932871938015239) (lf 1384615) (lf 1384615)) (node (lf 15638077641) (lf 918836586618650682) (lf 15638077641) (lf 15638077641)) (node (lf 9003074083391570215076) (lf 15235252246) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624254603) (lf 3490115) (lf 1153035865627951152) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 1144034161180262490) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 8265123241897275113548) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859787) (lf 140752723574840) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 3391851) (lf 140752388325470) (lf 1220629)) (node (lf 103916265447589) (lf 7600896322462261133356) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967054547) (lf 1026940568519524436) (lf 14967054547) (lf 14967054547)) (node (lf 9445818464107210014896) (lf 990888684440387596) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14832607393) (lf 1144008871808172037) (lf 14832607393) (lf 14832607393)) (node (lf 175926021652528) (lf 8412553066105004310580) (lf 175926021652528) (lf 175926021652528)) (node (lf 17114587355) (lf 9371981942711529554020) (lf 17114587355) (lf 17114587355)) (node (lf 2072701) (lf 140747823333398) (lf 2072701) (lf 2072701)))) (node (node (node (lf 172037) (lf 3178785) (lf 972880884611612708) (lf 172037)) (node (lf 7046832169) (lf 1008919575289135182) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1080966172667183162) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755045) (lf 1044959918455324698) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13758505101) (lf 3359055) (lf 1153035866164822072) (lf 13758505101)) (node (lf 130853696225422) (lf 1080989263820882020) (lf 130853696225422) (lf 130853696225422)) (node (lf 62127843418129) (lf 9298185946023162839116) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315497005) (lf 17181925438) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910037) (lf 3473779) (lf 1677910037) (lf 1677910037)) (node (lf 12349489318) (lf 9298077842039919706156) (lf 12349489318) (lf 12349489318)) (node (lf 12691792317210304249880) (lf 1144039658134208596) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 679987) (lf 1153043559793541132) (lf 679987) (lf 679987))) (node (node (lf 122056529363086) (lf 1008905279020367877) (lf 122056529363086) (lf 122056529363086)) (node (lf 55530505150531) (lf 8043708256622689763380) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457250336) (lf 1022395190134030348) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 9335178535360133824700) (lf 140751984590870) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 335879) (lf 3309863) (lf 140752253648932) (lf 335879)) (node (lf 3959775243) (lf 123154228576340) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 9371954898024021098554) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 124807187562532) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731791) (lf 3211609) (lf 140750643232836) (lf 2214731791)) (node (lf 132503030833321) (lf 1144040757645852679) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 1080977167783460942) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927759) (lf 140752723771472) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716906541208) (lf 1135001672419541036) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610245066907) (lf 9371954915616207143002) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121131093) (lf 1153049057485979662) (lf 8121131093) (lf 8121131093))) (node (node (lf 3422871587) (lf 918836587491065914) (lf 3422871587) (lf 3422871587)) (node (lf 1026932878649892996) (lf 8412697181293080428596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 141302345441489) (lf 1044959917515800588) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358904033) (lf 140752253567002) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1384593) (lf 3522869) (lf 1153022671488221232) (lf 1384593)) (node (lf 11068532859376786292772) (lf 139646903238740) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 927853679062138956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909387) (lf 1022424879364341808) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 3473761) (lf 1153035866970128452) (lf 14027071633)) (node (lf 12550824099) (lf 1144052852273938437) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 9371954909019137376334) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 7231790286609372577804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698373275) (lf 94563637493765) (lf 14698373275) (lf 14698373275)) (node (lf 103916399665325) (lf 1026915281094344748) (lf 103916399665325) (lf 103916399665325)) (node (lf 1135030266232520908) (lf 8486529217773582450784) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 66528440295513) (lf 1153018271562596372) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88255274378863047984037892) (lf 1135009369000722437) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 8855473082258443518004) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 140752723230734) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 1153022670414479392) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1153049058693939232) (lf 1204357)) (node (lf 15503515811) (lf 1080976068271767559) (lf 15503515811) (lf 15503515811)) (node (lf 5167996995) (lf 8043708259921224646714) (lf 5167996995) (lf 5167996995)) (node (lf 65427989127239) (lf 15235514390) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 13624369291) (lf 3342661) (lf 140752253747248) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 123154228772960) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 981896877006602316) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1663147) (lf 124807724630084) (lf 1663147) (lf 1663147))) (node (node (lf 10182981044251920580612) (lf 3539307) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134702591025317) (lf 8412553061706957799468) (lf 134702591025317) (lf 134702591025317)) (node (lf 122060287918278) (lf 1135026961187029076) (lf 122060287918278) (lf 122060287918278)) (node (lf 9445818463007429755056) (lf 1153022669072302092) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14832607373) (lf 837768495663366196) (lf 14832607373) (lf 14832607373)) (node (lf 1597507) (lf 9371783757939645825076) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 1144039658134372452) (lf 17114587355) (lf 17114587355)) (node (lf 208915598884972) (lf 120957419438102) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1220741) (lf 3326241) (lf 990899681167441956) (lf 1220741)) (node (lf 12416524455) (lf 1080977169192976462) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 8265123232001670463546) (lf 14698504387) (lf 14698504387)) (node (lf 66527500754985) (lf 124807187529760) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1215980696489771014) (lf 3178833) (lf 1044956072177893432) (lf 1215980696489771014)) (node (lf 62125695672361) (lf 1144039658134208517) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461298454544) (lf 9298194953222417596492) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177901) (lf 1044959921273897028) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825410069) (lf 3375481) (lf 3825410069) (lf 3825410069)) (node (lf 1458342) (lf 8265069181109560524844) (lf 1458342) (lf 1458342)) (node (lf 123159866572952) (lf 1144040757645852756) (lf 123159866572952) (lf 123159866572952)) (node (lf 2007251) (lf 846773496498749454) (lf 2007251) (lf 2007251))) (node (node (lf 14899429518) (lf 1026919680013271092) (lf 14899429518) (lf 14899429518)) (node (lf 55531042086981) (lf 8855364995867386429492) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490653) (lf 1022405085738827788) (lf 141302345490653) (lf 141302345490653)) (node (lf 14093884496544902529118) (lf 140753058463766) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 335897) (lf 3440941) (lf 846773498109362214) (lf 335897)) (node (lf 12550774955) (lf 126452763508820) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849485) (lf 9298185936127558189114) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080992019110461640) (lf 140752723410980) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435957261) (lf 3359067) (lf 120960776110168) (lf 5435957261)) (node (lf 3959857203) (lf 1135039056419192944) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 8265123242996786741326) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 1044959922616074328) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269907) (lf 3359103) (lf 1269907) (lf 1269907)) (node (lf 34638576050203) (lf 8855419034664868462636) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 9298185953719744233562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389566517) (lf 990879888884105236) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013838499) (lf 1008908577555300357) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 9298140896832749518900) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9445746397716005191888) (lf 124804099391502) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304291885280) (lf 990882088712699936) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1646761) (lf 3440955) (lf 936852088397889584) (lf 1646761)) (node (lf 97318390292645) (lf 1026940570734198874) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 8855365009061525962828) (lf 52232238784583) (lf 52232238784583)) (node (lf 1007659) (lf 124809335144496) (lf 1007659) (lf 1007659))) (node (node (lf 1543675923) (lf 3391845) (lf 140752253911108) (lf 1543675923)) (node (lf 31339638579221) (lf 6862999537914772619308) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 9371972923417646891086) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 6493974566855176880140) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832378011) (lf 981879285692973100) (lf 14832378011) (lf 14832378011)) (node (lf 139100906021037) (lf 1035922480349102124) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701903) (lf 8855473106447699329120) (lf 69825498701903) (lf 69825498701903)) (node (lf 13872496543863466164280) (lf 103364025630740) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229436579) (lf 1144016568860000314) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 9298239976024551850036) (lf 7047028805) (lf 7047028805)) (node (lf 59930430971941) (lf 1022418280415428628) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260681) (lf 972880884343177248) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335435) (lf 3227927) (lf 8560081973902582349860) (lf 1335435)) (node (lf 2751782949) (lf 1135019264605519877) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 8855364999165921312826) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798886) (lf 1022405086678351898) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217707533) (lf 3342663) (lf 120958897029176) (lf 42334217707533)) (node (lf 16040468647) (lf 1135030259721961479) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412365) (lf 8486511192379956658252) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389533805) (lf 15235514556) (lf 8389533805) (lf 8389533805))) (node (node (lf 12147925139) (lf 3441009) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 9371783753541599313964) (lf 134702322458773) (lf 134702322458773)) (node (lf 14899888326) (lf 1080987063388209236) (lf 14899888326) (lf 14899888326)) (node (lf 958515) (lf 8191237151226128269324) (lf 958515) (lf 958515))) (node (node (lf 990895282853200012) (lf 918833285130780679) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13356277955) (lf 8265060178308352278580) (lf 13356277955) (lf 13356277955)) (node (lf 17114587343) (lf 9372026979807314968678) (lf 17114587343) (lf 17114587343)) (node (lf 141304224653533) (lf 103366441500694) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 122887) (lf 3178789) (lf 7969930278730879074340) (lf 122887)) (node (lf 15637749925) (lf 1135020364117164039) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921925) (lf 981886981401952314) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738633) (lf 124809335013408) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187983) (lf 3342673) (lf 107764756545598) (lf 1187983)) (node (lf 7583703081) (lf 1080990363332509798) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595533) (lf 9372026965513663807564) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980484301) (lf 1044959921408114758) (lf 16980484301) (lf 16980484301))) (node (node (lf 5973155865) (lf 3473785) (lf 5973155865) (lf 5973155865)) (node (lf 8120639541) (lf 9298086849239174463532) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844703002698) (lf 138546787582036) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056371) (lf 103363622977550) (lf 2056371) (lf 2056371))) (node (node (lf 1297089471455625232) (lf 98964972961844) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926681115943860034904068) (lf 981883680853753908) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345490641) (lf 1022418279878557708) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457101795695841518534718) (lf 846773497304055834) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253511) (lf 3244337) (lf 8560118003799113007142) (lf 1253511)) (node (lf 1400971) (lf 131948912214023) (lf 1400971) (lf 1400971)) (node (lf 121510062301325) (lf 9298194943326812946490) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110232232) (lf 1022425978204897318) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956877) (lf 3490139) (lf 17181671612) (lf 9731956877)) (node (lf 3959840787) (lf 1144046255808168048) (lf 3959840787) (lf 3959840787)) (node (lf 8855378520966094717072) (lf 981897976518230094) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1958119) (lf 17181728988) (lf 1958119) (lf 1958119))) (node (node (lf 12550627475) (lf 3473791) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 8412724198492798189612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 9298194960918998990938) (lf 15101305051) (lf 15101305051)) (node (lf 16980549861) (lf 7674584206371291693076) (lf 16980549861) (lf 16980549861))) (node (node (lf 29140078338083) (lf 1026922978548154426) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893165251) (lf 8855446060660679245876) (lf 13893165251) (lf 13893165251)) (node (lf 9445746397715736690848) (lf 1022413881966198798) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162371) (lf 846773497706709024) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1812045835) (lf 3350935) (lf 1044938479454978096) (lf 1812045835)) (node (lf 97318390243469) (lf 1080983764853276679) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 981896874993287244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941731) (lf 1022424879901212728) (lf 1941731) (lf 1941731))) (node (node (lf 1812127763) (lf 3539301) (lf 990910679236673616) (lf 1812127763)) (node (lf 11363716797751741530148) (lf 8043591158634331406380) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48933972369429) (lf 9371981930616901648462) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419347153) (lf 7231862344203410636812) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12684845197) (lf 1035922481221517356) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 1135001672419835948) (lf 16980091061) (lf 16980091061)) (node (lf 123710025195727) (lf 1080987063925211232) (lf 123710025195727) (lf 123710025195727)) (node (lf 1024123) (lf 1153029266679037972) (lf 1024123) (lf 1024123))) (node (node (lf 8412490009117514285188) (lf 112155823800325) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 9372080995515052818484) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 124809334915092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 120957016981536) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 1153029267484344352) (lf 90119)) (node (lf 1324080283297005574) (lf 1008918475643289676) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14564270277) (lf 8412634134196832010298) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229092) (lf 124805307432982) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9597722763) (lf 3522881) (lf 1153029268558086192) (lf 9597722763)) (node (lf 103915460010125) (lf 1135026961187028999) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945543) (lf 112158239785036) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056431) (lf 120958628094008) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 3228009) (lf 999920078051590232) (lf 12013756563)) (node (lf 101716973740197) (lf 810742498980167724) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486623764) (lf 1144027563506466894) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132506789224625) (lf 990883186882166796) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832378005) (lf 94566926450732) (lf 14832378005) (lf 14832378005)) (node (lf 4228325409) (lf 837768492375031860) (lf 4228325409) (lf 4228325409)) (node (lf 15101321423) (lf 9372081019704308629600) (lf 15101321423) (lf 15101321423)) (node (lf 2089211) (lf 140752253517844) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3195163) (lf 103365099372580) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1144026463994478599) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 1008908577555513402) (lf 13893214411) (lf 13893214411)) (node (lf 1071983720075411622) (lf 124804905025562) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11610988683) (lf 3457357) (lf 1153029269094957112) (lf 11610988683)) (node (lf 130853696258214) (lf 1144037459715145824) (lf 130853696258214) (lf 130853696258214)) (node (lf 62127843434513) (lf 8486529206778466173004) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315693613) (lf 15235514430) (lf 7315693613) (lf 7315693613))) (node (node (lf 152833727062022) (lf 3359091) (lf 152833727062022) (lf 152833727062022)) (node (lf 9002857884217955877012) (lf 8412634126500250615852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865737) (lf 1080989262411497556) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007667) (lf 1153040261258608652) (lf 1007667) (lf 1007667))) (node (node (lf 14966595727) (lf 981883680853491717) (lf 14966595727) (lf 14966595727)) (node (lf 8338874188302428700867) (lf 9298077846437966217268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 1144046255204139120) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445872513900345131196) (lf 17180377110) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1368199) (lf 3162407) (lf 8191327236412815376420) (lf 1368199)) (node (lf 3020251171) (lf 119852807913477) (lf 3020251171) (lf 3020251171)) (node (lf 100344827885064449117683724) (lf 8855446063959214129210) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205353373736) (lf 1022408385884373028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1695887) (lf 3490133) (lf 127555966140478) (lf 1695887)) (node (lf 16174686381) (lf 1135033558861054054) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573265) (lf 1008919572671791182) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523751535) (lf 1022439175163199568) (lf 8523751535) (lf 8523751535))) (node (node (lf 14564139161) (lf 3375485) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 1035922479140995116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350227) (lf 8855446081551400173658) (lf 122610379350227) (lf 122610379350227)) (node (lf 2007157) (lf 1153040261392826382) (lf 2007157) (lf 2007157))) (node (node (lf 15100813457) (lf 1144013270325116980) (lf 15100813457) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 1135006070466052148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474257) (lf 1022431474018287628) (lf 141302345474257) (lf 141302345474257)) (node (lf 140204511707358) (lf 1153029267081691162) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1384581) (lf 3424565) (lf 7969822198936891752496) (lf 1384581)) (node (lf 26941055131661) (lf 138546787287047) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 1135009369001230394) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 124807187660848) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 3375457) (lf 17181671486) (lf 11879456909)) (node (lf 1532083) (lf 139646903238776) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 8855446074954330406990) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913489) (lf 140753059471464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698111123) (lf 837764097616855084) (lf 14698111123) (lf 14698111123)) (node (lf 1126003273486385306) (lf 9371954890327439704108) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101305037) (lf 1135026961187274842) (lf 15101305037) (lf 15101305037)) (node (lf 8121147495) (lf 846773496901402644) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894308389) (lf 1035930177937129530) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 8855464075059188760628) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 1022435872199081998) (lf 811075) (lf 811075)) (node (lf 3416479) (lf 846777895753285664) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3178773) (lf 1153040262600785952) (lf 548875)) (node (lf 15503532199) (lf 1026932874287022156) (lf 15503532199) (lf 15503532199)) (node (lf 15638143177) (lf 9298077849736501100602) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 124807723646998) (lf 1892455) (lf 1892455))) (node (node (lf 10403045515) (lf 3195205) (lf 990910677089189936) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 1035951066443415557) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 8412697194487219961932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859755) (lf 140754334187576) (lf 1859755) (lf 1859755))) (node (node (lf 46732801122323) (lf 3441003) (lf 140753059414120) (lf 46732801122323)) (node (lf 103916265447573) (lf 837764094328520748) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564352199) (lf 1035947767908483156) (lf 14564352199) (lf 14564352199)) (node (lf 8892402629997261095088) (lf 1153018271025725452) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684796045) (lf 1144008872278605868) (lf 12684796045) (lf 12684796045)) (node (lf 175926021652512) (lf 8855274923874838855732) (lf 175926021652512) (lf 175926021652512)) (node (lf 1827035) (lf 1080989262948466788) (lf 1827035) (lf 1827035)) (node (lf 1711436586065756268) (lf 103364830691350) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 303109) (lf 3211553) (lf 120958896865316) (lf 303109)) (node (lf 7046897705) (lf 1026933973664432206) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 102262635135034) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498665) (lf 1022407286104293408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13758734477) (lf 3408207) (lf 990910677626060856) (lf 13758734477)) (node (lf 130853293572238) (lf 125353252028516) (lf 130853293572238) (lf 130853293572238)) (node (lf 62128917192777) (lf 9371972922318135263308) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 1022425980218163268) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797335) (lf 3539315) (lf 2214797335) (lf 2214797335)) (node (lf 1507506) (lf 9371864818334892130348) (lf 1507506) (lf 1507506)) (node (lf 12691900407449987383320) (lf 1080990361923141716) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 111830139851395718072385586) (lf 1153049057351761932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14899478682) (lf 1008905281503756340) (lf 14899478682) (lf 14899478682)) (node (lf 55531042021443) (lf 8265069185507607035956) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401054597152) (lf 1022398488668962828) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089087) (lf 122060555403286) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335877) (lf 3162411) (lf 1153043561404153892) (lf 335877)) (node (lf 10994520700901422022666) (lf 123151745449991) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301387) (lf 8486529196882861523002) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789404841) (lf 1022424878559035428) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957263) (lf 3227993) (lf 140750777450566) (lf 5435957263)) (node (lf 132503030833297) (lf 1144040758250029158) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 113257751412814) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735119) (lf 140751448006736) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738707979) (lf 3473789) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 1144008871808499756) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 8486529214475047567450) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121131061) (lf 140747420647444) (lf 8121131061) (lf 8121131061))) (node (node (lf 87650737709102135901454371) (lf 102263507550266) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1630279) (lf 8486484157588052852788) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 140752723214348) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304224686305) (lf 1153043560733065242) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1646737) (lf 3277113) (lf 103365904678960) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 139646433132551) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 8043708269816829296716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909355) (lf 1022431476434206768) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 3490145) (lf 990910678431367236) (lf 14027202705)) (node (lf 12550824083) (lf 1144052852743716988) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 8486529207877977800782) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 8191020978444014092300) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805797013) (lf 94566926155820) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 9298185928430976794668) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 8855464099248444571744) (lf 1826911) (lf 1826911)) (node (lf 66528440295481) (lf 828743699457835028) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88255274414891845003001860) (lf 1135009369605242938) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 1035926878395613236) (lf 7047028807) (lf 7047028807)) (node (lf 1859779) (lf 140754333843470) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 103364830937120) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 846773497975144484) (lf 1597573)) (node (lf 15503515811) (lf 112159112495180) (lf 15503515811) (lf 15503515811)) (node (lf 6107537483) (lf 8265069188806141919290) (lf 6107537483) (lf 6107537483)) (node (lf 65427989127207) (lf 127558583386134) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 1153043562209460272) (lf 7453250302387237781643)) (node (lf 11879669927) (lf 123154362990688) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092566125265038) (lf 9298140910026889052236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023323630321834) (lf 124808529936464) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 8855274919476792344620) (lf 134702591025301) (lf 134702591025301)) (node (lf 14899937490) (lf 1144034160575987796) (lf 14899937490) (lf 14899937490)) (node (lf 974965) (lf 103363488759820) (lf 974965) (lf 974965))) (node (node (lf 846764701211852940) (lf 837768490630152199) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4765294659) (lf 7600977391653600460852) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 9372081021903331885156) (lf 17114587343) (lf 17114587343)) (node (lf 1711436586065756268) (lf 103365904564246) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1351813) (lf 3359011) (lf 8191237164420267802660) (lf 1351813)) (node (lf 15637749927) (lf 113258624122958) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 8412697184591615311930) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642341) (lf 1022424878290599968) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9961593089371192508422) (lf 3211601) (lf 140752253812792) (lf 9961593089371192508422)) (node (lf 3288702993) (lf 1144039658604183652) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461164236816) (lf 9371981929517390020684) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484325) (lf 140752723673156) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893717) (lf 3408249) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 8412643133699505373228) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 131949449314388) (lf 1794139) (lf 1794139)) (node (lf 2007219) (lf 1153018271159943182) (lf 2007219) (lf 2007219))) (node (node (lf 1318945) (lf 1035926879268028468) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 927840487338524724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 1022407284762116108) (lf 123710025212065) (lf 123710025212065)) (node (lf 14093884496544902529086) (lf 846764701210902554) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 79791760605869320014184452) (lf 3457325) (lf 8560081975002093977638) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 126450682986503) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 9371972912422530613306) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992019110461608) (lf 1022413883576811558) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3288604689) (lf 3391835) (lf 140751985410136) (lf 3288604689)) (node (lf 3557187619) (lf 1144046255204073477) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353681) (lf 8412697195586731589710) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974511) (lf 140752723837016) (lf 1974511) (lf 1974511))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 32439015923739) (lf 981879284820557868) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 9371972930014716657754) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7852564565) (lf 1153009475469443092) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476983971) (lf 1008908580038639674) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 9371927873127721943092) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8302034753247350751392) (lf 1022405085873045518) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1157564759124345056) (lf 1153011675298037792) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 7379454317793767374980) (lf 3473723) (lf 972880885416919088) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 1035947769988956250) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523106831) (lf 927853681478058060) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 1044959919931719728) (lf 614443) (lf 614443))) (node (node (lf 1812111379) (lf 3424613) (lf 1153043563551637572) (lf 1812111379)) (node (lf 29140480991253) (lf 7527082324569524437036) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 8855473096552094679118) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 846764700271378444) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094669) (lf 981879282806915079) (lf 10403094669) (lf 10403094669)) (node (lf 16980091067) (lf 9371981911925203976236) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451407) (lf 1035951067651424352) (lf 69825364451407) (lf 69825364451407)) (node (lf 13872496543863466033208) (lf 120958896734228) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99517413531813) (lf 1144016568389681159) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 9372026952319524274228) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 124807187431444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 120958896832544) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3277079) (lf 1153018272636338212) (lf 1597579)) (node (lf 3288670247) (lf 1135019265209892940) (lf 3288670247) (lf 3288670247)) (node (lf 5302214667) (lf 927843785873408058) (lf 5302214667) (lf 5302214667)) (node (lf 108203214782563297027211302) (lf 1022407285701640218) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887652990688889487364) (lf 3342667) (lf 140750106329144) (lf 9887652990688889487364)) (node (lf 16040468623) (lf 1135030260460388448) (lf 16040468623) (lf 16040468623)) (node (lf 62127843434573) (lf 8855446073854818779212) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194637) (lf 124809469460574) (lf 7584194637) (lf 7584194637))) (node (node (lf 12147957909) (lf 3457393) (lf 12147957909) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 7600977387255553949740) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 123153356161108) (lf 1777753) (lf 1777753)) (node (lf 1007735) (lf 1153029266142167052) (lf 1007735) (lf 1007735))) (node (node (lf 990895282450497676) (lf 927840488210939956) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13624713411) (lf 8412634130898297126964) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1135033558257041510) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 140749836845078) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 188423) (lf 3195173) (lf 990906278237306916) (lf 188423)) (node (lf 12416589993) (lf 1144027563506122757) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 9298140900131284402234) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738601) (lf 1022439171941974048) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13892722831) (lf 3375445) (lf 108864268189758) (lf 13892722831)) (node (lf 7583703057) (lf 1080990361923141639) (lf 7583703057) (lf 7583703057)) (node (lf 114912858316945) (lf 1135019264605880396) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980484269) (lf 140752723689542) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416393365) (lf 3506553) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119913) (lf 9371873825534146887724) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765696389844703002650) (lf 139646433427540) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1859795) (lf 999902480899489806) (lf 1859795) (lf 1859795))) (node (node (lf 1319065) (lf 98964099989511) (lf 1319065) (lf 1319065)) (node (lf 125907571876035) (lf 1008905279020630068) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345490593) (lf 124807187365900) (lf 141302345490593) (lf 141302345490593)) (node (lf 1153061709118554334) (lf 1153018271965249562) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1384583) (lf 3260721) (lf 103365233590310) (lf 1384583)) (node (lf 12550758563) (lf 131950455947348) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 9371981919621785370682) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992018976014504) (lf 124809335062566) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10805715087) (lf 3539291) (lf 140752388063326) (lf 10805715087)) (node (lf 1482931) (lf 138546787581957) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966672) (lf 9298140911126400680014) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 17181925596) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627467) (lf 3506559) (lf 12550627467) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 8486511174787770613804) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 139103053766861) (lf 9371981937213971415130) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980549813) (lf 990882087907393556) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528357404707) (lf 1026922978682372154) (lf 55528357404707) (lf 55528357404707)) (node (lf 127007486173379) (lf 1008905280631341108) (lf 127007486173379) (lf 127007486173379)) (node (lf 9445746396616225063072) (lf 124807187382286) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195139) (lf 7674638256163890004000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2885787659) (lf 3375425) (lf 140750106263600) (lf 2885787659)) (node (lf 130304007577765) (lf 119855693889626) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364581849158054887438) (lf 1008918473160163404) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056429) (lf 1022431476971077688) (lf 2056429) (lf 2056429))) (node (node (lf 3422773267) (lf 3359079) (lf 1153040265822011472) (lf 3422773267)) (node (lf 11363716797751741530132) (lf 8264952087519248678956) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 46734814781461) (lf 1080977168320561230) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347121) (lf 7969732107153134878732) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14832328845) (lf 1080958476085460997) (lf 14832328845) (lf 14832328845)) (node (lf 16980091053) (lf 1144008871808794668) (lf 16980091053) (lf 16980091053)) (node (lf 15101321435) (lf 9298240000213807661152) (lf 15101321435) (lf 15101321435)) (node (lf 1040507) (lf 1153030366190682132) (lf 1040507) (lf 1040507))) (node (node (lf 8412526037914533249156) (lf 112155823800327) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 7600977394952135344186) (lf 14027399367) (lf 14027399367)) (node (lf 134705812644005) (lf 1044959918052671508) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244301) (lf 140748226281504) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548871) (lf 3211535) (lf 8560181050895361425440) (lf 548871)) (node (lf 10847144904496058220550) (lf 1008918475777507404) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012101) (lf 8486421110491804434490) (lf 15638012101) (lf 15638012101)) (node (lf 8707908163813707907236) (lf 124805575901206) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10403029131) (lf 3547567) (lf 1153030368069730352) (lf 10403029131)) (node (lf 130303739076749) (lf 1144034161046044762) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 1135019264605585484) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958091) (lf 1044959920468590648) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 3309929) (lf 140752254074968) (lf 14161240211)) (node (lf 101716973740181) (lf 9371756731943835041836) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308434414017740820) (lf 9372081009808703979598) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419117745) (lf 846773496364531724) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12684894349) (lf 94566053412871) (lf 12684894349) (lf 12684894349)) (node (lf 4228259873) (lf 8043618184630142189620) (lf 4228259873) (lf 4228259873)) (node (lf 17114603743) (lf 8855473108646722584676) (lf 17114603743) (lf 17114603743)) (node (lf 2056411) (lf 1153043560330412052) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1089541) (lf 3244315) (lf 882808892064038948) (lf 1089541)) (node (lf 7046766629) (lf 113258623828046) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1026922976333430842) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 1022424877887946778) (lf 1908841) (lf 1908841))) (node (node (lf 13758472331) (lf 3490125) (lf 1153030368606601272) (lf 13758472331)) (node (lf 1071953479747289230) (lf 1035953267547095140) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843418185) (lf 8855464088253328293964) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389501005) (lf 17180680254) (lf 8389501005) (lf 8389501005))) (node (node (lf 152833659912198) (lf 3391859) (lf 152833659912198) (lf 152833659912198)) (node (lf 9002857885867424645268) (lf 8855355984270085161004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865689) (lf 125352379449428) (lf 66526426865689) (lf 66526426865689)) (node (lf 811091) (lf 999920072951316492) (lf 811091) (lf 811091))) (node (node (lf 14966546575) (lf 981883683739484212) (lf 14966546575) (lf 14966546575)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 9372081028500401651824) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445872513900345000124) (lf 140750642249750) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1630343) (lf 3211559) (lf 1153040262869221412) (lf 1630343)) (node (lf 3959791659) (lf 119855693643860) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 1008908579166224442) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404901) (lf 1022413883442593828) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 3539285) (lf 17181409342) (lf 1187857)) (node (lf 16174686377) (lf 1144040757645852677) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595473) (lf 1026933971449708622) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211023) (lf 1044959922079203408) (lf 7584211023) (lf 7584211023))) (node (node (lf 972878685320454292) (lf 3391869) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12416622761) (lf 1080958476085788716) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350219) (lf 1008926171352268890) (lf 122610379350219) (lf 122610379350219)) (node (lf 8389599349) (lf 140752253468686) (lf 8389599349) (lf 8389599349))) (node (node (lf 2617548835) (lf 1144013269854748679) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1144013269855010868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890896033) (lf 1022435872064864268) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304359002353) (lf 1153035864151556122) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1646725) (lf 3473717) (lf 990893084902883376) (lf 1646725)) (node (lf 24741897609229) (lf 138547525812308) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1144016568390189114) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 138001327194160) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 3408225) (lf 140752387293246) (lf 14026940557)) (node (lf 1466531) (lf 139646433427463) (lf 1466531) (lf 1466531)) (node (lf 5704933443) (lf 1008919574282502222) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 1152999579327774732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550627467) (lf 918828890909671468) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 8486529189186280128556) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980386013) (lf 1144034160576233562) (lf 16980386013) (lf 16980386013)) (node (lf 8523800679) (lf 792714902438805524) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528894341157) (lf 102263507845178) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 1026919679140855860) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 124809334865934) (lf 811043) (lf 811043)) (node (lf 3514795) (lf 7969822190140798730272) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 140752253616160) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1035940073407561804) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 65428391796839) (lf 124807857881110) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 13624270987) (lf 3227973) (lf 1153040263674527792) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1035951066443415559) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 8486484170782192386124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056395) (lf 15235252286) (lf 2056395) (lf 2056395))) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859493557) (lf 8043618180232095678508) (lf 134702859493557) (lf 134702859493557)) (node (lf 14967054535) (lf 1080983764853276756) (lf 14967054535) (lf 14967054535)) (node (lf 9445818464107209818288) (lf 846777894411108364) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832279693) (lf 1144008871808172039) (lf 14832279693) (lf 14832279693)) (node (lf 175926021586976) (lf 837768494790950964) (lf 175926021586976) (lf 175926021586976)) (node (lf 140202699612367) (lf 9372026978707803340900) (lf 140202699612367) (lf 140202699612367)) (node (lf 1711436586065756268) (lf 140748226035734) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 565253) (lf 3244321) (lf 140750106165284) (lf 565253)) (node (lf 11342766245) (lf 1026933973798649934) (lf 11342766245) (lf 11342766245)) (node (lf 14698537163) (lf 1135009369000935482) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642343) (lf 1022413883174158368) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 3457359) (lf 1153040264211398712) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1135032459349426276) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 8855473095452583051340) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980517101) (lf 1022431477776384068) (lf 16980517101) (lf 16980517101))) (node (node (lf 5972893719) (lf 3252619) (lf 5972893719) (lf 5972893719)) (node (lf 12349489318) (lf 927836086876094508) (lf 12349489318) (lf 12349489318)) (node (lf 15101272265) (lf 126451891093588) (lf 15101272265) (lf 15101272265)) (node (lf 2056437) (lf 140747017994254) (lf 2056437) (lf 2056437))) (node (node (lf 122056529363086) (lf 1008905279020367879) (lf 122056529363086) (lf 122056529363086)) (node (lf 55530505183301) (lf 8412643138097551884340) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212121) (lf 124803965173772) (lf 123710025212121) (lf 123710025212121)) (node (lf 69826975096895) (lf 17181671446) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 335889) (lf 3375405) (lf 1153049058962374692) (lf 335889)) (node (lf 1417387) (lf 123154362794068) (lf 1417387) (lf 1417387)) (node (lf 114912724082829) (lf 8855464078357723643962) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 124809335046180) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2214731789) (lf 3277145) (lf 120960239239248) (lf 2214731789)) (node (lf 1080961228892078224) (lf 131950321795184) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709085556881) (lf 1135020364117213262) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 124809335472216) (lf 16175194343) (lf 16175194343))) (node (node (lf 1270046982567772170) (lf 3506557) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 34638576115755) (lf 8265123224305089069100) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029675162) (lf 8855464095949909688410) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 1153006176934510612) (lf 8389566565) (lf 8389566565))) (node (node (lf 11208532131) (lf 102263641767994) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 8855419039062914973748) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345441441) (lf 140754333827084) (lf 141302345441441) (lf 141302345441441)) (node (lf 1157564759124345056) (lf 1153049058291286042) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1384601) (lf 3359035) (lf 882808892869345328) (lf 1384601)) (node (lf 11068532859376786292748) (lf 1008926172224684122) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 8265069198701746569292) (lf 1695823) (lf 1695823)) (node (lf 811083) (lf 1022435874480783408) (lf 811083) (lf 811083))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 999920076709412932) (lf 7674638256168252850316)) (node (lf 1482805) (lf 1144052852273938439) (lf 1482805) (lf 1482805)) (node (lf 1794259) (lf 1026933972792016974) (lf 1794259) (lf 1794259)) (node (lf 13577312605488242360368) (lf 1153002877862707212) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805797005) (lf 94563637493767) (lf 10805797005) (lf 10805797005)) (node (lf 139100906021045) (lf 9371972904725949218860) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034767) (lf 1026943868396666976) (lf 53332690034767) (lf 53332690034767)) (node (lf 66527500640313) (lf 990893083023835156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99517413499043) (lf 1135009369000722439) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 9371981916323250487348) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 1022405086275698708) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 882808891795603488) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 7231916400593078714404) (lf 1138823)) (node (lf 1892519) (lf 112158239719431) (lf 1892519) (lf 1892519)) (node (lf 5167996939) (lf 8412643141396086767674) (lf 5167996939) (lf 5167996939)) (node (lf 57731273252903) (lf 17181728790) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3227975) (lf 1153049059767681072) (lf 1155085)) (node (lf 11879669903) (lf 1135030259721961477) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092016033906830) (lf 9371927886321861476428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 124809066807384) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 3375473) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103915996881045) (lf 837764096744439852) (lf 103915996881045) (lf 103915996881045)) (node (lf 14497235142) (lf 1026943867054456916) (lf 14497235142) (lf 14497235142)) (node (lf 958563) (lf 140750105968652) (lf 958563) (lf 958563))) (node (node (lf 990879889287708812) (lf 918833285130780677) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5033746499) (lf 918833285667848244) (lf 5033746499) (lf 5033746499)) (node (lf 1827023) (lf 1080990362460094566) (lf 1827023) (lf 1827023)) (node (lf 208915598835820) (lf 120958090608662) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1613957) (lf 3424547) (lf 1153029267752779812) (lf 1613957)) (node (lf 11879653541) (lf 113258758340686) (lf 11879653541) (lf 11879653541)) (node (lf 8043708269824413548682) (lf 8486484160886587736122) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227529) (lf 1022431475360464928) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1216014781417381894) (lf 3244369) (lf 1153043562746331192) (lf 1216014781417381894)) (node (lf 7583703085) (lf 1144039658134208519) (lf 7583703085) (lf 7583703085)) (node (lf 114912858317001) (lf 1080976068808933452) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906676941) (lf 1022435875957178438) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 3424633) (lf 3825475609) (lf 3825475609)) (node (lf 3825639465) (lf 8855364991469339918380) (lf 3825639465) (lf 3825639465)) (node (lf 52232909905947) (lf 1135039055815114836) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056419) (lf 990893082621181966) (lf 2056419) (lf 2056419))) (node (node (lf 6509830169) (lf 1080962875541815348) (lf 6509830169) (lf 6509830169)) (node (lf 97926681079912863791333380) (lf 9298086853637220974644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 1022408384273760268) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544902398014) (lf 1153009475872096282) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1106053) (lf 3506477) (lf 1153018272770555942) (lf 1106053)) (node (lf 1400995) (lf 131948912214021) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 8855473085556978401338) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 124807187578918) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436088337) (lf 3440987) (lf 122060556173406) (lf 5436088337)) (node (lf 3557187603) (lf 1144046255673950320) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966728) (lf 8486484171881704013902) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718439) (lf 124809469722718) (lf 17114718439) (lf 17114718439))) (node (node (lf 1532059) (lf 3408255) (lf 1532059) (lf 1532059)) (node (lf 11585104751532957909034) (lf 9298140892434703007788) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890977997) (lf 8855473103149164445786) (lf 123709890977997) (lf 123709890977997)) (node (lf 7852564533) (lf 846766899831537684) (lf 7852564533) (lf 7852564533))) (node (node (lf 8338730055520019054755) (lf 1008908577555300359) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 8412724202890844700724) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005191840) (lf 1022407284896333838) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304291786976) (lf 846768000148488224) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1138699) (lf 3506491) (lf 120958896963632) (lf 1138699)) (node (lf 97318390292621) (lf 1080983764853276677) (lf 97318390292621) (lf 97318390292621)) (node (lf 61029271347279) (lf 9298086866831360507980) (lf 61029271347279) (lf 61029271347279)) (node (lf 109412288176133264657432618) (lf 140752723509296) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3422724115) (lf 3457381) (lf 1153049061109858372) (lf 3422724115)) (node (lf 31339638464533) (lf 7600869300864496861228) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 1035941172046774350) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347177) (lf 7674566187574735667212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12684845205) (lf 1008900883457245228) (lf 12684845205) (lf 12684845205)) (node (lf 12685058221) (lf 1080958476622889004) (lf 12685058221) (lf 12685058221)) (node (lf 1576329145255452750) (lf 9298194964217533874272) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 13872496543862660726840) (lf 140750106034196) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 125906229502117) (lf 1144016568994218042) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047094345) (lf 1135006070466347060) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280644) (lf 1022424877485293588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326217) (lf 1044938478381236256) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335443) (lf 3293463) (lf 846777896021721124) (lf 1335443)) (node (lf 3825541159) (lf 1135019264605519879) (lf 3825541159) (lf 3825541159)) (node (lf 6107521091) (lf 9298086856935755857978) (lf 6107521091) (lf 6107521091)) (node (lf 128108608413863) (lf 1022413882771505178) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797105876965343236) (lf 3375437) (lf 120958627594296) (lf 9887797105876965343236)) (node (lf 11476983951) (lf 1144037459110920197) (lf 11476983951) (lf 11476983951)) (node (lf 44535523155985) (lf 1008918474770874444) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584194605) (lf 127558584074344) (lf 7584194605) (lf 7584194605))) (node (node (lf 810731505810817156) (lf 3482023) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 918828887621337132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 1135030259721961556) (lf 53332287332425) (lf 53332287332425)) (node (lf 974947) (lf 1153035863212032012) (lf 974947) (lf 974947))) (node (node (lf 990895282853150860) (lf 927840484519739399) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14161584323) (lf 8486421107193269551156) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1144040757646000230) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304224522429) (lf 12616974358) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 319495) (lf 3227941) (lf 8191291207615796346916) (lf 319495)) (node (lf 15637815465) (lf 1144027563976278094) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 9371927876426256826426) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 1044959918857977888) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892722831) (lf 3391829) (lf 114361826410558) (lf 13892722831)) (node (lf 11216124826914660876304) (lf 126452763656294) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573321) (lf 1144026463994839116) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906480301) (lf 1022435876628267088) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877013) (lf 3539321) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119897) (lf 981879282807242796) (lf 66524279119897) (lf 66524279119897)) (node (lf 12765696389844702937114) (lf 1144052852273938516) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1859763) (lf 140750105985038) (lf 1859763) (lf 1859763))) (node (node (lf 1319057) (lf 98965107179572) (lf 1319057) (lf 1319057)) (node (lf 125907840311491) (lf 1026919677798547508) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961617) (lf 124803965501452) (lf 123709890961617) (lf 123709890961617)) (node (lf 140754603163886) (lf 1153022670011826202) (lf 140754603163886) (lf 140754603163886)))) (node (node (node (lf 1646727) (lf 3309873) (lf 140750106181670) (lf 1646727)) (node (lf 12550758539) (lf 8926462036) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1080966173204283450) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 1044959919260631078) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3162463) (lf 140753059151976) (lf 11879456911)) (node (lf 12550840499) (lf 138547391594616) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906933904) (lf 9371927887421373104206) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2089199) (lf 1044959923018727518) (lf 2089199) (lf 2089199))) (node (node (lf 14698111115) (lf 3539327) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 8855446056262632734764) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853197) (lf 1080983765390327898) (lf 14832853197) (lf 14832853197)) (node (lf 16443547829) (lf 8191093040436098662420) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894275619) (lf 1035930175722176517) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 9298167918430513791028) (lf 15503777987) (lf 15503777987)) (node (lf 1859683) (lf 1022424877082640398) (lf 1859683) (lf 1859683)) (node (lf 3227907) (lf 7969786161343779700768) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1812062219) (lf 3408193) (lf 120958090723376) (lf 1812062219)) (node (lf 103915728511117) (lf 119855828107354) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 1026932871938080844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941707) (lf 1022435875017654328) (lf 1941707) (lf 1941707))) (node (node (lf 10403094675) (lf 3408231) (lf 1044956073788506192) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 8412526040109193527340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 9298239990318203011150) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 990882087370522636) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832607387) (lf 1080958477495304236) (lf 14832607387) (lf 14832607387)) (node (lf 1135011022429913260) (lf 9372080991117006307372) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101321423) (lf 9372026976508780085344) (lf 15101321423) (lf 15101321423)) (node (lf 1007707) (lf 1153035863748902932) (lf 1007707) (lf 1007707))) (node (node (lf 8412526040113556504708) (lf 981896874993221637) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270279) (lf 918836584202731578) (lf 14564270279) (lf 14564270279)) (node (lf 128108474179749) (lf 140752723279892) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260685) (lf 7305793446681575456800) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155659) (lf 3244303) (lf 1153035864554209312) (lf 155659)) (node (lf 1324114368224616454) (lf 1026932874152804428) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14564335817) (lf 8855355991966666555450) (lf 14564335817) (lf 14564335817)) (node (lf 9003056068993060733092) (lf 124805710135318) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476770955) (lf 3359043) (lf 990906279042613296) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 1144034160575987719) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609573945487) (lf 1144026463994544204) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958059) (lf 140749837197368) (lf 1958059) (lf 1958059))) (node (node (lf 945853788618653843) (lf 3359083) (lf 1153043564893814872) (lf 945853788618653843)) (node (lf 103915996995749) (lf 7527109346167288709164) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486509076) (lf 1008926169741606996) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445818464107210014928) (lf 7674638245168773726220) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14832377997) (lf 1135001673023848492) (lf 14832377997) (lf 14832377997)) (node (lf 3825606689) (lf 8264979113515059462196) (lf 3825606689) (lf 3825606689)) (node (lf 14967070927) (lf 1035953266674679908) (lf 14967070927) (lf 14967070927)) (node (lf 2056379) (lf 1153049057888632852) (lf 2056379) (lf 2056379)))) (node (node (node (lf 106501) (lf 3277083) (lf 936852087592583204) (lf 106501)) (node (lf 3825606697) (lf 1008919575154917454) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 1035930175722389562) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243941) (lf 124809334964250) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11611021453) (lf 3539277) (lf 990906279579484216) (lf 11611021453)) (node (lf 130853696258190) (lf 1035953267681312868) (lf 130853696258190) (lf 130853696258190)) (node (lf 62128917192781) (lf 1026932873280389196) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389500973) (lf 17181728830) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253401) (lf 3424627) (lf 1253401) (lf 1253401)) (node (lf 12416606375) (lf 918828890037256236) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769369) (lf 1135032458745249876) (lf 66526963769369) (lf 66526963769369)) (node (lf 811059) (lf 140752253452300) (lf 811059) (lf 811059))) (node (node (lf 10738679950) (lf 981883680853491719) (lf 10738679950) (lf 10738679950)) (node (lf 46734412128323) (lf 927840484922605620) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401457315872) (lf 1144052852273938552) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 9445872513899808129212) (lf 140751447654422) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 139271) (lf 3227943) (lf 999920074561929252) (lf 139271)) (node (lf 3959775267) (lf 119852807913479) (lf 3959775267) (lf 3959775267)) (node (lf 12249124496039062568972) (lf 9298167921729048674362) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 128108608659657) (lf 1022418281489170468) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1140973581) (lf 3178841) (lf 120959433932868) (lf 1140973581)) (node (lf 16174686353) (lf 1144040758115811430) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556937) (lf 1035941170838667342) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 140751447810128) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 94566053740588) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 9298167939321234718810) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121131109) (lf 1153043559927758862) (lf 8121131109) (lf 8121131109))) (node (node (lf 2885984291) (lf 1144013270459334708) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 8265123228703135580212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345474209) (lf 124809334849548) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002337) (lf 1153040262198132762) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1253521) (lf 3506485) (lf 8560118009296671146032) (lf 1253521)) (node (lf 26941055082509) (lf 139646433132549) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 9372080998813587701818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007727) (lf 124806381420592) (lf 1007727) (lf 1007727))) (node (node (lf 11879587985) (lf 3440993) (lf 140753058463806) (lf 11879587985)) (node (lf 1466515) (lf 139647037456504) (lf 1466515) (lf 1466515)) (node (lf 5704933395) (lf 9298167932724164952142) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992464) (lf 6051198665889813790732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698111115) (lf 927836090164428844) (lf 14698111115) (lf 14698111115)) (node (lf 1126002723126591642) (lf 8855464070661142249516) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353229) (lf 9372081016405773746266) (lf 16980353229) (lf 16980353229)) (node (lf 1684415537923154022) (lf 990888684977258516) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 88253503491431971867082756) (lf 102263642062906) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 9371972909123995729972) (lf 5436416071) (lf 5436416071)) (node (lf 1876195) (lf 1044959917650018318) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 990893083829141536) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 1153043561135718432) (lf 1138821)) (node (lf 1368227) (lf 1080976069681348684) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 927843783457488954) (lf 5302231115) (lf 5302231115)) (node (lf 61029942616103) (lf 124809065988118) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11476885643) (lf 3260741) (lf 1044956071641022512) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 1080987064797626464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 8855419052257054507084) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056363) (lf 16845865022) (lf 2056363) (lf 2056363))) (node (node (lf 10182836929063844724740) (lf 3506539) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 8264979109117012951084) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967005383) (lf 119854821228628) (lf 14967005383) (lf 14967005383)) (node (lf 9445818464106941382832) (lf 990893082486964236) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14832607381) (lf 1144008872412823596) (lf 14832607381) (lf 14832607381)) (node (lf 175925618933792) (lf 9297996781644673400884) (lf 175925618933792) (lf 175925618933792)) (node (lf 14967070927) (lf 1135032458745413732) (lf 14967070927) (lf 14967070927)) (node (lf 208915598884980) (lf 891803990382395414) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 1155205) (lf 3277089) (lf 7969876235535350530084) (lf 1155205)) (node (lf 11879653543) (lf 1035941172919189582) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 1144016568389894202) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755017) (lf 1022418281220735008) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1171471) (lf 3490127) (lf 999920075904106552) (lf 1171471)) (node (lf 3288703017) (lf 1135032459483644004) (lf 3288703017) (lf 3288703017)) (node (lf 101553901283135817486237712) (lf 1035940072535146572) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177933) (lf 124809335308356) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214797333) (lf 3277175) (lf 2214797333) (lf 2214797333)) (node (lf 1507494) (lf 8043708252224643252268) (lf 1507494) (lf 1507494)) (node (lf 15101272217) (lf 1135033558256894036) (lf 15101272217) (lf 15101272217)) (node (lf 2007267) (lf 1153009475066789902) (lf 2007267) (lf 2007267))) (node (node (lf 14899478670) (lf 1008905281637974068) (lf 14899478670) (lf 14899478670)) (node (lf 55531042054213) (lf 8486430114392524308532) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 1022401787203895308) (lf 123710025212113) (lf 123710025212113)) (node (lf 69826438225983) (lf 140752387293206) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 598033) (lf 3391789) (lf 6789194543922755797030) (lf 598033)) (node (lf 11611234467) (lf 125353251864660) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1026922977675739194) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388457) (lf 1044959919126413348) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288473613) (lf 3342681) (lf 140751448539216) (lf 3288473613)) (node (lf 1466419) (lf 131950456012912) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1144027563506171982) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 1022439175700070488) (lf 17114734831) (lf 17114734831))) (node (node (lf 1270064574753816586) (lf 3539325) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 34638576115739) (lf 8412697176895033917484) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029609626) (lf 1026940569861783642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389566549) (lf 846764700808249364) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476967587) (lf 981886982274367546) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 981883682867068980) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 141302345375905) (lf 1022398488803180558) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304291885296) (lf 846766900636844064) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1646745) (lf 3391803) (lf 891816092124102704) (lf 1646745)) (node (lf 11068532857727317475340) (lf 1008926172358901850) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523139655) (lf 8486430127586663841868) (lf 44535523139655) (lf 44535523139655)) (node (lf 811051) (lf 120958091026480) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 3375461) (lf 1044956072983199812) (lf 1204243)) (node (lf 31339638579237) (lf 1144052852877934716) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 9298185947122674466894) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 140746883776524) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12684894363) (lf 981879282806915077) (lf 12684894363) (lf 12684894363)) (node (lf 12685107373) (lf 8855473077860397006892) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 9371972933313251541088) (lf 69825498701915) (lf 69825498701915)) (node (lf 13872496543863466164312) (lf 1153022669609173012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125905692565667) (lf 1144016568389681157) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 1080962874669400116) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 1022413882368851988) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 891816091050360864) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 990888686051000356) (lf 1335431)) (node (lf 1384489) (lf 112159246712908) (lf 1384489) (lf 1384489)) (node (lf 5302214723) (lf 8486430117691059191866) (lf 5302214723) (lf 5302214723)) (node (lf 108203214782563847118798918) (lf 17181925398) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42334217674763) (lf 3260743) (lf 103366441549880) (lf 42334217674763)) (node (lf 11879637135) (lf 1135030260326170720) (lf 11879637135) (lf 11879637135)) (node (lf 1712209) (lf 8412724216084984234060) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 14765490275) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182981059645284720644) (lf 3408241) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702859460757) (lf 9297996777246626889772) (lf 134702859460757) (lf 134702859460757)) (node (lf 14899937478) (lf 1035951066443415636) (lf 14899937478) (lf 14899937478)) (node (lf 958547) (lf 140746884104204) (lf 958547) (lf 958547))) (node (node (lf 990895282853200020) (lf 918833288956182580) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 97322144410151951708749891) (lf 8043699249423435006004) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2089183) (lf 9298240003512342544486) (lf 2089183) (lf 2089183)) (node (lf 141304224719037) (lf 140749299908630) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1105927) (lf 3457315) (lf 1153030367264423972) (lf 1105927)) (node (lf 12416524453) (lf 1135020364721520718) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 8855419042361449857082) (lf 1679437) (lf 1679437)) (node (lf 62129454227497) (lf 1022435873407041568) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1216014781350232070) (lf 3260753) (lf 1153049060304551992) (lf 1216014781350232070)) (node (lf 62125695672337) (lf 1144039658738401380) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573325) (lf 9298239989218691383372) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906676909) (lf 124809335324742) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972959257) (lf 3449251) (lf 5972959257) (lf 5972959257)) (node (lf 3825639449) (lf 927836089292013612) (lf 3825639449) (lf 3825639449)) (node (lf 50033349713947) (lf 1144046255204073556) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056403) (lf 1153022669206519822) (lf 2056403) (lf 2056403))) (node (node (lf 6509830161) (lf 98964099989509) (lf 6509830161) (lf 6509830161)) (node (lf 97926681115941660810297348) (lf 9371873829932193398836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490649) (lf 1022413881831981068) (lf 141302345490649) (lf 141302345490649)) (node (lf 14093884496544365527102) (lf 990883187821690906) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1187975) (lf 3522861) (lf 990893084231794726) (lf 1187975)) (node (lf 1532075) (lf 131950321729620) (lf 1532075) (lf 1532075)) (node (lf 130306960662733) (lf 1035930176930496570) (lf 130306960662733) (lf 130306960662733)) (node (lf 1049465172316979368) (lf 1022424878693253158) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436219409) (lf 3473755) (lf 127558114312296) (lf 5436219409)) (node (lf 3959840803) (lf 1144046255204073479) (lf 3959840803) (lf 3959840803)) (node (lf 8265082710607389065360) (lf 8855419053356566134862) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 127558584336488) (lf 16040911055) (lf 16040911055))) (node (node (lf 1794203) (lf 3441023) (lf 1794203) (lf 1794203)) (node (lf 11585104751532957909018) (lf 9371927868729675431980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218715) (lf 1035947769116541018) (lf 139103322218715) (lf 139103322218715)) (node (lf 7852433461) (lf 7231862348601457147924) (lf 7852433461) (lf 7852433461))) (node (node (lf 1351717) (lf 1008908580172857402) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 8486511179185817124916) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005126304) (lf 1022408384407977998) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304157569248) (lf 990883188224344096) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1006739467) (lf 3522875) (lf 999902483181191216) (lf 1006739467)) (node (lf 103915728511141) (lf 1080983766262743130) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 9371873843126332932172) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958125) (lf 124807187726392) (lf 1958125) (lf 1958125))) (node (node (lf 5570207763) (lf 3506533) (lf 140752253927494) (lf 5570207763)) (node (lf 11363446580124630417428) (lf 810742496564248620) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48933972369477) (lf 9298194954321929224270) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856721) (lf 1153009474932572172) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14832328853) (lf 1026915281966759980) (lf 14832328853) (lf 14832328853)) (node (lf 139100905971885) (lf 9372026947921477763116) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321435) (lf 9371981940512506298464) (lf 15101321435) (lf 15101321435)) (node (lf 13872496542763149099064) (lf 140747420975124) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6641602578041397330052) (lf 927853682350473292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 1144013269855305780) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280612) (lf 1022435872601735188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178765) (lf 140750106132512) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597587) (lf 3326231) (lf 990893084097576996) (lf 1597587)) (node (lf 7046766631) (lf 1144026463994478597) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 9371873833230728282170) (lf 6107521035) (lf 6107521035)) (node (lf 1071984270166999238) (lf 1022418280818081818) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 9887797121270128132100) (lf 3391821) (lf 140749836894264) (lf 9887797121270128132100)) (node (lf 16040386703) (lf 1144037459580928096) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 9298167931624653324364) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389501029) (lf 17181728956) (lf 8389501029) (lf 8389501029))) (node (node (lf 1252013892092182534) (lf 3506545) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9002857885867424759956) (lf 8043699245025388494892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769429) (lf 1144037459110920276) (lf 66526963769429) (lf 66526963769429)) (node (lf 974931) (lf 990910674673270796) (lf 974931) (lf 974931))) (node (node (lf 10805797007) (lf 98964972666932) (lf 10805797007) (lf 10805797007)) (node (lf 13624729795) (lf 8855355988668131672116) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 9372081023002843512934) (lf 53332690018337) (lf 53332690018337)) (node (lf 139104127525053) (lf 114361826410518) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 581639) (lf 3309861) (lf 1153035864822644772) (lf 581639)) (node (lf 15637881001) (lf 1144027563506122759) (lf 15637881001) (lf 15637881001)) (node (lf 59928551661581) (lf 8412724206189379584058) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 140748226584608) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171595) (lf 3424597) (lf 118759872987198) (lf 1171595)) (node (lf 11879686313) (lf 126451891093511) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595529) (lf 9372081008709192351820) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 120960238510160) (lf 1957999) (lf 1957999))) (node (node (lf 12416458905) (lf 3187075) (lf 12416458905) (lf 12416458905)) (node (lf 8120639529) (lf 1008900880974118956) (lf 8120639529) (lf 8120639529)) (node (lf 12765696388194831515674) (lf 8412724223781565628506) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1728691) (lf 140747018321934) (lf 1728691) (lf 1728691))) (node (node (lf 1843361) (lf 1135006071070359604) (lf 1843361) (lf 1843361)) (node (lf 125907840344261) (lf 1080962874132299828) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474265) (lf 1022424876948422668) (lf 141302345474265) (lf 141302345474265)) (node (lf 140754603163870) (lf 103364428283930) (lf 140754603163870) (lf 140754603163870)))) (node (node (node (lf 1187973) (lf 3375413) (lf 1153035864956862502) (lf 1187973)) (node (lf 1417261) (lf 138546787287045) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 9298239979323086733370) (lf 130306960629901) (lf 130306960629901)) (node (lf 893027) (lf 140752723427366) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 3318163) (lf 120960238354494) (lf 14026940559)) (node (lf 12148170915) (lf 138546787581959) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609772716176) (lf 8412724217184495861838) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958095) (lf 140752723886174) (lf 1958095) (lf 1958095))) (node (node (lf 14698373275) (lf 138547391594503) (lf 14698373275) (lf 14698373275)) (node (lf 1126003273486450858) (lf 1008900882584829996) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353243) (lf 9298239996915272777818) (lf 16980353243) (lf 16980353243)) (node (lf 138554908639412) (lf 1153011674492731412) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 29140078370853) (lf 1035930177802911802) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843527) (lf 9371954894725486215220) (lf 15503843527) (lf 15503843527)) (node (lf 827491) (lf 1022425976594284558) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 990888685782564896) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2885902347) (lf 3473729) (lf 140749300023344) (lf 2885902347)) (node (lf 130304812916909) (lf 1135026961187028997) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300615) (lf 1035940071327039564) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 120958627897400) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 3424615) (lf 140752254009424) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 8486313016404165951532) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12544308436063486623812) (lf 9372026966613175435342) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303419314385) (lf 8191093036038052151308) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805747853) (lf 1080958476085460999) (lf 10805747853) (lf 10805747853)) (node (lf 8523341883) (lf 7527109350565335220276) (lf 8523341883) (lf 8523341883)) (node (lf 17114603743) (lf 1135030259722158176) (lf 17114603743) (lf 17114603743)) (node (lf 1007675) (lf 1153040261795479572) (lf 1007675) (lf 1007675))) (node (node (lf 8412526040113757855876) (lf 981896877879017548) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012103) (lf 8043699252721969889338) (lf 15638012103) (lf 15638012103)) (node (lf 134705543946405) (lf 140754333892628) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293453) (lf 990899680899006496) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p41159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d28ffc7e9120e19d28fec6b105860a2246cc7e511b147ee35291f98ae61dec8fb878b12861fa4468895122a547de2b984190d961dec38987170f6247ac29c51f5928e234a8f9c43323e310c401151ef8852109401151ed8f6247ae26d88d286bf1e1c1af410581220e840828022a3d30ad437451e78c4e18628f2c8ff12ad46663c39198a3c70b8c1b351e18e3e1ec28efc5eb0bda008a8eecbc10d722fd43a7878ca3b713b42c58552a3b313b40b485590a99475e4a591d5923a228a8e9c5610d721e9a8e8c56b0a31473e10a8beaa39b1ba48e5c945128e245a8e4d11b1229471e4a98914a38b104c3bd91c392aa1f8c46989510fd2250c3c587170a71470636191bf8ef61eca8dec2b50dd5465e171878704ae465a8ddc5e70eb21acc30151b98186095c15351b78bce1adc8bf51b581560a2a8d9d19312a146c619591af8e7e1462105c76504162faa47fc93711fd44968928674a35b19d446b891d121946ae055828ea3531a648d3c7790f1546962bc8bdaa34713b42c585188f631dec3d851a1892e1b9a8cfc7e90f25467646889531139466e0a18348a3330b8c8cbc15506cd4656468919392a6250a435c05310d6464648987f0a31f0b9c195518d87320f82192c033045a07340fd431b86361ccc192518b901a46264a0882a8203040407f87408097013402580790135461e16e835ea30b096434951838a121d02802c031027601ca800c1cd03f13ff67fe900507ca40027fec3eb07e23ff28c0c3f907f611828bfc78704a21a4a8bec143081645e28bdc4230d250006005800109fa0eca142c02f050a116c0565179808608c40395177849a1af48bac4270d25143e2878740a2e71bfc26f5171808a0ffc039516fa0221b94803516d84fa0b320b5c16b02de0c8a8b5c17f030a0c8a391c7270e461c8433a86191212251c47e483b928220ea449c93f1125131e26380728f27250c3c951698a7614f438b91678cc21e4a8b2c7810d661d643d15163881201ca8b0d1610f26250c3f4886d12460d54337872aa2c3197c331872b06aa249c49b8870a2bb229433a87e5121d059e36f849482c7058c0b38022a25713b43c2912b0aa610c41f0515792a621b28aad1510b4944e64a988e289b71f8c4aa44d589aa01ac26d512d8932103c222510fa21e154a88bd0b91e2610f485e4ee1849a365e06182a69107177c3aa86a3227121be6cc886f128625143f487e3115223444a888e51a56445c3bd8883195a36146aa84e322a6455c8968cf29b0b1e142ae915c9107455488b8883223e35540ab912d19e61b2c24c85a908fa06cc05781ac9107104c2078d5519e6055c896486f90de365c6cc877b1a561d3c3c7486f9b3221bc2cd87810d760dec77087430eb236546c28d2b0a3e220c3ea87a69107157c2b388831aaa32b446884e307621fa445d84fe9dc321bc1bd86bb0f02166c3ea87a290df2dbc7708d9710de456c6aa51178ad6445a8adc55f02ae1e048ad515d82ae456e2c5914f89da1532437cb6f1dc2365c6cc856f10de4574441878122b6315412288d90fca21d446987e312aa453a300c5e70c0145766cc8b6f1dc2365c2b7886f0f02457462a815506c20d8c399867f0f51457e40c892d100d45766cc837f0b361f54871515b85c645728a7c37f229d45360eb82ad04d14456156826c90df1dec1b9837918aa2fa4122837f05a20d5443788750fc61f944aa88d90f6a1edc38f91149dc31a9c6cc8ee10fd2250c3bd914d0f1944ee3c284270aa13b862cd8d9911a2254489d9155222e3b848ad515d82aa0d828adc7d321b544b68aa9158a22f15bc2b88d5519e61e140ab912a9dc336648aa859b0ef6445c67986cb0f6e1ec438f91570fa60dfc7708c5505c644b288bd1550ef6445c38f915722b3030c0d85157828e055c29d8d54a22f455406191171aaa1e140ab842d035a06242a751178ef61ec43349116a2ab15ac2c58d5522a6165467951538ef61b2c20c87b10e3e14e28a7c77b06aa0d6439081470f6a15ac2b785711aaa33cc3c2912aa27721b46cc877b229e0dcc1bc8c5517d209141bf913aa29f366446888830f022544483914f1aaa055c8a987a90e6245542b5854ca2a7454c65686a90f021dec33e867f0d66153c8898d850b1e31542ef8cf3048a1b2c2078674a2ab1e043bd87310aa23654216876119e61b2c3d851538f021ae421387a90e6215428a7c95111a236643bd856f1b2a34ac3b084e30f624456334853891071dec2af8d550ade44548a747e78fce220a8a8d11b11c5453e2af85671aaa32b42098538a29b1d3c695514b8f22198c1aa51498f0a13b42c3842d0a95451e3c284ed0b0e10b42a951458ea21a9c3c651438ef6450a89ec77b227a1fa44a1913310de1f8c4aa91438f6a1edc389865d0f1944ce1ab8719226545064aa913f928e21ba89ec77b10da25441ab87210f6944ee1688354a27307942fc51378762431a89ac4990b4944ce1ac86630f1944c62028658a25f1dec46888d30fd21f8c4a189550f1619743d8512d84ae0d9a895c42d09da154a894c675224f2554892c9471211448e3a286a50f1944863a583390ee5447e3be84e30a71447643d911b92a6254288cc6a70f21445e29c911589c634aa889c5510e7e0d92888c551221f13cc27a8022a21b17a436c82150c45194e033806d0599194632880710ca5) (ReplayFast.packedGroup 6 0x15ac2c68bf70d8619d4893927483b7082c5fa86b917421acc5f28bc10762136c5e7820b17ea1ae435981db0cfa19ec4dc855f0a9613cc1e390f089b7082c5fa86bb1606091435c8ba10d5a2fbc3bf869508261eb42b587b71766164c5fb86c324ea136c46947b78f5a15ac1058bf50d722e8420986bb160609143598be50bbe1ab45f7877f0d2a19e433b86c509361edc33a83cb120e254c48a86e70c4a189c30f8bea8f8319d437391c7120d1ede362849b0cea493c23c47b391da22ba3d6c20b17ea1ab45f786b317ca1eb43138beb0c4a1ae40ed867b0cf219dc4dc87bb17ee188430f832507be0f741eb8bb3078615cc87985f320951eb61058bf50d722e8420986bb160609143598be50bbe1ab45f7877f03b61a5433e867b0cee1eec5fb86c30cea241c4a989150dce125c24d923717651be644288768417082c37c86fb8b2e2fda37cc6f916061ac45f786c3041615ac3bf837f0f5a1eda105c6f916061dfc37d8bf7204e250c4a989510f82082c5e787b30e420dfc93847b38d622fbc361926284171ac45f786c30d7a2e848fd8bb3041649dc3d947c18df22c0c3588bef0df62fdc35e8ba1204e250c4a988d11296247448686c30d6e2f942ef877f0d2a13842768bcf23f6104c5d986750a7e0d443e0820b8eca2fac33c867707be2404105862292031ac435b867d0cf219dc1ef848b0c3e102432d47c18df22c0c3588bef0df62fdc361877f0f661eb64a889531286409a3c5c91d12011bee0ed867b0cee1eea37cc77f0d2a1e2c37c8bcf02ae19f433d91da8df3076c33d86770df22fdc2cb87c08df309143bf867f0df21bec365925501862eca37dc90712a223ec34a867f0cee1bec5d086b50d5e2f945f785df0cea10645d980c324ea0aac3d68201042a479c5f546fb8d2a19fc33b841323f619d45d985e10186473a37cc24512a248444518beb0d9648ac5d941db8cfe19dc37c8bf703b62f3c4818bef0d5e1bec3568ba117ea47ec6cb8bb292071be45fb877b0d2a240c4a8895312864714481895112a6250c93d8be50bbe256448e890d0df22fdc36181db179e465c5c6877b0d2a104c33a824516061aec93c527ba32e2e343599279a04e2fd2481c6f917ee240c2b581db179e15cc5d9856f17b649dc33e867724222fac1ef848b0b92145a93bd19706fe2e32481c6f917ee1b0c8cb8b8d0ef6240c8eec37f0f6d240e37c8bf70ef61a544a889531286240c8e2d1dd1741240e4ac891d121a1be45fb86c303b62f3c8cb8b8d0ef61a5420991c517ea1acc35d8be51606177c12286748f331dec48389510cea49d42078bb283b7076c3568bef0d661ae43cd8799120549d692f91a5a4562faa481cbe517422f041d8867d0cf626e486383c7079213cc200854b219a129c24d91a483b71be433e867b17ea076c58186b10f9a13b42bb85590a95228e4a8886d09cb1dec3d9872106a9076e37c8bf7232e2e341229027129224dc45f894b123a228c47a8695137626dc5e0874f24ea19a433286c30d8e1b2c5f786af0d562e845f283b1088217d42fc844701a20fd411281db012e19044818905125a237c45a87f30fc212c4029852109fe1394273800ca4eb250c4a9886d0df22fdc8cb8b8d0ef619f433d92750e420d6c0a391daa4eb254437c8bf7232e2e34931c77b06fe1eca37cc6f924c62f3a3c5c9530f1549ce47285a6a4e31dfc33e867b0aa6051c813835724df455c4a152638b22498a936c6e9055a0a8a37cc6f917b6161493146f9a4da166c37c8ba10d5e1f5a931c67b0cee1f0a813c77f0d2a1e4237cc59b24da2fd42999197171a1dfc34a867f0cee1f5c37c86fb0d621aac3c88b0306fa252c48e88a324de0a9c15180c3064a2ecc931912d04ce409a937c4370b3615a483a526d8f8e1f1435c86bb0f321e6c5ed8bef17422c0c25382b5219a41d4935c0eb09be49a603882cca4cf477c3495265913e251c4725263894212645f786af174149864a188a992a622a292fc7650d8e1ec292ec6890e7615423c5c9430f15478647591e0a4b70dcc91a43638f0e0d8a92cc65324af08ec1a452558d7e1b1c8e7d1cf055546968d28bb2a403108c2304909880a01ca469c8d3121248028f9c78722220d9488982e905d647ca929c6ad0fa9208649f8820a4a3464402951118f0e1a4412d825d2221493e48489471155493630e86568fd31fa4426524b8d5e1c1a924c6c30f61491e4868674a48b1b3c3dd52438da60a8a8f8c7870e7e0ba417591f10aa525163c389450a9947663c391d8928b1cfc1b347e38fc62512920c49b0dd548fe128836f06c5470e3be84130d4a470a91ec2570d2548ee8f78692a473104c88f52378186124291ac155244948ce12b836f24631af4055828ca45f254c46851e18efa14f429d866923c148b63bd87b6a4570f7c88652298d961eda8b4c945128e21f2475c77912a225543f487e31286234c8b447e58fca23aa8f1c78723c5489e2b38466a44b1e1c1718360a4471e1c3e152218f0e0d9a90fc2e306611e2e905878aa43b1e1c36e87c2a4371e1c0b491daa43323443f489150dd5485e2b98bb2a42b10bc2158022a4271dec3c591b324231dec3b286c70f65483e11e86568c37178430d520d8bd21b5c1ef8622a4171d3c5e052098d4a1e563a78794a40f1f143de5205846608b43015203a2521ec2900c5390e4a)) (q (ReplayFast.packedGroup 6 0xede01683b6813f009c04f409b804e026a04ec0270139028601380a0824b00ec09241238076048a08fc03b023d044e0148112816300e405840b3807202ca05bc039016d081601e8204840700f410141178052045a1dcc02d0771081e01e8206822b00a408a4111805204421e8c03f07a10f3e01f83ce87a700fc1e947b58ef61ed230cc5e10c31213e4a3884e913f251c44f48bd928e22f2476c94711e1212e4a9884a9067254c41947f392a61fca45bc95311f50036489800c911f244c44747fd92261ff242dc91310b520264898808912f244c45b48959226225a3eec92d0fb92236496888c908f24b44234819925a2062407c92d101d2216496889490d322144344857910a215a1cbc8ed072d230e47688c2914b23b445248f3923a491a0e5c91d0395238648e891a8feb24dc3fa48df926e24d2431c93710c522fe49b88be90f324dc479442190f2108246ec87911c1224643c8890919f21e446748b990f222e244cc8791131226e46f890490bb237c42e484991be212241fc8df107d1f6e4a087da9117250444548239282208a125c93f04951f6649f87d8911324fc46e4843927e210a3b3c92f0ecd1cae495872a910f24a4395484b92461caa33ac9110ce920de4878674906b242c33a4421913610821cbc889072d20ce44383968497212c12541cb906e072a3fac83503951fce41981ca80a71fd402947ed8fe6014a3f5c7ed00a51f7e3f58052801b1f7c00647e18fc200323eec7dd00191f6e3ed800ca5ab0ec43508753088e025414781d70bf1479e36085e123cd48a63bd922886ab1dfc1aa435d8efe0d721abc77f06ad0d6e3bf835a8f231de43c851238ef2448a3dcc77b0f7114f63be853c8a831df42a045398efa14e229dc77d0a7514fe3be853e8bef177c2fb45f98bbe17e21cfc045073d11fe022847ea55b17ac95652898f064a22945c5e925154a6e357929aa5431abc950523f8f0e48fa3d6c7870f5924061268900a48b1e0c92252058bce48128c6c045231946e636f91b8a3a71e048e951db8f0a476a8a7c785229d461e3c39186a00308b4800428581ca0a121f0c04507c11efe3c187be8f7b1e0c3de47bb8f061eea3e1c7830f8507e601981f88a9f1e142a7454d8f0a15322a9c7850aa5152e3c2854a8aa31e142a847a58f021e920eac5ed03a90e8e2f583a28c4717a431140ad805e02b208ec0310239180e2f386028c0f179c30346218bd2188230fc5e90c3d07de01981f683ff00cc0ff41fb806607ea0fec03303f90f0e01a83c2878300d41e043c7806a0f1a1e2c03507890f2601a83c886c31e1c1b043658f0e0d928a2c779228918162f386048c13179c30447a98f021ea23d3c7810f4d1e8e3c087a28f431e043d052bf8ef24afa95dc77925754aae01992aaa52f1ac494b525d8f0a49723ecc7d9001902360468692a5a7014c087880d0fd94b463a0810725914b3e3a092cd89de13c401152cb9fee433c2d190d2a5931a2c344809323bd4b1e7fb909b070e41ea962c19d032e021405652c38d8e186223fc47f073f0e7c1f052c1a0260e147e752bf8efa1dfc61d52bd8d46079413452bb8efa1dec6b352b9808a145a95bc40f093211f295ac5810a254ac695892b38ae215bc66d52b199ce15cc6a352af885e03060608092a55b0ff420183a2a557016c00b81faa553010c198529b8da212e4386487790ee221494d519f8ef2467a436d11b11dd1e363bc878c8fd31fa443647938e9a1a7c3bc8792a54f1d34952c69f234d4a8e4328853923a214a950c02f006a132c235529f8832447a8c9cdf31c920bd473b478f8ef21e3a451c6d109821c323c6c78d2326228a456c91d1159467e8cf886c8a17142c3a0529d85a20be294dc95d24214a6617c88f591ea24744325297805e00cc161824d05154a56479893710a14a4e10c8e5ca31346240294367852a0d9a948c05323120282947c6d109821c1a946c25705554a2e3668620a513165c9225287a2ae21ea468c8d112a6238c2d25285a33a1102941c91d11e902d601c80b4a5031b1c30b47ef925a1fbc0294831917206e443c8830a4ff12c4825d04b00a549f64798937129149ee28681aea4f3231c40ac93f1029459e09f9166924b251c492872aa4ef13f43f8c7f100a549d60dc91cfa39e2062406c941101949c6029809b231347143f6412181e204823fcd1890ff1498e2698072a4ab010402182a4a49f1d54493c937124e1caa430c94710c147764148803927e200a465c1b91196473e496882ca38f22cc8e2c9410ff146460a0916781ce01ca89cc7f91282205a893c3a509fd1fc63f881111226204288ec05323222332825c7ef125a22d241ec92d1079409e06f807292a30644145490da23a0e22483c14300e5240e122835892030b0c469c6d3054d22be88f874f22cd1ede11081e68f5b055491f479985d60ba48f7458d90ee221446d44dba2722342105c77d0ade47720edc1db232e2e320edc69504162fd435986ad0d721aec5f28bef17422c0c2ef824509b62f3c3d68669081e2ecc0ed856b0af216345ed8bf7094e1e644a9891523791eb61058bf50d762c0c12286b317ca177c35c8ba10d5a2fbc3bf86950f5a2ecc362849b0cea241c4a988ef113a24543758bc10ea60ec42fc826708851eb626d8bcf04162fd435d8b03048a1acc5f285df0d5a2fbc3bf869503b6) (q (ReplayFast.packedGroup 6 0x4d9a9c2c6b7270951be8e486e6a8db21bc6b8546b88461b7ca2854698db20a8a235c6770d0a119222fc46b0cfa118a228c45f08a21a4a418c0d5106212b2a33c2e904b60d92a32c615040945ee1e283c10d6a45eaa31c02701a21f7aa30c67f0d22119a06dc13f01b62422000c0010139517e20586570c1219643558656a8bb16fc2de870c903f1d7430444939132207a246c48d09251b5636a87c2a8b71fb442e82bca8b3168c8835431a86220e2a2bc0eb09bd515622c84dea6df15749b754538cee1a1423354518d7a4e72a27cf7d283303cca0c544da2ae512e43d838aa89301c403484dca88f1a648e6544587d61fbaa21c69928831d448d351afa35e0cc2a1fc6d9042a1882a1ec67d0d220a22a1dc6bb28731d6c3d4543782660482a1aca250ae62912a19c6df092150c64218204a8070364a01542f81e204420e8c1d103f550b62fd81faa85717f432d4007821e001c04d483d907a1fec04d54298bfa0f12a13c0f3022150968e28844a84703c4088880b102a0482a10c8431071204e41f8812a83701dca0d541fa38a20129ecc10f27b2047aa0dc0b328362012412c0f9029e047c40c8824a83b051c0d5541ba38a0272a0cc0790136053c41087f689cb446c8ab84e4a82f21f443d913f22361392a0ac77f282623cc439895909c9504e38e8727282346fca07d14106a95036216858f0aa5502e11a81faa39b47348d35409846e07e2a03c12b27de03e44038819023d242601a8908a80b0fcc2d180d524fd500e04180aca803108c9ffc56326a14ff646f8770a7f71d4c3aa874717814fe632e91bea7ef212c49853f5a4fa17d29f9c72106a94fc609d830b06914fbe03e80b28c871fb444d8642a7db36043148d6ea7d74fac5fb87571a754fae3a4874b17894fa69668512a7cf1cfc28953e591be255a9f1c27903f14f8601a802f08c94f7e91691510b514f7617193c6a7b7084c31153d9901a205a9ebc86305f54f5633f8364a7a7095c9c853d1844a49429e7c7450f1d4f363a792f2a7971a849cb53c98ffa20429e3c25724414f162098446a7871d843da538985c64e229e0c21506614efe3528790a77b1c7c3348538a713095c9c453bb9832126460353b98d761e8a9dbc761271d4ed60eb85f6a7671b5c1ef861ea76307943aa85f6a75f138c3b09344a75b1c843dc53ab91b225349d4c74f0f1d4e9e3ad87a28f7b1b743de53a58ec6249a9d1c24d05194e8612682a6a73f1d743a0539d849a1a4a9cdc1e505f14e0e3529382a733138c29d5397876217e29cac1f506454e4e1b582dd06c14e461b59186a5f31d7497c538fa34e46cc3da538d896e108c9abc6d726ad4e2e3ae86008cdb19b429c5389a44205f41af538785ba0d929c2c1f50c054e0e3538b24a7031a54349537f8e8a1d3c699537d80e201b4298537b90d21caa9bcc6250c054dde03384dea61f0dbc9875375901a1faa9b9c1f50d6e18229b8c74f25be465491c51f382be47ca9b7c42726a14db635d837b0f514dae36f8692a6d3237c4385367884e15742a8536585ba1d02178c8bf11be249c28182f10ee54d8e1fa822b2097412c257536186720bea9afc7610e8a44ba9aec7e3234d4d6e2b387a8a6b3138c9a25247884e491a9abc3df09154d569a585a6a6a70e741e053518d7a02ac233512fa25e14e43308669269f469c8d987b0a69b1d5c49353458e9e22bc897853912aa4d129a5c8e511c61f8c88d91a7269319743d85347a23614e49a2c6690f614d0e46c853aa683057c1b2533f8c4a146c3b7463f8fda226c31f533da366469a99dc6d90c3d4ce60e881f6a66f230c4a65335a34e4cce9378356a6630ec427f844123aa2302974c56125d14cbe0e185daa65b15943d0532b89fa3e12994c5650ba14c9e1d993259122014a991c6b30eb21e82990c76f263f22dc498531d8d6a0efc300531b924a255298cc33306394bae35992eaa62f0ec497e53158fc624ca989c1430a61195611f8654a6231d1c3148770a61f09441b2530d847e1962939c8af24e54c2e46f88d4a6130dac1b253078fda2124101530584ae0d7a981d2f50a794c061688356a5ff18a4887c6a1221d4bf68a99238a5f712dc2b085d6a5f307d418e52f792aa47d491c52f5a32a469a979c6a7234d4bc62b185daa5df0ec487848afa3ea1f8c45752ed823e20543ef52eb8eb21802974c6b90f414b9e33e87a0a5cb17d4971c4ff25c3230c47b52df8d4a469a96ed1950f1d4b6e21691aaa5b310b42ab854aa40f1064903911ea5af147c2d252c38ace1ae43d35291876243ca940c4130a71491e2aa854aa40f235c456847ca35715642a5516d846a07fa8b3c23d0ca9458620c8538a2a713fc8a5c8bf11a944ce4a1922f223d44ae3a4851f0edd44662bb911389da152a887c3b10be9254e11e8658928f1b6c3dd448d8d0a12324a0c8d90a7124fe314876e926f1f643ef4935804e4a42497c77922c124b63bc914a915f1de4457492b8f0a443a494c7792265248e022912a923b1e1c889491b8ae6454a489c5e125850d9e3c38366824300ec09049118bc24a02487c23b22cd240e3bf89028f6f00ac3db490b8ef24462482c6bd235523ee3c1920680030fbc00048f181c645b21acc77f06b117d62ef85f4821f00a408746178bc2185a0f4c02b03d107ae01581ea83cf00ac0f343b5805a0ed21d9c02d0765) (ReplayFast.packedGroup 6 0x3246f05457851e55bc1464e099bda04cc71b443f887e0dec7048e309d8718b46904e098d761cbc1bd87a90aca1a2caba87a30d021cec39e878102e2061c0c1828d05861f5495487c303464b42090c129024135ae5539211156d35a639e8330887f179c35d872f06f61ea42b385eb078e15942af868b2aea1e8c2f4825f1c1249dc761828f2ade10fc0bb830f02323a747108e911b7639dc01683f1019a55cc09a822b0ff61fbc01e80371caa0a5c964443f83661cf43978193063e051c2f485e724ee3a746f98dbb0586179c2f583c71d220ab42f491fd087e35ac6518d691a4210f428f8e931d2a101ca2b4d6b8bce17ac1e38e9123fa18b46b58ca51a46147c21e8e951d26050c90cc4070a6110fe8fe85e70bd255646c38d4f194e362c27d86c1082614fc21e843f243155ae47088d6a3fb17a48fe9559076232d4ab2c627195d47f63198629195a0ec46954ec38bd2179c35d872f06f61e8c70492770f52159c2f583c70d1655d439e817b0146063413c832323fa3b0c73b956b1d3a3a4495585f31c914aae2f385e917c22f943168be29d871cec39e823b0692016476151fd86f6382413c868b23f94a4eab28eb107da3b12721ce432526393a93bc7010ca138262f386bb0e5e0dec3d485670bd60f1c2b2868b2aea1cec39e85e9051a0a240bd80a3031a382411c865700ba3b0a6fbc137025e37da704d2771c113b0e08391de9c133b0c74e8e631cee38846f98e910452034ca8f812f01e60fc4176810f1022494401d8e08a4ef3b0c39e85e70bda1cbc1998135063e07ec955832500e201b410b91df0a6203bc74e8e631be63a4472a8e9501a60fc401e9276aaef20440885575806600bc1475573819a55c603c809aaadf179c2f6940aaadb04f42985551aaa22faaab5cdf305ea3922ab4ce930b463a52721c225043e390aab3c02d0056392aab2c3f507e23ab26e1c0cd01aa370a767c7ef0fd61fec003c80d000d3b0e014802d1be939ce39d85109cbb0c3ca8f4e539ca639cc10d8e5c9ca708a410f8e529c773b0c71b8e3b0b3a38d2761cecf1d7a167c7614ecf8b461684767556382860ff429855619036047a32ac7030ca9557e0348067069155760378071069151be34b946eaab7173c2e287a0aab3179c2f48d332aaf34943138d2caaab320c63f862918f9554e096811f24f214a2aa8c62717dd1fe63fc81b8aa9f179c2f4954d847e195c0378348aa3f179c2f6951e9cf735ac6b486331ae135ae314862d1ad539e68ab885e9b7339ec73c843d1b71552e2f98e32aa9304ac08f5547911e206aaa2c03f00763832aa1c73b0bd217ac28a851309060f82aa0cee31da61db4744553f8816195aa9ec339173554ee71c8ec10b463b32a9cc5e70bda08e40fd52e58d420ec497255379d6613f476955359c6613f471b55338bce17ac1e2489b91361fb2a98ced31d92168c72055178062545aa97c73d065554b620083c4aa57255489f8356aa533a141c38e72aa4f38e474083871ce151560729454aa47050c039823b2a45549619282a2aa4708dc145552181ca135aa8fc23703f554767178e2b05ea37b2a8dce411d120e1c73a551985861c22a8bc0fd010a477aa8ac7c52489544e36e87c2aa231024381950f81d61372a86c37b2a171d643d445998db616643e155098d861d848df53858eba4e12926c3ff2499541e01d8f2ca23b447429455058cee19fc15355038d6e1802926c233249954061cc83c4a9ff20ac406810ea9fb07340fb435f85d2096c1af54fb8c1208e430054f98d6a0ef430454f78d7a0a3aa42c747290951de28f876128ee169a8f8c041036109760b4892b02d20974910492b8e7e47c212ec69104b6097449554ab876252aaa7ac23f027e0d229a2c4e30ae64d129abc42309724d5aa3cd479126153ce213854aa9e308dc0ff54ef8c524c62388c9310ee51c3e38886770e1d53b635784cb0e0d152639f85430a92444491054eba32a14faa74d1a7232a4582a73c8d122c1539626d92d6a9c74bcc8e591e8a9c3530c37354dfa62a1dca8f8c553086647c2a6ec3df0a21536e316876ea657103c23c521ba43605a43489220a20f18cc3b750f3a1e64cac88354d9874a17d2a6bc95711be1dbaa6ad11b24bd534e2bb914ea6bb4d7447e54d18f8a1e8aa43c6a306720794a4354cf8c4e1b048f454cd8aee491aa65c5950a2d532616d832aa98f46fc335835489f3218c46f892705f613e43b954c58ee2530e46f8918a9830ad413454bf86724a728f4c69d23d152f63378353124952ee3659414a973219446082f9296f1db427f488791e6221aa5ad3e5237d52ce19c82d1124a24cc3b854b1a6a60f041cc8510a95f4a0c46b54ada952111aa55c5f5088252a645288f6a94f08e40ff54a5880a0f22a51c7cb25d15286361837f2829527e8b088d9129a1e42943d287071152763c1949b85b61d02a4cc1d70c11525e452891ea92b0ad41c45493848a0d52a37c6c30ec218cca3791bea92312dc900531992b2255c94188df0bee1dc40eb9318a8e70ab4a39547ba8f62562a47c1f50d6e0a22a46c1d70dd217dc476c8ed122d522e9fe8956a91318cca43c5f729061dc2a42c6330be9520e4768932a9034a0c9da547f85220a340f68253004551f631385f4a8f723843745479a2361ec2a3bd1510f6151d68e487b0a8e7075c144547189da)))) (q (q (ReplayFast.packedGroup 6 0x1d3434f933506b21c8433591beace71a7c3a685f6ace315ec2ac84f490fb1d843a2887d10f659be3f1911b27f34fe48d344f589e6058c2a6854f09ea59b6219802289e713cc218854aacd7109c05586bd08d159a639d8692accf055416e930e898f133426356658c66598ea459508acc3557411f865aa8f71b0c34b95090c6651eab2fc1e52c9639e4a5f565d8d2e596c3f4964aacb7079412294c0a4db1b64a1f82150c4a49b2b2cc6d3049a0b0c35882a3064a0a22b1dc9430cd658eab2bc24d0d621a4aa00c4b72801595627694cca8171af4a7b940b05194c0e2099302aca75314374565182ae154ab27d3e52a11593642b894ea67b4cf48df526389a2498ab25c2d1292559260068827029d3b0e3198ec2ab371784acd56478b2a4fa2170c77b05c1081610f8204862704ec189518b825e462aa4fc56d293d521e3aa9486a80b04dca02425386ea094aafcc6992bf10ede1f483b6abc71d84af155c981f25722a5ec12b037119c633894bca8bf08fca2f54138cca504a97ec4e325f94c5e3a99316a9fb032ca7e539f8bce4e7aa32c12d023d506e0978110a623031ca0d40db847e036a419c21f28c91fd63b193108bc7178c41945e58bca1fd20e5c5e503951fce2f287f2872f178c1cb56338d6a58cab14c0e32c5156ee11c95ba8c3b0ffc30e560386f2580aaf5c36d2bd550b611c942ca85708e4a155597880a565aa42c69729095436359950ca8af19e4a2b53e3846a4f8a9c1c69927054b662bc92d892271d9448949118eca244247dc6cf11f523c611d88f0aa0f00e4a83550187f25402b22c4032a654dce3ae937288ff0fec23f518d87f24632800c0332001590e36f80c3055544a632287d485c31784894921085bf0b8416f563fa3de1e640ac836485231a541488d190d2e1a7434d86991a2a2cfc63d96331a3952fe3a594be889f5144227828aac67159ca86562f8f8a4592148d62f05221eb461153a385864e8a148c29117760b44b1f96330b2e347a148c2912c5d58feb17963f17760a46b218d1d05b650ecb1783752c86347434a875b0f46159c63d86a11a2a4e140fa8701052206341915643ac5e0dd45268a490d3e1a9468a825318f559061bd87a6ac7f0b44b198d1f0d9e1f0ab1ec1bd037601cab1dd15706a958e6326931c84a71d740fa890529f2094c127802305c2046419156378abe542ab1ac4270aba153a9d3c377274d58ce1bf94110ec2346ab18d5b30c3d58be59f86a70d521a8c68e8c7b1a2a58bc3e28d1b1a3e1d842b3950b06f20dcc5dd8c2305a20dfca08562f967e1a8c68a86a71a3a1aa463d8567264558b62c6835aa823197433194108dab165c36a562b881614c2483c23b120d58a611a82790599589e11a81f6ac4b10243819623847a196ab10c3f301ae1f7ab0fc6b90f5156ee20295baa71707dc9c581f8ac3b087c2f981e9838a07a2059c3cf001602cab0dc259053e023230ec61d07c1586633e8490ac2f1ac43855615805a22343f780050765584e34386910929458e11e9162812302440478692ac2303a426f42df85be008ab07c02103f15836243960b81be135ab04c6d108461abc34956078d4a104c22053658f0e4d92b02c339254e4c5498856038ace50e28bfd30f22fe58060ad95ff82b2477aafec40f088157ee28f87730e3e13faafcc2b525e657de8e586eaa2f717ac2f4873b0a221c6e1fd83e0855345ec1e042a185521a1c15046758e3a1c6c33a55f58bc21b048ff55f3a21a3672af8c5831a0557be8868d76abdb3644a85c6b32a1557ae8c3875b0cfe1ea2af4c95d245945eea30917a88c7118c23386b52a01579e94185f8a8fb1a5ca3e55e58d5e08f4381890908c1578e3a2934eabc31b3430f51138b16444aaefc14f1042202aaeec3ed072611c41e7542f825250baaedd251119a14aaaecd1c52b59575e3558602abab201cac055d380ee031c04e55d180e214c2ae7c3932b5557360e28202ab970ff403955c9804e035409592ed80764bb23fcc7f90139571e928882f0371571637084d4ab87093414455c18b8256fe0a08530850f0a1c33f8290ab7b03bcaa4554789260f421dbc4fd072650dcaa383b6ab7717f432b54ffa9fe06e2adcc1432b4156de20283c4aa0707dca8181faab6b224c1e840b180ee02c29cfc2db273d56ce1cc83f9078156c622a84d6ab5f034421e809cab5b01e404e55ab87ce0f3aad4c23f00e5569e03b80c7016556961c983ceab47457c9f755a1847e0d22a22c03f28890056007801500e50c4618883030e81001e8e28006ab3f019c0358530ab3b0e6c1e1559b924a23f430d51738812170c8b95599847e195a189c11d060a0c4c3a054278dae1882044c12f284d021e04380890d25565e2fe83c2a9fb11dc0595429880a50a23f8c22d29f9122601487f081c300bc0708072890312042448692ab2b1b7c24555938e8a469aac8c37f048a13924a3c593128d50ee1bb943aab1f0e741e3558d8ad205f48b2429b852a0a6c349542b880a50aa102c03d07d618543f688490409562e0368071078a007c08e5589805604b401d83f727a1561e09580f924ea047aac2c23f046e180aa11c1292845560e3578468a31706e48c58110a2c703ac8b1558180fa02c2abfc3831d1955f61c28e62aaf7398c1c38e76a80f0324a0354578d16515aa73c4e329cd55e605f8092aab3) (q (ReplayFast.packedGroup 6 0x118a87cc33921f24262b52d0810ca15a265d28be72e6a2f4aa61d7230dc21f3c35d82ad06f60934035950d05121ea41928733066101aeb9186e10f9e159403550b19086080a741c3c508bd01aeb918e832dd21b843e7837900d5429ead9910c9fcb41948588fe50ca644c48b185fd214d4ed610a832c80d70b6c3ad86e12a164ed418e8f9520ea08d486b82cd00d6196aa15c6332e7d4ed6a8586e11f2a43e6840865121ad4206a1f96892219405ea6794c30fe93e56312943f2d853a0eb9186e10f9e3a0c7b6c6b92c053d9e1d28b6d2a025214886928316e624e43fa4e83ae461b843e785651d053c7e312862d1e1f50fc5b94f098e421d8c1ad8b73048251a2741c2b52e465ba437087cf06f218f273fd0f9087a3c7a4a9c74921421ddc27e8f6c8c7b2caca858b6d2e262cec8a4973516ad118e8a48b3a85535c8c37087cf0f021d248cb89f313de27c44fa93b516320ad4b5287970f361e74b9b8b9106725cec6298f0f0c7a41943299749055250acba390b085531b844f889f516320ad483286532e920efc1de8e831cfe179c34e8603203e18948b1823d12a624247f286d9221a02a413282a908c6307c20686c52d1d18f6370955d2abe4964ac290051ece0d24086810b0382050c7ef8f952116148c27e811f2102206c78492510c7a077c84785fd202d3c2606a80cd210e11547844f0f981a5d2c8329131046a58a4b1382cd1e1e008403580eb0782429e853843d21415d2e4fa955d2abe4964ac290051ece0d240a1908b09fa4204ad993530a295d2630486012c52458c22f57478c5a50fc62d51318c06182411e95b3221a44c2ba2c74906660c243b9881f12660e9445e84feae8701bcba0c06d0cb53f9678790652162038c7f2573f8d3a17dc47c887910ae2464134973d8cd61ba2b9bd7230dc21f3c1bc96a5ae46465c9da8b190dc21f3c3a4973717220ce4b52973b8d3a0794b9cc633291217dc3909298ae6f5c8c8cb86e10f9e1d6cb0f8c0d0aca542c62997132e6a307c8a48c3ca76b5c8c37087cf06f64ed2b99c49b0dcd4ed6b9186e10f9e1aec8cb93b5187a155ca8587a918a61cc496c8c1f2e26595460657138d8a18cc34b83b109365214476c8ed0dcd4ed68cb97230dc21f3c35d87490aca543462986970c665cd4606940101565ccc60f86c52dc61ba41d2891908d221e49da9712ae6b1a5c271874908260ec4b699485028e23dc45288c3088e141404a810903355cce1569731849a48c2b97c1ab028e58b6b1696e6ae5b06fc2bd815703554a1e943964aae57529486357298db21882b52d6a518a55ba637096e90f9d5a1e2b2950d0c425a1c311571984020ccc19457158ac602acb8c9714ae4f17843b1969aae4b158cb3d57238b0a544ab90c24111e55c7e08682fa86bb1dfc46a88db124e1be4337835c89f31d2427c571d89fa1ddab8dc3750d7a158c05589052aea06640cd81f503da173c08c93ff08be10948f7805d07895c661ba81c102365bc2b8bc4190a7d5c5635e868728a653dcaba81f3098d5c4e33e8691051d5c4603c809e889f0e74b86439b849a0e6c35e824d0bce4dcc0fa844e8737179c35b937307365c320eac2550422075221dc43b0dd55c2e40f970b0c055c3e9b99385273e0e74b85570da6e64e14b85c40507815c2625b97078846119ab82c9030b1a5b9ab81d1f5227e5b9c605890316515c069ff85cf2de14e563ae9394adff0ec4b7156fd8ec65beea1f8d9ea2eb1abc8ba56f78c4a1914b7b56f981c602b2b7bc7710ec6367ab7ac6a911e55bce1188348ade3158c055819caddf10642a052418d8a4902b76c62d0dd15b7e3a983b12dbe5b9e27196e6add74a0c8ea92d4add31594a1d54898d2e5222b73c4130a7d5b9603b809b283e569ab71c6970c665214b70c8ed0dd15b7ea5785f8adbb108c91b439b87361a4ab6dc625287d5b6633b96d78d0a1182b6ac39b078d5b4e3a986970c66138c1d884130bea52bc29f56d1833a038c96256cf83e2008ab51d6912d460f02b66c39b07815b2e02988b909595b265e983391ac95b1e31281d70c055b1609e811cad8718ccb5756c1808a0f7401156b1ad6224c2b5fc6850aa55af680082a305565aee11a9696ad73189c6cf56b78d2e189ca6788ed27615ad624b845ead6708041985469842a51a27f2c23d05993f767f2838107063f72b34d6690a955ac67418e7f10955abe3168d88ad5b1b6410881d5294e1882855d0ab1eda13f48505063859a0a9a7f2d063070a3f92b55c4e30a7d5aa602081aea9f756cc30083ff29f55a9e07582cc928b2514348854ead4b1594a8554fba9f6196430056a3ad2201c420281f70c055a863b186c10c5a186498f8770ad3f1a74136569d88be119c01a91eead371df42718924a40b481430191310c115a66a61876ead2f037416656958b065a4e06181acad231824a7d81f6a46f1b7c91b536585ba4f1c0b2816123be487c195820f061a4b349b2568fa3d25a368ff8914ac3f1584b0f568b8c661a5c941885311c25214136843d0ddd520631987470d2e51eca8482ad12b252041445689847e5a1e1ff865aad0b1ac4386568385b607b4b3b5681842a50fc194862506661dc28c3c257230d59fe05d848cacfb15fc3df567b815606fc0cc56798da60b0c3588709051218940eb9672acef095410781d4aceb4a9c4a191572236) (ReplayFast.packedGroup 6 0x5bf4a1f96171b3e17242dc84d10bc21cac43494bf03ae52c43025699849a1d241d886a108c6271c2fa8d6711f221a4a5f81d705125a3e145817929a513d635896170b72134427a83c103de181286fd723002e437cb44c7cb06f232e4a8594059b1a0ec4a02562789da1d02a4cc6250c5250fc6cc54059b1a431cad994a5221a435c3148d98a1bf5c8c65f90df261b4c346b353958eba1aac301870b03e216e427a530d82ae534a86fd723055a1f3c1df8b7d0d520abc8cb801700d609143bf87490826271c6c986ab0eba415c31286ff0c8a367c2f0876321be4be61c0877125b324cc8fa969b069e5b9a86fc7630bc2271c6c9841309c62ba4576877f0e9206fc8608ff921be0e1c3b8909d12725d1447986c92809415e35586d3287e1c2c3008d9f092e13041d285e10882341444e8f038d9247fa4e3c41309c61d241d884630bea23bc47b922f114a230c91c844109fe15ac24b887f8a3606fc2e944638c4a18a4b7d43bf95de2bac16d87490d620dd4b41824d03ea0a341448d93012a075c1d886a10bf223dc45293c51ace15dc27a41f586ea1d749b9938503ea4e5497c9585080a0a1c053900485532fe43e58bf280d7319c3e58c60802f5c8c37087cf0aca01ac154972308c6005c37087cf0d7210dc3a4859b20ae21fc19c82d1138e1d6478183bf0d3a09140df92d910c6237c17d8777021a148c78f814706b621cc8ab88e110f647a4377838f0d8a20c296cc245131f21c4ac543bf85a23c0c37081bf077e21c44c786632b153e560a38f1f8b0206aa4c7c9192e7a3c7a1dfc98b131e59a443194bf03ae1824301930d077e4b6278fc87112320d6c37481470d8a5a5459d4f038c4a3c7c301869d03ae3f924e3c2d106721d247ca89c72e7606fc78188df0ee21ddc3b1851b1b12405e95a8f678e7e4f02781c24510e224641ad91e9028e1b14b4a8cf0938f3e543a48f6716da524434b8b3b0d8a1ba4b71891910c6237cb8e82fa90ff1b843e790570d72270c4e38f03160a091480b8759293221cc43f89392cd2589c199930cacd300841de9690ac4f1d241c7877103661c84ac5c581297350741ad54998d3a214c470826d23d21bbc04a86c5092e119c2118bb6a61b06fc2c0832b231e06ac172815300454b6692c930d28d2096412a93c122630b9c01150178dc21f3c82b8b05048a3c0c5f39017066644c443981bf0b020cac0d582cf028e0d6a898c69d2506214c470948504da1bbc1d280952d69405e5f386e1202e2fb4a1f910d21020ffc32d823d20c9415e3a4837b2a1a5004126961f1f2a241439881d720ae0ce4a5f8869127a1ddc87cc51b2569415e5f38bb70d2e17dc36296e09fcb091413492a3297d3f5eb4c91e8802f118c03582a92e463f5cb9686e10f9e415c19c8749002e2cacb61973b21f232ac3ac92d920ca44c4b138fb78fe23c261728330802f1b843e7905706721a6c7db90f91e121d6496c90652262589c01980171fc94b66aae92592b0a429c84781f7261a0954a344f0985a20ce43bf87491e120914b9d92d91aa633c42c181bf2e5d43e63cd86b321f13ede16887490c4a3c7c7ca8fb7048a1d6435984e30c0618040eb83a504d2214ca5c50578dc20deca868f9521f13f5e231806b05525c8c5d2869b1e06271c4e1877f0dc21f3c3c08fd7160a091482b9499176e53145e9841324562fb42f086c12d1d531636f842d0af213d412a9668a9332e9434d8f030d8a5c4c207968f0dd22f9c2f089170eb22fb4427910d04d256cca4c52d98d361b14207968f0dd21c74a625057974a1e6c3598be72dfe0ec43608bed2e5650fa7ebcba50d760deca8687a917ce1cc4b898bb725b25a227dbc6250c5a3e46a1f8d5a9e0718943168989a87e2fb249bd1f5227e24d629f867306b1118eb9186e10f9e118c35c843705760ae415a82ad00d60aa42cd824f160a3c7c19c89370eb2542c49a89332dd2562a49ac989131a1d243bb87710a4614943b187df126a2dcc421943f042a081c82b8f0329ea05e47eb8fb72b0e3e42b74c4e305a2262c4c782ad0e9222f44308953297e2dcc0eb94690c12096412a83a509fe146c96692b4ab1759545ab49538e925c9a49bc3391e3e1b843e786b91ece524459d90f9126e2d5c213846108d216e40bc9634926f0b445b686c50d2e177c4c4898d0efe1d24271841912a60bec432885f10ce4a0c479922f1186521412382490a7e140c1d783ab0292149449b49539ece2db478f8989131a1b84084810d0216562c49c87f512a642045b9558b8d2e177c3bf928311e652141238249075e0eac49b424f8d720deca8680ab24620a1c348824f08d25c04ac581faad871894316943f19655ac63629732ad4b0bec3bb84fd2bf95a8e339835aa9871b7c21686928c7b0ec4a424463856a0ab403582a92e461b843e7874929862c145958f1f06720b442318b5709c618f43cb879b1e125b0c877876316e6443410a83dd2d460b9419650efad621dc2784cf1f0dc22db47b383b121425a948774463856a2c1416883391e3e0ab43a4846303ae0be442f886922ae24f43b88f09028e534a231c6e10f9e0ad4595846316da1acc3ac86030c1210141e0857709e55b0e58282d11316263caae955f2b0a401403981c1214e075c0fb82f90032217c43480ad22ae24f40ca8771028e3c22853c6030c12429c9864463ae26))) (q (ReplayFast.packedGroup 6 0x2540c9406b80d65c8c00b80190eb60de4af6943b15ce2b8c65e950b0f521d4c1d886770cfe5af44c781bf05b64024b689677221e0424b3888f71aca230c2718504a0131894313943f1b39263e83695b3294a57cc313907885530ec43a985df08261a6c94191d511e6443c371844080d75c8c03580ed8aca1f3a035c2b5002e5c8c00c943b16f50066b9187ce802f006407686b90f96465cb91801700d61d24b0182a90672402431290a7037e263c46f87710eee1d8c28d90171b31263e5bb824505a2263a853c6b92c0615843e59633049e02ac126837b2816194415f820f0db25a1a804c3390d724024a1f9633015609341bd8d991b1a0a3c3fa81d712662184a5f500996ee091416883390efe06fca1f8d990bc21d8c27c898e81db00642b19723232e005c03580ed0552402419c87cf0da60b4400c84cb0efe429c38082c32dfa50fc5be8d9f048a178427c887122fb06fcac550a78d5e1c2c7ef837d20e94026b91801701da0aa400c87cf232e01ac2b184cb0d5e1b4c156870b0e923f7c5be837d20120e140df8ff2a0130ce4b2f964b1b2621c446f96f69fbf02ac9a8946108be0a2c212942881db00642b180ec95df0424281453b87063f7a076c53b00325c8c3e784cb15de2bac8cb801700d61d24076870105860b1416396fd16fa091416d900900e6429c6c984631ffe24e486fce970ee1429e3ae9638a01307041a3811b028a0cbc2db8297035d03b6b9187cf00320b6c26586af0da61c2c57581bf01da1604195833122fa174a7ffc6a32506214c877826d074a025422f4f51aa02117a29dc0192e461f3c8cb801700d6437c5be965509961abc15686d30e162bbc575853b070a0e040df80ed1fce3fcc1a28347061601cc4848f5108163ffc27e900881db02a405c80ec8a77359c26586af055a1b4c3858625048a4b642718359126e21d447e88d90a7e429c29d52d9828e4b160df8f1ea1df1a8c2fa50df855a132c1df50a7881a19a420c856b1a0a4d5c2458d9f0796415e3b18616877f0dd405594612461006600c85650032170c2e385b1232e5c8c00b806b0efe1f3c65f83bf05520ce416890570e020b0ca1f96fd16fa367c12285e109f221c4a5c505786721b4c1688749214e15646b390572d86364a853c70b2c2e1aac5be930d1b250efeb918cbf0f9e00642e185c70b7e16c48cb801700d61dfc2ac8d6708260efc82b8d930d561d748538701058650fc301860116fa367c0eb95b3048a1aa42f08269109a47fc36494cb1a09429e65f85591ace415c6c986ab0da60efc385864d035605dc0be8f6320e613f483693532569415e3a483b10d42118c2fa88ef245e39be7ca96e6938f52a49e244f5868e046c0a243bf997e104c3bf87490b360ab41df8b7d048a0abc35482db09ea364c3ae90570c4a19146cf85e10ec64be43228d9f16fa09143bf8749214e178465f8b7d0d52104c49c893311e65c0c36481472d2a341227ac41309c62ba4576877f0e92177c1d884630bea23bc47b922f23fe22944619239088213fc23a85252c4213464448574877f0ab465f8aef0e921ac41ba82db03ea364c1d886a108c609342fa828d11ee025445293c48033465cb91801700d60efc3e59689055232e400c837b2a1a501200cccb90f0200621dfd723077e5cb46b343bfae46465c00b83bf05520ce43e78aef15d6134416182c5058e0df484c955d121e4b12268d723197e465c00b806b077e0aa427a87cf20ea0df435884d12d32364a1dfc4f52e4632fc3e78aef15d6465c00b806b0efe1d241df8b7d048a1aa44e38d930d561d7473787010e0a50fc30186011b3e075c1d285e104d2214442688bf245e437c6b38785298a34142078f02a1bf138c91c887f89fe15ac43f4e6fae46465c00b806b138e364c3ae87cf0d561b4c16d8aef15d61dfc3a48e6f1ace1e14a6293951a0a19142078d9f0bc21b244798939214f5bdc74bc333065539be4e38d930efe1d242098e6f20ae19146cf876320fa06fc7ef838325b25bda1dfd723197e1f3c16183be89eb465cb91801700d6437c15484f50f9632e43c082ad1d2e00665bb930d1b1a1d6435980192e5a358200cccb916ee4c346c685e70e9214cc271937b0c4a429c3b18d990db2443491595b307ba5a4400c8255086a1a4a853c2d106721dc487789332aba2184853949983ae52fa9bdc2d10efe50fc3018d9903ae17843b1937b297d4c36354874903ca0ec4a5f88f50bf13a5e3a486bb06f654346c683b10d420934a4c82890bea075c47c8869297d20d60ab857b0a9913d6b918cbf0f9e2bbc5759197002e01ac86f82a905a20ce4156877f0e9213d45be837d048a1aa44e38d930d563a5c6b38785298a341420788350c8a5bdc6cf89390bc21b244794835adfa50fc6cf85e10d9213e441a4e978f9e1aac65f8b7d0d522bbc575874909c6104c84c8e972aba557c986864f29ea4b1680292c4a61b1b4cb7e943f0e16221c6cf84c10d9234124e3c9c7261913d6b918cbf0f9e2bbc5759197002e01ac86f82a905a20ce4156877f0e921ac4369824d2d32364c2f384d11ace1e14b2b843109ea191432696f71b3e0f0449985e10ec6218449294bf05f613ec0eb968f218d1346b9187cf232e005c03582d106721d2426896c38c8a5bdc6cf89531265134627197230f9e1b4c3589197002e01ac168877f0e92) (q (ReplayFast.packedGroup 6 0x15b4a72968ea1af4264b3090d6ae770ce4b9d574183ae5cfe1268904ae7b58ac2059740ae6f0b6c08d8347063d4e7635d843f27395cd620183c8a2bb4574afe572f89c22bba7ebc6c10c5a1d8c7eb572b8eb21acc30457278b2e1f0ab64c51f0e9218f431996c925061c7c49c876e91a312642b688d124715c6e01a80330c115b462b58538ad9f5b3cb8556c98e920ec4971863c931f104c27189391266475445e8445131e140a26dc4db24715a3e2b6929eace318949d953938b2e544a893c749117e237c3bb87730c4a1c7c8938600a62f138c98b4fdf86562a26aae9312877f147cb814017802e15641df94d28deb0ab40fa43bf82ae005a0b6c1cd0515038609d811c8033057c9c9401780321f240b686f50996005c070834b0e9e1e242b183bf2d922f4c1688a8906fa2d5c12292f31292250c431915705f60d6c0848147037e065a544c6d30d5e0b0c7ef870a877f1bd42b180190f9205b46b284cb002e03843a78a891296252442988df05b60efc5ab82450d4e59c40df85810656174c199851b0eed59c636986252da2354c3ae914c877f0b0c1df4a89950a2a2497992a716ae094c6a9416d802e1d3c3c780190dea1abc265816d258945f62f086c9083223ca86fc4f1020d1bd600b80e100321f243a7878f129625244a1928310c6455cb388d65192a437c5e994bf05a21bd4b478b57048a45f2b47c1d7049a0b0c144828b030a05e478f54b7a21e0ec4a5b50df802e00643e49671192a1a946b2874f01c21e3c4a488df1296214c8ea92830da65a3c5ab824505b61bd4b8d8d530eba5c9c31286451ab61d8c86f5727a29a180424b84c1074a57f466e571ba21e5b4631286291f211bd637a86ab287e354c97f8d5aad1f1ac41ba824d0586523cb478288ab170914168958aace3005c3a780190f921e3c4a184e3245e5c9c0df8f1f028e14fc9cc91c7081a15ac63b84c1246d57fe322943ea74b17849d2514d8d561c2c301d14d0c05478eb4484fe93eb18a465949f1917e1d3c3bc85df221e0ec4493876909fd21fe86080d51d7e14147b8843d2da1038600c87c92e5e5cac8f180190f9227d44f88c6509c6005c35784cb0e9e1e242b180e117220ce43c78949128605b445f922f10fe0df484c955d2e36158c35784cb0da215f4b3894f5121e1c2a43fc56309c61d3c055940108be307c1d2887f253d038600c87c909c6005c35784cb0e9e57fc58c92f31292250c0b688bf245e0384b8dcc1f253e15acb4340e185b6158c4fa86af09961b44211970929220e9427f85050a3604242be848b0ba654048c081c1030a1d740708345063d57fe2b189f513e202ac129946118a65c6c0b692a6a3c75cd4b95416585c6478c0b292a92bfd5cd600b80190d5e132c3a7878f27ba05b64a1922f129222fc2b184e30e9e051c29f9399081a15ac233846102da0e942e9851b09fd5cae00c87c92e6a5cac606573580321f24b93972f987a5cae0aa92c4ae4f005c3a786a5234e250c91792392dce15acb8ec1472d0d5c5e9c2870103e95c0e29185252b8d5c068ca92a68033005c3c48018adff1a243a056fd896e174ab7dc2151ab559ee2b183752cf559de2c19676adef04240ca56ed8dae187ab74c5b927fd5b8e337872706a95b8624b85d28fef1f643fb56dd83ae0ab414556d1831a3c4a256c3f50959419629d9064ad8717cc1da56bd87ea571a256c0d1095a0272984c2dd26115ad61d895fcad3305a48f1568f83ae4e5c6a956898c4a0e943005687837e06aab3bc4b72db9405e1d89016ace3174c0cb851b15dd58861c4838d07ea08ac06a81352b8d580e9e98bd2abe7103c479486b88e2185a1a1c86b068557c63b784f7290957b60eb82ad04820a22a23c043008a188a858c6910515072646f86990ef21784360862d0ec622c4a5c89270ede511c373833f068207248589620a9ff1b04b7651c789c65c5a83ec413088914ee29d907c895b471c25654f9839a0cb2a5cc6c10c5a1d8c30c5495874a5ad28b4d2f322d25252a54c6b70c0952362ac815f29a512a625480cd0dd619a422251dda3ba06e23fcc079019a1fe27fcc381070e3fe2804c0f3021d3afe079812f29fd2b9e014802d0a0922c631687630ee120c62ba8889116101ae2b59512802f5c8c00b806b0f96369a23dc0af08f5093e09a83f5106101ae8cb9723002e319475f8bf71b4601ac6d3824f20122dec0df8f1f048a1a741688ae315ce051c0a9815106b621cc429965b04d236440eb875929f24e540115009a7d61ae4b19940101560dec1268d911a060a3c34b90090d8a5232127c561055a0ad41278b7a9d7f5c8c00b8da300d63db46d3406b80d60064b9680172e4632f49f58bf7295215946b294b91b22543475f54c5835615ac91c4ebfa32e5c8c00b8c65197a2fdc1688b7b048a58b40a384130d361dfc0df81ab0ad616e4af892390d8a126c46b8ebf11e552e680490a70d821b146ce95f307be340aa54c565232e5c8c00b8c6505a21a6c5718ae70f020ab415a8b7b0d7654341bd824d05120a346c881d7012a0ec42fc88ef11ee23e443c9157114a21a448c93c505f235941c094c520120d54681866b2e65501642487e0a72b0b94b3b537b892e11029abc25904aa008a97cc49b2bf903b6216923680d75c8c076806aa5c34b842fc50a78ea61a6cb70910ea02f14149e2898f8212) (ReplayFast.packedGroup 6 0x26a45eb910d27820f7c1678bab2bca0d74b7749a986fe48444ab895511be44fc3fa890317aa58cc57d458d8ace0dfc4e889d52aba557c4d789ab028e26a42c68bd7287e44349e0864b2b420b941739005027e5b0405281949353051caae955f066627444d789ab135226b41bf87610e920b3c1a98331278208c48bc8bd7200a04fc90886c7032e255ca0b837b11be0e241c58afb0ee60abc069970293ab0cac19782cf042a16345eb49d186fe1d843bd833905a212d427c890990e224224bac4b50e56249c37c890992ae531a2c6d21112a6255225ac66f28250c9e0b0809f0d721e049c98c491afa2a8c54f8d4917be1b4c271833905a212d4484955f2aba2a244e8832706621cf439f82e505ce144c8f7856b0b2a1a4c674824108320d6c2c68540864f0b44271877f153e2a8c3a48327041e25d425d8153274a4fa4b2388d50ad65bbc67449d1a7262f7c19c82d1096a2424544955d2abe159c271877f153e2a8c35c87810e92051c1a8897506621ccc39e873f05ca0b9c3d485130a2a47bc1bd85950d262d8c674825908325b040118d772cd217843b186c91ade1a8c443497585a2138c3bf8a9f0e920c9c8bc84bb027e4e940d588d50ad616548b08ce89213159c54f8aa30d721e043a4832b065e1ccc39e82e505ce08543d491ef1aee0dec349876312a6096449980230ee259a49f644b5a7262f7c2b382d10672138c3bf8749096a557caae897506624f044848d77028e4e94438930092eb159c5ef8a9f15461ae43c087330e7a0b9417387a923de0dec3498b6304b2597c01196691add2426168877f153e2a8c118821522f240146bb813f032e4e941bd88712c962d8a25ac2d10efe425c197837b042a2d8c6bb964b274a21c20e4c6290fea4c7c48941619eda027e8cb939302c212d404f81c9188e0dfc6c141c982c212d49c9809f0e9224241bf8c3113a227546b89365170e138c2b584230186510c0b3894b12920f7c3c588e103923102484c1610d3212d49c9809f25761d246248aa3153e35245ef944109c60b444a493a5097635dcaf782e505ce47bcb60815304b20294abc409fa7261f443a48fa31d4a3a2c40b91c5013e351c6238bdd1b060b443b095092d36255204fc7490d32289c34c93930fa210dc3a48c491a922f7c19c82d1218a438c8b493350322052c04f8f16896b4f4c16d816127261d2425a83310656080419996a109764f0462044bb86fe338a25ac2db02c21d24514890902c24e4c3e887490b2a108c16d86df246e4aa4754833106563a9ca2884b5097608c4199834700e645a44ba490985b605849c9874912122a6cbad894b1292250c3c588e1223654245508a9d1a92138c0e48ce3a78235da484d39305b605843a4890914530cc419593c104020cccb508d74944f1d84361933c92131d2434c8a2908a31b0caf14161a7261d2422881611afa350c6bd8bd90ec20ce49ac93450f1e15ac671894b12921e2c46f87710ee6189428d93b30a2e144ca3683cb0e7e1b1cb59861a82c311449c98a271212058490f4a299a924b74674416180861e1c35786d327ba095c107816102ca48ea484ca29081a1a44211939326ca242451387d125761d247bb837f1b0635246748bdf09c60b443c7894d129223649d28539238e35dc2b58147287e192410a94690356243c1974f77886e3e8c8628e8b06fa205c055825f0586471478b907f019e0282514d76514513a2e0918121024a049c7bb80ef023928a69c99365144e1abc3e887490da628a42b595e5152e0ce45448e891d16426ca28837c94531b4c51482c3120209343869469015e5d8424b837f1a9233a46bb86c9240d28a6514837f1b0635245b18ce9253e465497955e5978e2f7c2b98baa94535d84862824d06f91146514845127a6310a91ec6d3247911469c98a2908a2108c9e99365986231246b893578ae6304a95cd0d3219213f47ba4451a726289c51487d105b60cc419592a904120d1c8c38d710ad64ae42285187a6ca461a6b8cc31188e4ebc6244a9ba562360a228c6d30d5e1c1c386962b058e0a4c22895e494534e4c3a48a291afa350c6bd876106fe1e3c9a2894319c6446c908922b1ae128a6bba935692132a8c54d8a6f121228a2bbad393144e10a416d83312552083c8f792cd02325dce0a88106aee31b4cb2b5357a726289c3e8874926ad5dbe2018530aedb1cc428c576b8a26145c27783e0aed340348599767870e424295cc4c9099e14c495c8072a6af1abc16d92bb0da65d54198832b25524f04107935706fe360c6bb8d4916c64bcc353824512864f84674976589725d8e2ca9236a7c3178420c8f02a6af5d847538ea9218a096418692ce944f1abc01a802f2e9e289a54bc5130a2e1cdc39d84f109de01149ab4a27953e2a5c5368a2712131d849a244518d5e4f8438391711212144423287370e761142bb0cea71d521a4abafc7d70f795d762c887c2aeb31ae4bac575b8e921e3abacc56706e61e9ababc5890f754b7696e929ea447165c9115267a3de499abaac37522fd5d4e2c8963582ae58d29abd3570d255c1e35784b92e0d5d4620b9648ae9f12e42118464a2ff0b0cb9842dd8972108c9a841ed86ea0b74128917f120a07b4b1f574d88020f229ecc0f102524f62ba5c333224d2d9e5b3862916dd5d268688a8921315d1e78481f6ae8b03c49ec54e58942))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c0848506951b02f45458a290fa22f7c276858b0672144c544909a951702f416d84ed14df162c19591a32ac6144a536c0bd218a28143e84a29817a28162c8951294074bdc3da495386da48d205ed197017921fe4a692de89771b3443f43a78f4a494c3d4434f828e5b9a05ec09f069e1d8405e8c3118020e9c25d850f0ad615cc6098671a2b2030c0b781ae874f0e9c04f80bd18020d3c3d58953161e19c43ad8759170e30fcb2c833907621f54514498fa3aa4a0c2ef86a12e424b524a9c3a7017a0d3c3b086710eb61d645c38c3f0e57521c3128629287e3102338c3a7013e02f46008c31069e1d843d5872b0faa310c3d286c30ce11cae05e834f074e027c6008c310ec21ab43d484bb0ce3143c2b585731826030c8ac8171035d143e8f6923889771b1c3658c412456304a1d3c0bd1862027c600834f0f561d246238d7126ca1a942b591a7128648bcb73814722b102f61a787610e920dfc4e884bb0a1e02f41d38bc709c6104c4ba82cf0ce20dec57d4671848a1aa4a0a86c727822f5a1d3c0bd06f212ea05ec34f0976143c4e8837f0e920e9c05e91650ce21e8c3ad8afb17aa221c126948117b119c635686bb16ba2d641d0d50910da18f205ec34f0f561f541d384bb13a21cac57d80bd0d8e2f5caff9658817b1d241a78761097602f4271837f12ea0b3c4e883a715f6143c209809f237e255449b8671282a1a845ea875907411cae04f87ab0faa0b6c05e850f06fe1d844a986c727821cac5ad4953a37e25548fa89d72dce48e40a3856b0e56456459843a7869e0dfc862834f0976143c05e841306fe1aa412294150d961b1c3a4876109c625d416b97050292052c1d3487f8c8a58c430043a78f561f5404f83a7042a50fcaff8701294a21fc49ec3b1217121fe66f82a181860a821d3ca8b151a33840618f39016e201c44287dd07220e9c85c95b3078242ec1f183d2817b27441bf8bc70eb602f48b287a31a7e1ab435d8d4310fe2d3205ec9d1178e1d6c3d587d50d5a29bc28787810e920b6cb9b80bd169a5c5c69f88878d420ec435687810da60b0c9ce824d081a50f414681d7012a52b49cb40bd8f561f543698a6d06fe3a3444386c70d9635046688215287e4434380864b22e202f4150488786fe1aa412289d1178e0b6c5368a6f282a1034349825904aa4b3a287c9d1013e2e641bc809f13a22e643ad837f0a1e45943d18c970d5a1aec64d8b2110ff0ad4a3d450f813e143c644472b85b61d6c1d0450f813e27445cc82db0eb61eac3ea86ad0f020dfc3b084e3140a280c3698e8d0a1e46fc4aa833123ea24dc3a0820f13ae051c9668c6d04b2021c957450f8d8e1b2c64c8c6d042a50fc0618701054112ee1a7837f0f56027c2b487d121c50d3e04f84bb0f024e4c6508d4918920d3c1bc8bdf05a20dec5b18245261a58b43958d6f028e1d6435993230312179c6508b630d52352443f95ef2b665a440d582e50a1d21fe271877d08261d242f08763274a221c46a86c9247233a42b59692869f027c650834f22ca35bc1d8887f0f461d6c5ef8339145121fe8b28d6f0d5a35f431990dd294a43221a7cd49013e0d3c5ef833910fe1cac5b187d50d5a027c650878105861b4c9ce824d287a0a340eb817b030e52fc42f922f298921fe650950b213235bcaae83b10792431a395c2d106721f5435684e30efa027c6508749261a35bc3ac95ff1aee17843b189530e5624cc43487712d8e52fa1a7c7d50d5a352404f87810eb60b6c1a78b63074310fc356878105861b4c9ce824d27420a8cb0d80c3086a0e843a0434fae6e0bb43ea8e8b29920d14753809f194224cc8fa92390ad65b9c0a38a9f153a2a8443f834f12a635dcaf7943f22e206f40d5487f926647d4b738147127a1f9c45e86a909c61d241c4838b05660abc0d9887f2e06263a753c09f048a1d2465086a905b61df436993c11aee1d8c3fa87710ee635bc312851b273e1804ad9935329961004674914d27c22132745c3332991338e46c92389453426c864955d079112ee04f87490ad24afc9c98ca11a9231243e88d8309c61e3c4a4894310c648bcb7392390ad612ec5ef833905a242cc17d955d151252c451444bb8e921e3c4a482db21c60d3c9d284ba95471b3cb934a9b9f0628a688284fd21e1274e2ad89d293af15cc94f49d58ab61ea2336c92723ea19b24bac77b12e9274e2139112935b1a748de49ab91be5a024d4c15f27b9163636186992679027e6c2809e864f0dec8bf41618f0a1b4c8bb409f82c2496c04f4161813e4e4c3a483270dc21f542c689a902c22e1c35c856726461e9c61f837b2e762c3a4d4d3930dc21f541bf89d11eda1ae42b393230f4e2f541bd947b056a2bea2c6d393064e1b843ea809f0d721d240b08bdf0ace4c8c3d38d6f06f65cec5b1435d859e0d52193c161013e1d24193876106ba30c44eb8c4313a6138c369858d188226a4aaf955d151226b44d549afa3d645824d6c77b059e1cfc9d2851312ae15ac92f49ab8d8e0cc41008231041e45e4802813f1356054c96693e90a2a15ac1e5925f23ca186a4d5c5670d721e040ca81a7014a0a74966810724cd26a636387610ef60cac19782cf0e7e08049d2959b12ae0f2c8e8925e8b1b1ae43c085e9221a4f0417282e72d8247bc8c2435d93a22f641bf89d1178e275419984e30ec2027c9c987490b1a) (ReplayFast.packedGroup 6 0x49160ab81a88aff15fc92252418d364902bc6c1472e495e2e2ac9148a6674ccc3c75789a7261f52bc3c6ad0f965e162b287a6ac8f15ac6958a5b14ae030c1ef93b30c46123424a840904660844261842f00e614bcb2357839a1a15bc68c5781a9065bd2bbfd27d234d5df6161961687870e641e1577b85861c2aa8cc6b10da65462247c6d1091d5de625086eaaeef129c34d86eaaeeb1b0c37351778f0a17a436c9176aecb128465b532b89324caaa6cc70b08c21894a6c5761a6961692b37c9332cde24c2b44c1470331110e3739689088557ce35295f2aeb71a1423457578eb61e92467c59529b9210646788408a6f1c9429b877f048a1a744795721a9022ef2883c747220d5c5e46f8908ae0b15c491454ef8f0253bab81c4c10b06175ab6bc6af0996102c20196d729d926be9738573135d5bd63a386a10bed5bbe2be85d0a74f1aec9d356e18dbe5b82151c24d0da60b0c151537587962442089d37502255b8e2b79280a8630714a1881eaadc3030c15256cf82a2008ab63c6ad0f96228ab52c4a728dd5a6e28f809ea26b15c489a567987be1462b36c57109421692b35c6cb17614b9e36585730f71153e2a6854f0e624b9a13dc67d0d0a1c22138c27104f61a4a30fc0fd2d890f5e32486cd07ae187ab2bc5632c6f132c2eb538d8afa4e32b18c153017e06b2af8c76f0dce146cb7055ef814a10a4233559b8d6a47bcacd8022abcb18b4488559b877a1182abcc7e30f1d325e64b9756aac71aac754c75d1d514e5e46f87490bbe4e5aa79d411267953be36f939ca72f4e5c49354c58bd2589a99ad19f06a945a636691688cbf4cd432f8665267952c643182f8a6b71ae49ad54ad87b20e8aa4ec035005e11a29ebd3d712912756213855b13aa1cc42a554518d5a1d6425d51698d5645a2a1cc40909ad504e0a39366a7f3055c8a353ed849a523a9cbc7490c6657c29b2c245279a49bc1aa533f8efe091420796f4a5ff1d2497f53358ef22494493895512924fe2986c62d0c2d4afe3988733257d4bde3b092489f6f1d643048fb72d2119b63be87b112ae19b44aa52dd8bd2194477152d5a52a4af24eac6b913a94b3e168824503ca0d6c73c82fca57f1cac19552558c661a5c3b0874912b2255c92a928311be0bbe2fb82ef0ee14abe1bc9438a4cf249c46a8538a297140c8a58538a4ab18cc2ef87610ef61d244ac89572506237caf88926a4a748dc34882a6a43f455c47752078eb60de43d151e584b20aaa8b4c6450e11453e3128618a263163cb494fdf8aba53ca781c49708f9339e358828a987f083c1944bd98e7e2f54218855297af252445f850289e713ccb36854a970f446c8ab94c695170804536415d82ba10cc2a94a6d8c52244a514d3b3267e53724a8c5e11e05186e363861a8e57144cab18518873f1574b3543638d2e23ca05ecc9f19ce126c6bd409f8e56027c12880bd02be0dbc1b141ef89da162c289409f95160e7c5c38339013e300405e84ed0e561e143a4824d140a254496f8c470d7610fca618c13145207bc3ea8c4322ca5c4c61f4a29873e02f43958749013e300450284ed15162e1c19c895125be0dec623495198921d844a4894311be446c3b887730c4a146ca1f8c4124be15ac289439f945202f42768a8b0e561e143a4895106fe468c2c58bdf0a260ff419c8fdf151214c439e832f0282080410a81af1aee030c14f96a1073e595c6be4951945202f427689510e560dec5364bd585ca44c2536c0bd0e561aec5458a2783de1f542af87a683df1aec3c2824d0da60b0c9ce92550512596421f86bb0f0a1d640f7874105ce45a24a8ca2914da2f548a78a8b0e5602f43a48a2713a2360c2c58950944f2f745ef8bd90d4a289a5eac7d1229e02f42768a8b0e561e143a486b10da60b0c3868709092e18945ea833913a20b446c192df0d4a25444a589490b0e475443188df2d4a33a25eacbdd17be4b7c352894b17ae4a0c8878bd4a29f2a2c04f8ca113a22e624a8c2d1067213b466f86910cfa4b7c3528949129e4cd443187e7028e52fc1c4914f03ae0ab44a851d182ae3ce28ded6d52b1e154a8c2c0c9037144f61bf913ca2e30934b3c4b5d887e2d7254ec6a1153945a63488431086655d40114c978d0a325a8acd5911099444e21691128e5702f40ab872aa29b075c17c472b8e5602f42af8f38a227163c2a74f398b16453a395c72b017a3ce44d4837c9e731cac05e878505b613b479c8cdf0d121d047bbc30d06553ce62c580bc9ae31aa46b84ea9ae365b3a183c3070e813a9e89f96e32249337e2a5817d0aa52a7e3df8a9f0f85334628c83fd073d325e27685890aa52a360af855f06ca1a442a8472ba46a325c5878cd1151a02f42af87610f56542c1d38c3f0eb61cac5c34c97951a274466887ab017a325c66f8afa9a8700cc0188322992f33443a4809f017a1e14546837f13a213b464b82450d5235c43d58cdf1a8645245d54d718d96103ca0a4d4399a2157c05e4d418eb6526a64bc76117321d6c16d939f0e82325c2f486a3193253bc9084cd1951a1eac3e890d9017a13b40ab91a30b16144c0d583fd2b812f5e9cf95ff17ba484c5eb4a8d951a02f45148c4916c633445ef8cdf8eb6157c1d34cd1813e328405e930d2c6e35ba5aec75b29392d6e8ab964a953f1b3c3eb4a9d86660ec43a48879117e4e5c88781d70eda)) (q (ReplayFast.packedGroup 6 0x2ec4f18d4b0a3e1d0c3988ca92696169424b80ed02ae33ac9b39135194532a65528aa70ae231460478cea955f02ec3a1878e81771d743ad8aaf1b261ef43ae875b155e364c05d87d70d9e1d743ad8aaf2e4e364a557c75d0eb6363c3b08d2701762abc55687330e62461c047832b0e563144677858b06fe354427189ae98b71b2c2b987b081771d743ad8d270176364c62bc0172cf902ee3ae875b01764f4c62840bb8f56316c3ad87cf0eba363c3b08d270e661cc41bf8ca918ae2abc55684e3135e33bc0df85830982174c195852f0a5a0d1405d81ae995316fc95a4c5b8eba1d6c6c78761155e2ab469387330e624f4c628837f21c6158c2ac8ca91aa2138c50189af0ad633bc0df832b0a324ad41a38345035e0ff405dc0bb00e53166398883498af20d46a84c558ec2522c97b4c4b9a4634cc3148d2a98833b0caab4c358f56005a613cc3b185a314498b8c0a9137099422346419136190260bd25525ed3016848916d20912a5e97b84a722a9278691c94af279527763a7851f0ec24d524eac55d2291039e07382cc93a71024ad446fd86721d2c3b845cf856a49022abc41d083e5f4a24fc157227511fe0ab940c87ab127c620939318b6315c3b083d50aae30d42b9847f1896309c9d78c590aca4c8c2e787cb18a918fe3b087b08aaf127cb968c4088ff11fc24f8c4118b21a7c9c98c5b07aa47e4b67447f984e11fc2ab849f18820f54974932d180a1ab462a971318ad155e24f8c412726316c1ea87cb18aa315cb898761180a173c4e98c3488ff309c24f8c412726316c2c083d518ae1d8423f87cb0f2e3154b8985cf180a275461a447f88fe0f5424f8c412726316c6138c570ec2155c2c0915b186a15cc88445578ac2155c60297e91869127e9c98c5b18ae0f5423f85710ec21ec44aa91f5093e1bf461a449f893e456c62c449f98ae4e4c62d83d50ae211fc4f089dd0ec21d143d8895712aa256c46f87e30fca309c28f947722561dcc2d2966d254e03541158135093e18fa4f1c56f26b1277e2b7850e87ab0f5460b463da45a22bc4aa43d593c6277c047c5950dbe030c0d881af0c7a2a5c107820924a64fa4a658513011e0f5439f82a7121e0caa929c14100e60ff4203848c952f16548d783312c860f6412c8bd48c7b030c36f80e901ce494a2e7c6e10c7a4bdc2b5856f0ae6310460b8a97180a030c0d881af028e17342e796d3256a532c91b8c4b0e6219f4a7d463d8dc2138c4ac895712aa4a0cbc991f50a36147c4eb8c41182e15f4a428c050c7a312c359875929f6145aa42c5610d725244b8496fd074a521462581852a152a5e97b8573152d5e4e3a488bf11be13fc883876f074a5e4c62557e98ae6143ab67d72d18692a5eb3b8c168dfb5a3c61344918e2e469a23fc47f18aa1b0c9c98c5a88ff11fc107847f04aa4e4c62d86cb182e030c35f82aa88ff5fbc9c98c5b0d96305c06185950d7e277c4f181af2fd20f5423f84910d2210bc153919127d111fe9c98c5b0d96305c4f189df01865fbc2ca81af2fd20f54bf686bf098a11fc03996cf02820a9c37e8a96afdf5fb49c98c5b0d96305c06186bf058a0a9cb67d39318b61b2c60b80c30b2a277c4f1825904aa584c1ec96ceafdb4e4c62d86cb182e5fae061859503615fa62ca94cb091a101c0a084c500e55f9e0dc91cfa39e0482102c1c504095f968468f6909fa420a801d003201613f47a957e3870a427a089c13301e6044a071c0e305995f86357870b0e12132c3e857dfa21e0ec44e357dd89c613fabedc01725d15f663128604af23146c27e9790afaf005c3e857d5884612e423057d3801a209c0a65309a61215023ccc6af278e1cf43cc923ca96345140f294b112914c260a39308a49712e4368924aa6d7095c9b5487f91b221fabe8d67324fa4a9abe7c6a3084612e4b8386d129b2025488a48e991d21692be6c1d70c4a46ea301c6ab22d2191430157b58d5e5ed2be5c8351acd5f260788488a91f09341618375291d5f1e20988f2af8b46ec3f88620af4315943ea5431843250c296ec5e725b92a361b98a8ca7c31df49f0523d8f0e48f26a0c7811a815b0e1f896c2acd31ad4b3454c38f0a530a8bac78522e920d62ac8834a98b1e14a6253cb8ea64f2a30dc7650c355d3e357974ea73b1e049ce41658d160592887c753221d03b62c780eca7631a8c9d840db8082036a48ec55f06e6057c1b287332f42247298cc74726310bc63a582f0af0318a4bc087f4a5331a8c9d881e525315f0e35786d301560b0c126828b08be56ecb0b57c18d4618a49d89483a9061fd2bdfc12f09115ef635097a487371b4c161839a8a9f15940ab857b0a9d5eee20384d6ac831aecb2057b98996119c22f9453084a56dca7657b78da653b2bdac4cb0e195ece25c848aaf63125c23357af8eb64ba2254c0d309515eb6316862917c55ea61bc97a8af57159499157a98aca5d5abc7c51f0e922494bc75799af324a9abd3c6b32e355e961d895fc8fd31fa41aa57a38c524bfca41912aaf3318a4bcc41678186059a8aec40f22b957f624c95fcaf4319f43d454e18d8218b4a70579f91ca1692bcec6c509421b9abcdc6c10dcd5e6698a912aaf2f1acc3ac851f0e9222fc46f91e2af2b0e94bc9c62525d515fe3e4857ea9c3538489557918882125c2ec56fd8afa5bf2bc7c84b126622ec8f1d1e32255) (q (ReplayFast.packedGroup 6 0x1ccc90d454b8416152c05d8d5d01da1eac3ae875b10de4b6c3288d570f9e189c873486f94f629f41bf91871871152e437856b0e623f7c2a589e327f233ea4f1c0bb250a03b43d5875b0b361f34437854b0ad61d744f18c7309aa0ec425390e902ae46f24f1c73113c54a162a5886f0ad61cc462c8ce513c710b4b28454b81da21bc2b892850ad61cc4984854b13c615646bc49e38e6202ec4f18fdf0e6251da984c0ed10de15c43988427261251de41a8c9ca61321bc076857101764a1439889e3106a35e2942c86f04161d6c3988d63250a20d46bf52858ad6479e2cd92bea0b71cc451ac58b1fbd21be437905b108121be43780bb0d2e082c3ad8d630f2a250c88d8a34a0b71d6c1058c591ac602eca188a3494df1f8c9534a35841603b492f92db1aad278e34b83b120b64822437c86f041631646ae486f84163574420c7330e6229ba105c0ed0f5602ec4208a350d3e082c6998d7913c647e43b28cfb245621ba105c0ed108228d405d87330e62082c2b5856f0ae63394b3c92a71ae6252c3b2878b2d66479a105c20b01da28d405d869f254e47e44a18ccb2236497ca3b420b81da210451a80bb0d3e1d0c9aa93590eca082c929cce521eb48ac6b9420b946a03b436188af12aa4d643b2820b0e664aa496d8abd230e0f5251ac84101da02ec3ad8d391b4235fc34b86c30ade2abc65d8a351a021064250968f11ae236445688e112b611e4bce925f0796189499d8d9a955f1a5c1d884132472129c9424a3581da21043ad8d7f0ade368436180bb1a721ccc397872d28d62de455791e9122e24548fa95912732494c631484181761d6c4208da101da34e43d587cf146a15f455790f52cee32ea87ac4e301761d743a1873107624b9428d94dd0a221944a8090f4955f189431393b31b35210607687ab0eb61f3c51a859b01760bb43a1869f26124a9c2be9485155e21045098a17011d2abe4a488bf129647542718cb50762104c2828aaf09fd5216b3b8a34a61303b4a42837f261152163a180ed146a02ec34f921328ef48ac6964a358eb602ec0768a3528ee0dfca428d010ae648a44aa91f513ad521605d80ed06fe1d0c34f91f924264b6c67a547786fe34e46658573245250c68d992a6946b28d4984d3d3185528d6076877b0176177c3ad84e3146a36846808c630d2e1b142b98419286225644aa88f323ea0904984543181da1d6c92f92db1b3528d634f91f9146a28cc8c38c1aa75f1b0c916535589c653a22a6c5590a99475e07584d8a0b7475c97c4841929222fc4a591d52506138c34f877907620aa49e5910f278a141427f81c70c6e18d4132813303ce21042954a2daefe443a076c0bb0eb628b46d187cf1b4e1a5c953894b11c2416c5bd80ed25b636749a5c6272f354b6e3ae9016a0b71d6c5168da70176368c953894b11c21d74a678d9d202f420467540ed8eb6369c05d92a7128648bc4a488bf129647540768d030936128465e8d811b0f0dd42b190d881db125c05d86971a761d0c397872d01da3594271946b197a0ec425392390826141427f8d810ad62abe0df9790945b5c8c516486b90d61b9a516c75b2ebd26ae271856d29d11f0e271901682cf26ac3e140bb82ce1d7405d8d911a4a2abc4a1922f2a2615ac2cc859119da4a7c6a740bb8eba059c05d93d3189d02ee1bf80bb0e8628b40b3875d05da1cc4397872d1b0e33ac10a830d0622416ca189022a4a7051c9e3523d802e1f5a7bbd75d0b225afa4d5c1572d7d059e0b3875d247a02ec0b3875d24a62d044d586990d4a348cbaa8c7c935702ec0b3875d1eee30941bf87610e861ccc4d59592a4a702ec0b3875d1eee30941bf87610e861ccc35392f31357484c4a489ab1a413dde3998f77246948f69c98d28a3575b6c8954a298e861cc451441ed8d7a07b289dd235061a33aa74bc9ab129135ae34c879499df5b9c8ca920899d71ccc9da416782ce32a639993c083db5c540f64c578ad6057a30dc03f007a186a628c029005a141a516ccef2421057e399873106d6057c1b286910aa5282e0db810f1016204441092510006053a1a7c56301561af4bdc416782ce32a404f8c57069e1b4c505434f82ce32a404f80170eba36246c686510c5a0d3c5b6837521b9282e0b38ca9013e1d7400b8d8914162db41a7c0bb0e864bcc4a1922f0d4e1d7439893d318a6091441a81bf1aa64f8467896772d2a0d3c6554a0b85461ac416182090e121c34204865693b71abc91e41679952027c0b389db01761d743988a0b12aa1f8c90493cd106a06fc6458b4f049a0dd448283192de1282e3b08731242246fc3da8d4b0d9615ac96d8cea93b71d8405d87ab0eba1d0c9ac85732af225549088d6b154a31420b3c761017632a404f875d02ce2a9c5528c591a964d642b98c5082cf32a404f816727a602ec3ae8761268a1cc41bf88351865059e3ae816713b60dfc60a49db8eba28ac51691868af315e496d41679952027c2c196770eba02ec654809f13b64f4c50587312356322c904923702ce252c26083cb0f1657946a64a0b885a0dfc61949db81761d743a1873313b6095c91081470f1e250c91796e72cee282c503808e93b71d741bf89d913b6023a654d39319521d8c28f80bb0e861ccc9d4894911be3a5c3b94ec386fe46fc8d993a892271d8c99089129b1f1ec4677d57912a932a63ae8d890ec2) (ReplayFast.packedGroup 6 0x1cc49328835036d21069b896811a5d06de00c876106fe1ed44ab88df12b21e2c74b80bb0bbe1d6c398847f036e321468e8ccd2d4a1b2c99f8d3515162d220dbc73108fe006404f969b00321d0c3b0837f0f6a255c46f8773068202ec895863b0c5218e4312886f12b61f9474b875b05da16942d381b7108250fc658484192ae22fc4ac91d525061a84bd2884119ed499600c8e9701761d6c3988c0b185a1a8441a8c472d3611fc60e92652f493a5e05d8e97254d504e00c87610e861ccc9b8968107a93a5e74b89e30176006407689491286237c88d925f07aa1d849c7c7430e665a0274bd3d301760064076869f0ec21d0c399938f275a4d641ea8bff1d2e48229c7cc21271e2ff2076c76101d94e3e3b091fb271e27361bf89cb139a023c60753f3906a027a932d26522694eb6a18925ea6e3497c9b3c95714db237c47f801901761ccc53697190fe928a62be8a2881db4a9c4a1911b01d94d06100821514da34ba545c0190ec202ec3ad87430e665a041518a8b1a5d21be3b092f727ca441a420cc5110821fac825880d076252dc28384e7021d21069d98a3884171f4492540ed86fe1ed200cc20b0176006407692a71286455c88d93d3108221bc2b791bc90df082c05d92a712864f4c420911b0e6221bc23f80ed0e621654b3c837f2422355a437c20b0176006407692a71286446c9a08cd90ae221bc91453418b16479c00c48418e6202ec105801901da4a9c4a1911b0d3e21048fc856f1836497c8aed22b07a92106615894b23aa457461c8c1b02ae4d9c420529b8b2a59e28dec37f2611457623f91bc90835e9460440ed8032166c9c980bb04161a7c3ad8d3b10822dec9a0894b1286475491780ed1a065e94b478cbd1aca1f441ba855d21b103b69a0894b250603b49c9884116f60064105859b01761a7c3ad87430e5e1cb48ae96090fa212e436886b10e0e4a6c312827516f217d28aed3930032082c69d80bb0e861cc465e915d08fe35929a0d393041634ec05d889b8d3e1e52420c20b272634ec05d869f0f2a03b49c9889b197a34ec00c859b0176082c34f875b0e5e1cb44a5894310a648bc42083a526823594b478d032c125d3c1209365812a09b415687d125354d069a08841074a250c91780ed2726226c65e801926ca055c6b25365828e1abc69d968f2d56340c20684b92e9e05ec2305341a726226c65e873126cd21069c987431a760064105894b250602ec34f85f50c4a250c917889b197a166c076875b0fa2492c681968f1082359244dc01904164e4c69d80bb0d3e1d0c398890b22ba252c6b291d52f4a11fc681429388261b2c4eb898f11ad0586339889a80330064105829302c202ec34f93d323f2279e60d89e713ca023a00cc01902c246f69e98c388033058400c8c5918890a4e9c9816127a631920b0d3930176082c34f80ed0e86058414991bd1a76005c6b284e3234e252c4a4894323aa22fc91793410ad6160c8b08d02a683138c0df9657197a104c1d88adf2f2213fa8dec20b01760dfc95389432236455c984856b23794c2691687b50cd64fca978c1bf2d2946f610580bb254e250c88d922f0d3e0dfc3a19213237a32a46ab891b19e946f607686d3041602ec953894f0fce0dfcb3a81470aab1304b4a80c3246e06cc348838d0a9b0ab4153429382c2082c9c980bb0d3e36046a291f919ca165495f416184164e4c05d869f01da1d0c398872f0526360468d837f242659d46b98147287e18945168c9d084e05842a98b5f0ad64d94390938e8527082c05d873105260dfcb3a81470aee1532149c0ed0da64e4c3ae872f1a76005c8de8cbd0d5e132c213855529da5ed48ba8461047a0a4ca809285880a188c32b51bda72634ec07686d3041602ec34f8743076228b48d38625129647548de8673048a11045bd84972ef946f63a180bb272634ec105869f145a469c4a586250ef2177c398943f1b3a15e468186c92be545769538949117e252c8ea84e307624dc4b03859d09fd271e1d886a1138d43a626592f084171d6c10593931b4d2de61d2974e95bf138c1d885048c831cc42c085188a97160c246420b84161d6c07680bb0e624f4c631854b15be34048748d63299a35fc2b88b790c8248a25bcc0ed0a961cbc3ad80bb04164f4c6318adf21d2358c0b0873112aa44fc5bc8c6306fe504c48150e99a021b2c3bd85df08320dfc570895911e61a8cbaa8b7895c315cc9144adf81da152c56dc4b914fb108cbb1454b8eb6152c53e8d010ae615c46b1972d1afd29f63ad8add15c2023a2a5c75b197602ec3508d390762082c56f8adb01da1b842ef87430e62152c6b1883514f9439e3bd86cb081e23cc4398959275a0d5253eccbb0ef635fc23f8d010d96271e24c915c8c831d6c9e9837f18c5152e20984e30d420ec43bd85df13c248e498b88d711aa4a0c8ea88f3117e443c22384410d8e141411283f501a204cc320420b8eb6082c5bc824527a6318a105c37501da1d6c16186b11a72082c6b18663048202ec144828d03ae025418c923119750c661d889c72795082e3ad820b18c60dac3ad820b18c61ccc120934084171d6c1228b7906ea1d6c076824516f21cbc56e8ae10e5a5dc421884332d06008c1618733287a0c640b190de81db082c076854b01761d6c69c869f0e86484c96d8d2c841703b42a5820b1a1e278c1bf8c2a93c7)))) (q (q (ReplayFast.packedGroup 6 0x139e0af875b0e6215e4be5875b02be15e407d801901761d0c39884e309ce32fc54592e489cf057c0db801709cd15e60af875b2fae06dc10584e78b0206fcb2b43c99222443a105c0bb0d3e03ec0af80190e861cc45168ca91966564c3b1913b129106de399875b0f9e03ec3ae92db0656194418690dc81f702ec1e481b704161d0c00c815f195218ec314863905da32cc5648ac51a620ec4271869f241233bc4a589492506475445f89f12c0e4f1456f84ff01f6034409992d2836f082c05d83c90d3e0064314815f0e861cc46548cb31ab634c41d881b71aee1e544a5894923aa22fc46f97a52bf633e454e842d0b0e337a0dbc0bb003218a40af8ca91ab61cc40db857919f106de1e480bb003218a40af820b195232cc0db8d308417416c05d83c9003218a4319862502be139c105946d1a6e35846be889b128648bcb4793b319fd082e273905b01760f2434f80190c5218940af875b2db6356c6988d770f2a250c917968f041633e2273d6db09cd21062c087310a5e144a273d05b079202ec00c862902be356c69884e32e02139c67c91610ad61142273c0bb003218a40af8d310c66366431280172495118e2ac9118879302ec0af875b08c600620dbc0bb076210dc34f815f00321d743ad87312fae4a9c4a591d52d6a5e9404f81b7092e15641e441b7803202ec34f92a712964754b5a840f0762111c0689283279600ac887863b0c72252446f88bf02be0bb43a188410a3613fc283871f09c6139c0db8a8725a5210605d869f00324a9c4a591d52d6a125cbd2809f02be1d6cbeb85810bb2006424c81bf013d0f2687896d5078e0f2495681bf0bb5114600c80bb02be1d6cbeb82ed0e86138c9538949117e479c04f8563037e1754806851b0a0604bcba28fac836f14943b981310a0d057e00c887d08a206dc3988cc702bd15560f791a307fa248a0afc87d036e15ac3ad87311082057c512816914b631d4605967906fe15546584a5b836e15ac43e8731248e4afa512d40d0aa6109c63a415f90fa06dc2b5815f08a202ec44d894911be02ec00c845110fa1d8452d8c59013e5e645124a5b81761a7c00c887d036e15ac3b087430e620dfc9099675028e50342a984271a5d210600c84510ec202ec17687430d420ec44209209129625244a1894f2506475445f88df2236455c3f392ff14b646fc33586690882111c0688a6d144a0d6499a872909fe52dc282851f1d7e0e2a536c87d18ae06da52dc45101760064420920912964a0c3b092ff1292237c43e873306fe486c5124841908221f43ad873314b6486c60e484190fa1cc423f80bb003211441bf88410eb61ccc53648b78ec222da697d38f18dd21064209210998f15c49f94c27a34248da52dc73108fe21f643e8a5b017529be3658a2986fe4cf245bd64f220d21f600c8451036e22dc2b7809f0ae602ec3ad87430e661cc45458641079628a443e8a6da78233da43ec76110f928a600c8451036e22dc2b7809f0ad6030c0df81ae916f1d6c45b873306fe15549e08d58916f1d6c51488b727a630ea45bca2927a6006422881b70ade027c2b984e30ad602ec3ad87430e623074b3b8c0b14da0f5431492ff25ca23bc28d88b726ea1442536c7430e624ecca6e86250a364b92532c5711821296e953894911be11449328018945302ec9e992a7129200643b088df14da28969c783d493c71b0c3b0894b1292250c47088df22361ba43b883812a11244693e920890fb18a499089108f5f24e4af84555a6ce48422a5c6332e65114622881b70ad64afa228ca25003206dc05d874308a215543d7869f0a96125c260887d0c661b9c537891690fb295c52d808e8a97030c34f854b079601141ef887d0c524d74488487d94a2023a2aac4510dbe02ec512869f003206dc2b587610e86278cb3a887d24264cf40a386c30aaa591a4f1c4510176289434f80190ec21d0c9e9966f242628a41ea4451944a31644f1837f08a1278e05d869f00321d843a192a724264cf44a486cb11be278a512c019036e1d843ad8733144a333436585731a22486c616837f237e4f044ab8a6d1a5d28963ad8a6514c2023a228c1b70e664aa42288573148a461c6104451981e28948c341b780321d8405d8743036e309c34f8e9708a24a9c9a789490d8e1b2c46f967713c74e3c66344518032309c05d84510d961a7caf144518032309c05d869f08a2309c05d92a70176006461380ed1286446c92f922f1292237c74b81b70f561ccc397872d2826278c9e38257028e47849a0960919814d0696d946ca67f09bc0678268a3d718ec11196729d2f00643b08c2701763a5c4a492a69d2f006446f8e96984f00648f5837f2786255c46f8c2724cb1d8474b51eb984e00643b080bb0e861cc465493d307aa18a492f89572277237c545876e9d2f1d0c399873124c9309e00c87610eb6309c3da925f06fe34bc89d8c2c984f006405d875b184e1894314943f1a5d309e4ab88df12b21e2c00c87610e861dc4199801901761d6c39993410651280e917934690db5a3c8f58c5a908321b497f41b7a7a63a5c00c875d0eb61cc40db884114062a2c6134a03908206dc1bf80190ec21ed44ab88df1d2e1d6c3a1873326e25a04501526586560ccc3b98a8b8a364ad4b4d4a039962280c6ac484180323a5c3b0875b0e861ccc616837f0f6a255c46f8840836f) (q (ReplayFast.packedGroup 6 0x15e6390815f1af2256c8e0415f924635fc0af8d1b06f61ac44ad887511ee465c622824d05860c9c1448c9d03ae4f2c6b6962f291e36045ed837f0af20b44a63492382be25349538d6d291e2f6c488c7510f1d226e5ed948f10fb4a9c6b6415f96be057c5af8875232e31144a687bd1b020dfcb25949317b61c649798d7f0eb71ab4903415f92b625340af8d810f8a35fc9e68d1a8e5b106441b415fa32e31141bf815f242246fc6b986cb221a0f7c672463ba32e31141bf863a8de723644ad88db0df246f2174c23903f1096e174825b24411bc69c987d08d1f1d3c68d463ba452497c92945878f364de437445798eca51446b9449f8f0a589a0afc15f0eca35cc9158ce50d961b64a1f85e90f56091439087d10faa44a41bf87810d5a524c6b686930df21a8c206867482bf1d946b985e90f561c843898a9315221a3ca1f910d04aa096431283dd259a2f543a0815f276a2f6c1999129253235b221cc6e10fa90eb6394871f0e2e0c5e1bf830da82253ccb1d91a6850f00640198031064107d635b81f484c3177c4e341b788465eca08ac0f92aa503ee3eb8946812f1af48da4019812e544c00c40bb8e52150204bc5970033057c0db8019190e02ec3ad8d3d01f6025c1ba92a712964a0cba09672812f057c0db8b4b012e057c0db8019190e02ec3ad8d3d0d3e03ec3a181151a6e0984953894b2506214c2fa83a5050e5f3cba7856326c90a1e0af81b7199e098400c8c87061a344c2ae8286861b02ec0af875b036e34f495389430d3e1ccc9f093c11a610a1e0db815f0032321c398849e822b057c0db811504c309149e98c2e822b1d0c3ad80bb02be03ec0db82b5012e00646438d3d0d3e4a9c4a5928310a623842fa969f0dd21bbc1d280950d8a125c2328423199d025e0af81b70032321c3578d37056a057c3ad81b71a7a006464386af1a6e02ec953894b11c21a7c07d87310dd21b043628d312536333a00cc01912661f8c08a401982be06dc07d80190e86025c3b787770ec60ccc6758d30812f025c39890f8822b057c3ad81b71a7a448c00c409782be06dc00c87311a3e025c24c8ccf253634c43b1815f036e1d0c00c80fb1a3e1d6c69e92df1292237c04b8499199e1cc42ca876f0a36144a04bc0bb0e86057c3ad81b71a7a347c96f894b23aa1a7c3988097225a41f4667847f1a25025e0af875b036e03ec130843705da0a1c21c85690a660c341d6831706ea05f45a587d1012e3eec08a8f68875b41c483d86ff20f10c3621b875b04c2057c0db8d1f01f60a1c21c85690fa21d742c396250a6602ec0af875b036e34f434f80fb0e864b7c4a592830bea0eb400c8a6705da18ec7c390dd061a06240be90b7202215e47e6463b862e437208ac0f32bbe04522c3c5330176057c3ad81b71a7a1a7c07d874325be252c94185f5075a006453382ed219e0c3418b818902fa42a47be90071f8a15e68f5834101e6282a21cc4390af2442c38190fe8af31c0438290fc8873421c84886ff211d0a1e04a801901f602ec3a1815f0eb606dc69e92df12964a0cb7a81d7055a099c5a58375050d098605d801902be1d6c0db8d3d1a6e4a9c4a5869f11c2152c66782610d8248ac698426182be06dc05d80190eb634f434f88e10a96333c07d8743250617d4b7a878b0ef2177c17686e90dce10e447982611072224cae7922b20ae34c22a5c6c50a95139e1ff83e088a31ac49d14261844209840e381e68637443c94189390a3e44ac38f92e4852b1a7c9fa92a6841718ec23041b78e5a06dc00c84e72d361d0c04f857901f602ec34f87951292237c3b7894b250659cc0eb8777066622fc38f850302120c6c10586af0e5e25343f2910f18a2088c2fa83a5075e0a542c386f30de21a4c20691750ec6250c917887d2da2114243ec15f0e665bec19646f3836e139c00c809f2d3615e405d869f0f2a25343f280fb12964a0c8878743129222fc62888df0eee59cc11185f5074a0ebc3b7871f0a06075c19981090636082c14a86af0eb61f44397872d22161bcc349844b0e0d1bce27380fb0eb61f4400c969b0af2442c2c381b70e8602ec34f87951292237c3b7894b250659cc0eb8777066622fc38f850302120c6c10586af0bea0e9434286f30c7706442324587836e0064273969b0e86027c2bc80fb01761a7c3ca894911be1ddc3ad87d1129a1f942c3870f212a125c1c385aa8b0f0064273969b0e86027c2bc80fb01761a7c3ca894911be1ddc199894d0fca161c2d3856b0c75161e27380192d3615e405d869f0f2a03ec3a18949117e237c3bb876f0e3e161c28142958eb61f4435780fb0eba1a4414a84612216125cb1297670b550a56348875b0fa21abc09880fb0322119424b85ab0b0e0a5438195071e563d24ae980cd2311161e3ad87d105da161a31dc75d0e661cc4196924d0a31161e09883872e8a3e5a2bcc1b702be1d6c00c84e7013e15e46b380fb01761d0cb4d84e325ca32fc357887d127224cc42991f5117a18ecb4784ff1a0a1b442c383a52fa9161e0af875b27a6319c0558b7d048a02ec35180950d5e116488a858690fb1d6c00c815f09ce5a6c04f80fb0e861ccc89587770ec60ccc9da8d9e8c77138c8fa88bd2d1e13fc5bc8d048af31cc43ad80bb02be03ec2738019013e36142bc45878eb61f443864579997e11fc350910f0762341447b88a52bf9) (ReplayFast.packedGroup 6 0x2ddc14581911dad315e1bc8c518f9e4b72622c5e71b1a17a46cc8bef81f618a43288e9c97b703ec3148ee296f31d8c3a38629264218625bac5e70bd219425afc0170fa52d76acf8ad9880e1372567cac902bd226e369889a959b1024396468797ee2f9c3148bec8cff19fc34387089593027c68f4ac5880e498c2984a9d880e409a549d3fd12912a467e98ef704ce3f82547c09f02bd2a2e8ca91c694db1a9cac94a5ba01a43fc2d09108944b403488285a321fd282e84890e3070a40324f8c6772c31278e398806100ca145432085308e231d842b787492d36280c38849c7ad361dca4c7d3d7234d24fe92f83d4926f1d8c49f463f8d9618fa491c6990e8a278cac9489b8d620b0c480870d015e3c0a3e6c7632f450976022851882cf059c2b587cd113605a42b591f104ba451c518857123b22a3a44dc16718c25cb4621857127f23062440c15723b5059e2b584ed02cd1f366308ad915aa0972393c38521891a3e02295ca8b0b1a4433f949c835b1aec3d440fb835a03ec8ad8d5c835b34cc6d093a91286446c34781ad0b0a368c2cd87cd01f635742768acf159a057439390db2212497c0be8d9517b24f02393c0fb1aba13b42c28da3035a15c423f8cfa8d1f03ec2c58d5c8b0b161407d8d5d09da3dda2c2c0fb02ae35721acc49921fd03ee0d680fb2726368c2b783590ace34cc65a923911b2256c2c2889a86b306b49c980fb0b360d645ba83a78faa59021acc35918ba06b49c98da30ade0e9c1bf889a8c8f431c7b984fd21a10e9e1ac8c5d035a4e4c6d180fb0b36191c1d38bee8c8f255489f862386fe592a1acd25b01f706b42cd83590ade15b46d180fb19f50d660d68da10b361f5c3de8da306b216168cb837f18b90d666d1889b2366248a0d6c15f035a368c2c288810f7d06b60af919718ba0d646d0862316ea091435381ad196a59dc67d86cb0d1d06b68cb8c5d06fe057cb968d5d06b23684209862316ea1a9c8cb8c5d048a06fc393864719f6160c06183ad1216250c917853f028e06b2323c57321cd188e1ac8da1037e465c62e837f0c462fbc3a882d11f2a4cca311c7ab06b21f3c6d0972d1aba2b3c5668d87196a47ec0478cfa86b30d640a3919718ba0dfc3118955227e34cc3238f6d17de592c5ba837b2e49191e311895523ea25649418565232e3174b968d5d0efa32d4209893719f6191c6ca86c705c22dd41bd86bb2a1a263c6c542e18d8e091435482e0926f15cc91c8d328c8f160465a8565276634cc3238625221e362a311c565037e5cb46ae9211113636542b5857319f64e3436b83df2766188c11986470cb614b425e85d28c8f1b5c1ef862327661d64359950d0c8e4abcb3c87f126a618221acd19718ba0dfcb968d5d06b221d437c88d912ba484444d8d950ae633ec9c68cb52dce34ca1acc37f06b20d5c33587290e4246fc49b8954925f1c948b04923a6fe1e3a484c0952ded226e90892291b2a48ac67d4881802e34ca43ec4232865215643189088aa71e14b7f855282bf04140af8d7e820b04146a2855f020a47446a247b98eca1ee241bc3792ead18ee271934c820b04149c98d810ae633945498a91011d04168cb8c45272636041bf810511b2346c91c8c9d0c76138c42a88368c77057c6bf810511b248e464e8f6d17b6465c62293931b020dfc1bd863b16bd21569c98d810eca35cc0af8d7f19524d6a31dd64b0df2257431d4837a72636040af8d7f020a23648cb8c45247232747b68bdb05a21d5c4ba43638bbe0d8a3c6d19f06b519d633a92e68e4f1c9438a871d0e4e24ba396c5e90bce195a23dc6a520f90e9e00c8379074d057e9c98a93152211ec352869f0d4e32746b68b5f02be094c5ed415fa32e311423d8d8106fe0eb434f8d6d02be35e4168875112ea1d94aff8d7288f736048cb8c4506fe360423d86cb19ca1b1c87a447b82be35e46c08789232e31142bc82410ce609145af86b105861cb44a18d81223648446b986d3020a1ecc3e8870d092e443410a922b07960a9423d8ce48e5b465c622824516be510444d415f9b02465c62286990d86057c5af86f5848a1a3e1bf85798f1a15e438c940e8af346fc389878c82bf36040af8bdb2886252c4a188e1223609343618699232e31141bf921124da35ca0afcd810d861a6454982db02be252c47085790d6e4e1431286f50dd115e66c086e102be250c88d82db232e31141bf92111ae60d4e84093b482bf21f45498a9104a6346c9048c9c820b04146bf894d02be35e434c868f234d0a4e3b28c5a820b4e4c0af87d5272636040af8d7911ee465c622877f020a09145af86bb06f659043d18d1b258645942af8731193a35b46a28293221e3394313929b1ae504169c98d81020a21d48cb8c4506fe0d521a6c2ad248104168cb8c45020a0d340af83530e4e35e43bf85791b0216646728a050d8a1cb46a24579820a465c1bf8c4486a735e434e86990d2e1a6c5af83531afd041638c815f1af225342bc8d81235235fc08288370d3a1a5c34d8b5f06a735b4b198c9c820b465c62282d117b62a4c548824506a62d7c36e8b5d06ee4e74b4181051f7d20de2bc8d81129a057c6bc8719235235fc8cb8c450e4e1dfc36e885516be4e7420688370d8a16646724855929a057c6bc8719235235fc8cb8c4505a22f6c00c82cf1102215415a94c10712075c19983790639))) (q (ReplayFast.packedGroup 6 0x34ec6988b4b1ade2f122eec5e90bba0ec465e8b2b19662e946b7c763290d17762ee85e70bd236246c88d5318a62f9c3b1877d09c60b449fb912a99cb33943174d1b8f961a0433c872f196a556c3864cb58d0219e4384870d2a36317611f8acc93eb08f439643298c5e0ca45ba867913ea35cc5f787cb0e0a3174957952f24ae050ca9d8ace98bb35cc21f86570e7a179c2f4872f0322063456783230d0e464c5448d8097df19e439787a303221e824fac62f087e0ca432b8b750cf21cbc4fa87050f461e84903817d031e2fbc92b805900c23e1a5f7c625196927d631785e70bd627d41e386890cf2489a4fac6890bce19e42f4846517de27d46554bef8c5e2dd431286790d021c1c5f7879d20ad2fbe6e38ec1087a3aba32bc5e70bda2fba194c6250c5e2dd434086790e120ca432b85e90c5e10fc55a85e70cf217b49578c5c8caf1e742f485e70bd6159c32b4c5d8d0e07f475f465793ea36541e383b11d210ca63178b750c4a19e434087090f961cf42f3872f1b2235bc194865718ba1e740c3818d18ae0c8c6948a890a3e3a5262ec3290cae18bc33c872f0f5206147388e39070a3a8a194c5e70c5e10fc39e85ed03f2400411b83288caf1a0433c862516ea18bc38486571c921e747264657887e179c5b686571b761e746e3465784ce35e4731462f9a363aec32b862f1dc5195e68d8c5d2a5e2dd42f385e90bda08fcaa78657159a3c0c2058f4927c649dc7b98dfd1a793dce39e872f031a45ac7bb4f49847e2b3434086790e1a3aee6ac87d09a3754bc3178b751a360ccc2f385e91e9208fc56693f11d2e1a0433c8ebb0e193d26340873b0cf217a42f58f4900e208ec38587090fa2172426085b907c214427a4d3f11d393c0e2f385e9047e3efa70dc27d02f2386a68dcd1b0c5e54bc1998ebb1dc5346ea97823f18ba0ccc2f385e91a36195c566840b1d7606140c88f769d77179c2f497d71d75346ea978c5d0c5e2dd411f83330d021cf42f386790bd217b4397954f159a0c8c0eb93e30e1a5f5c6948d311e9234ea62ec5ed0bce54bc7818d1b068a31740fc830908a22dd262ed52f1e06346c1a2862f0bce17a47b98c5d27e23a7432b8acd080a409a82bcdbb1d2210f474950278d1219e423285e70bd239246dd8e911d2610f459582671cc63a5e93b8e9e98bb54bc31786890bce19e42f485eb0e5e317474b87d10b7e172423383c728be3b5a74bc5e90e5e3a5ca2f8ee29d2f179c2f484032b323b8a62ecf032a5e346c1a2862f0bce17a474b8c5d0fa23b8c7dfc4050cad31762f385eb2a660f1c2b18c5c9d2f54bc19985e70bd23a5c3e897d71ab23aee6948d311a763aec9534e979e06346ca9783450c5e3a5c5668ee29d2f1a2433c84651d92372c7598dfd1d2d3e1e39d873d0e6a1cbc968829706613ddea9885db159d3dce7818d1b0d1619e41ba828e9bfb54dc6fe4d1baa5e18bc34586792a3e553caae8f73051e0a2c11d925727e2050c6fd8ed11c26508c27e8d1a9ee70df474e4f49a90659ca781cb750e7a4f749548f032c02262e94b898a9e071cf495493dd2a5e1a2c2f3938927225804a8f89c315663afe0f28e4c9d774c543fa4e97887a321a715cdb11c5a099c7154e1f83f20c241464e1d9c3a387c1c38e189ceb1d8cb024e1ba7ba0df270ac0171695368e70d8e1d04ce36ba6d0c40b0e593666910837c9b17088c1138e44956f16841c6462f8c5e54ba558cac70c522b8a4fac9f5197918be3128b750d0219e42f4862f0e1236645584ab596f618a45b94ab18c4a19e45ba86810c5e1c242f38da28c5f36843178b750c4a19e434087071d3e311472885f31d661004a99462f96ea189433c86811b421c1c11d82ad1b16179c2f48ab1156a36246c8862f0c621d1455b8ebb0c2a397c14b8e152a3237a45b692f3129e1f9c1998e9f27e237f40788129023e206c92880c9071d2ade2f38ab7156603ac1fd89072a8536862f38da11b475f5c6944da18bd23666beb8d959a6218a469d4365ac020d926c5c5e70bd2364c6cf86291b4d361eaa58e2a9b0355a47184d45ad72364a675c6c10d8a33e2672c6790e5e4cb25bacceb16ea179c6a280171a5236045ba8ceb1a8a1f3c21f801719ca54bc19985e90d2e1d1c6998d310d821d8cb294d8196ea33ac6a280171a7533ae3ea8cea9aff37bc27e8e689af31e747384d738cf21cbc0c281870f5133ae2f385e90ca233ac5ba4d6d9ca239d41338dca9abb394474482f51bf9356600b8d3c89cf17a42f584e69a8b4b74672c5e919c934ce15a8b4a9a5f005c6944d1baa663ac267dd5291c7933ae2f48ee319cb339431986271b3933962f385e92d5e3642663c6e51ce932d639e872f0642179c2f48ee31ca23a246fe82f50d0d315eabd8e30988b179c2f6827717df08d40fc4bdb83ca2dda5bac5e70bd22dd43288bda96eb2dd45f78c5705da179c6c685ed087e2ddc0fe81e51c8e0ce407d47e9848a0b441c383830fd24af25bacbf3188a2dd45ed837918ad2f6e2f38d8d0bd22f6c6cc4c578fa6314600b8d3697df179c6c685e91b322fbc6288c5699630b443aa824503ca4af495182f8993b39342f98eae98bb1a242f386790bd6100423383c698a3179c6c685e91b3203ec3148c51087e0de492c4c578bce36342f48d99188a194407d86290bce3634345867918ae547c5f98e4f03ca) (q (ReplayFast.packedGroup 6 0x36ac077d5470241011e06a80471bde001c82d83a51eee3a4a023c5ed1bde179c9f180c9000e399c0238de71baa17cc0778367108a010c6f18ddf0366001c6e883b71b9e545c0d34845808e1a0434582aa86cf032402380ef1bbe001c6f78e671bce17b42f393e31baa17cc01780c50bd2101c4228dd70c2a2a9c1b3484580860d9e483952e81df37bc06480470e760fec74884831bca144c2de94550e0a37a2026c4851d21011e0238041005e020c0a891de808f0104017808323be37bc14b8e670bda179c9f180470e7a013406183671c263a4407780070d121cec39e85e91c02041c7028e071c1a361c0c681c5072620cc1ea85511a962112748c5e90bd61c6a709cdef009a399c7094d4b800e00b42f385e9038a17cc3ed814b1a95399e2048e90809b020c020802f23be1cec39e81072b7a37bc0c582970bda179c9f1804d103a212472a95cd1c9137be0698ebb218e0104017808323be399cabe90fd031637ba87ec73b0e7a0424bb94e1f842e08a411582251c3e39826fac5e70bd237d20fdc5e70bda085c11081fb1c9943e60668089279256b272bc0f32315394e1f392509c8b0fac9284007800e591472b4e438bce17b472993e31c85387e34585e70cf217b47228e1f2a3d43d6aec87eaa1cf03cc2444e578e76145472b8006a18f034c0668db69c1f04dc0958e0e9cb300fc01e8e58986b30d43e75087826a39f282dc0d52ab1409e68b86291a293efe0af809f17753e1e38287d69e071e743eb4eb38bd24aac7598e6d0c662fa2701ce37025a380a768c23f20093ace2f4955125553ac639d81a30a313abe1ba81f89b0305446c04ead8ffa026a755c1292f913a462f385e90e06459a73dc187030a3a62734c69f0e9a484a663cee3198e3b2272bc5e72a0116ee2dd8ec8852b1d3414a4e4ba83e026a719c0cd2b0d389639d80450a291cb602d805d0e59164e2c987d09c37057c2f385e91cf5382e39d85149beb1bfc3284007800e3aba045c0410115377609e9218800f001c6fa818f1d2136fe8e295708a5314a4b4d852a97df0324ac04007800e54ba478c079019e026a003c007210e3a42317c2292889139e03b809a816b0a2c1be4007800e431c71280f3101a382c0874007a18e471471280b51b7e139c0038e6889cf033c8739570800f001c71982ed027e495a003ce25016a36fc00390c7238a55cc12f90e71cd208ec07582cd0e0a3aca05ace2501e63e1c00390c7101a3b44719812f021e0bb4a8f8e4b09ce02d411082251cd218bc75844e7800e17a42f583e3009e317475883eb1f7e3aac40d83e1101211b424293ef1bb902d60038e2501e6431c4068e33025e043c1768e91016a39a4478870517de386a05ace33025e389401480d30fde201c87a802f02121cec39e85ed0bd6010404181070045001e01480b51cae00f478180071cd2086c8138e33025e3ab482d84e70fde201ca2d825f21ce3a446df86890cf2082c0bc94031c4a43d6ac08ddca1cf179c2f6825f04ce50247254ebf81e63afa7bbc6890cf209f40c884612805001e05a8e571e06001c27390271c6604bc7bb508782fa3aba7bbce4b04323dda003c23b218e179c2f6951f03f24f8c176825f1b7e001c705c1291c15409e74881891d5d3c0e75680d101aa3c0a05ac4e71d5a02d406b80cb1cd20a5c6ee44e787c6421a05ac0b51c1604a47c3802924a2206c09040b58bce17b47df881b1012409c73482971bba02c405a8dbf08da11cc9f18eab1c96139c1128eb0a04f179c1108e4b204e0c92863ce0b102e0482843c5e70bd2421a847c0c70161421eacc9292a0b7179c2f486e10dca1944758502786123a427dfc1211c153e1e01d8e0a9eef00f47259567038a4c1a7b9c73d0e5e311418f956e9e9303c49694f039c6636fc768c1851d213afe097810e9d7703240698dd89d4755fc73b4b6f8d861b1c5b74e8584662b32736c6290c4e03ea07ecdf1070e37ba045c0310bda17ac04580fd0045393e12293349b8b1b043744d879c0e384c30a8e0c9b03054c8ef4d7f9b7e371427e8daa9adf17242984d1bac024f1a672d5351bd92f6e7718eb30be639425bacd871c791c066bf8e6c8cab36345ed8bf286cb1a2c39e83648c5f179c2f484090ca912ce9d8921f2c950ca61f984b2863718bc5ba86790e5e1c0418d87a30f42062465a431b96ea18bc3808d1b0652339418d85dd881658ac036872c86370ca43808ce50bce2dd437f862f1a362b3c21f85ed05d217743ce85670636060c6c0431b8e7a179c397832327d6553c8c98be717ee2f1418d8ba48bbb18bc21f85e70bda0ba42f595b72ace2dd43808d1b159e0ca434486790e5e1ea4957846106e64facaa7952702de060492e8e4d1ce23b047578e811c4e3b346fc822101ae0fb42ee82f514d6044a672c62f1d3a1e7476b4701865218bc21f8b750d12179c33c872f0cae33943e587010e0a2b3c7278b7b16da2d2c3a3831b0a3e35bc5954e4f9c9e179c75d8e851b2207945fb4e85959e179c7518d2917ce147c19c8ed115123a12751c1e51d453aee1bc8e9c9d471d1c34486790e5e2f1418d851f174a35be768935b2c8a082a672c3290c5e19e439787a10ace33924fac40b13e933963178ce50cf21cbc3d0855f1add35e63a9831a9adf17ac2f383c7159e19e4317872f0f4610fc2f4920706e64fac75985dd1a52) (ReplayFast.packedGroup 6 0xcc01a90471f0243b485783b105ea26c2007c06100be018c0328a61002a18740078aa700222a042ac8031006a3e0427e90ec80232b74530800f0a4a148c522806300c2017c032801513c61d2448984e3082648e446a88d912b64bdc5689297130e1aa404c8265002226fc6a1836b0de627aa008d297130e257c489877b004a00cc01a81e503be076455687df0d5657fc42186051586080c31286c70e464e92007c06300c2017c032801513c6298456e8749086e244c3bd80550022003c00984631502138c91c931711aa236455688bf12b6140c97b8ad12ac657fc4df8ac305e64e92231c61d00c6018402f8065002a298456e8749152e156451b8463154e523434490d51b6a0df254bc9130ec200cc01a929715a24bdc4378957155a237c35b97d90edd28de018802f006a440c8758a9b0b7239fa30eca4500c6018402f8065002a278c4898add14c210dc3d58031006a2a3c298969b14d22a5c51b8ad1252e261c133861d0ad2163c3e890f28c3b00c401a861d15361c148454a4580c2019456e8a6112261eac0178a450a625a6c3e88f22948b018c030805f00ca00545308031005e00d45228aa71dd613f478c4aa780c6018402f8065002a244c56e876114c215f42bb8a3715021b2c2874a4580c6018402f8065002a291401785811e4929160178a451e4216c47914a45805e16fc2d68f2893c72b7453084371226018402f8033006a018c032801513c6291454785312d362aa48178a97208a0ec421e8ad1155a40e435591730c092916031806100be019400a8033006a2a9c5228aa9806200cc5548f5b09fa4102554c033006a40c2553c06300c2017c0328015006600d455390330b6240d2553caa7006200cc21e8aa90b5e40e427e8f58955300c4019904309fa3d72553c033006a16b42de9033087a40f24f1c061006200bc019803500ca3b9c77c8eff09fa3bec4f18efc950b0dcc4f24a77958625e44d98a7183ca5f42534d13522a218fa518c257042a590a4b3ca31252e259a528c71f249129263558608948b40c4823843d0b6a40ea51ec5df249d288694b8aa893ff1a643c849c38d4a4c0a48ec2571239262e35e828a9227018402f806300ca4e4c18d8a69002a262c489837915d64ea44a1922f1b6a2a1494f9399147a051cbf549139226018c030805f00ca4e4c00a8ae314d2270c1a4833913ef0184018803500ca3dbc85190b509fa42cc85689e38b5a14c24c5c9132726350c4e18ae300c2018c1a483392135244e9c98a69002e4e4c5718a6900c200cc03285312d361f543e8898b1b522acc489879d1a8640a40f289c292272b8c0308031006a018c6c389c306920ce4855446380c2019423185308c3b00bc01a861c8c83030cb0996428c3b39fc87545898b1215a22e6d43f14a110d61998339133e0b6c143437186e22a9a1f0c93109f6212a0b5c40d29dd02c63538e4e80ef01dc0638e4b016100562b595130b9a01cc00a816b14d1072612292bc82d705ac06180150b9a01cc2b581b1035e055c0df8a450ade29220b5c0150b9a01cc0b594350ad6173403980130c3a468c1f085e9287e36d4ad0416b802a1734039856b2a2629a200ac5cd00e615ac00a81c902d6373c298856b0026187421a833105b60d22303d3150eed10d62b58dcf0026187428d8033006a544c10a83e10a321904270945f0c0e0d2421a8a2115662ac42c2c75325c910d62b59687006600d4009821507c219042b58dcf0c3a517c30391a3086a146439d873709c2146c0a381bf035e361c14e829f270216143a791a71292250c45f922f09fe244c4ff83b114e1244eb73857313ed1876195832f0e7e08541f085188b0b28dc2b98a8082d715ac06181af037e15ac06181b1035e1734039803302d507262e68073005e00d42b581c90dbe030cba781b1035e00cc0b8816f0b0a5cfc831416b8a62144c398873f02d60d2419541c98b9a01cc0098033006a072435a971b0c0a1ccc4f1861d066107262b585cd00e6374c6e7851b0026544c6ea96550cb650fc1f08519235e1cfc100832b0666244c0e48ab315aa28f45718ac70d8a2de20e4c573145628bc0e48a32922729c45428a7714e629ec3a98627122537562b585311b9d374e6e785311ba3158c9504dcf8a263d9cbb54dc3a5aa4ec26dac01905b6127a6d7c3b1110536b61bf92109b531d64bd34d8786f2350a43bc8772c95352e1bd8aa69a87006416d8d42954f093435d9574908b010c02086910d0a0aaa2e6c045008615ac8d743f981be17321e1c3f9078517361fd848509b116ee31293b307a90ede86e96612135022e35094aa809f120c748404d809a011c027808b032238c2045c0471c71013e73d804d809a022c027436789fa508a045c73b01161452026c04d009f013c06880cf1cd6031c6f082971ad1013602780cf018e0d9c1db8dd9009a3ac21dbc04f018e0d9c6b482971bb606246f24367880e0d9c02780cf018e011c0628dd31c5a0edc24384dd0e0a39021dbc04d0e7614621b3c04f018e03440238367076e1cec2e585b51ba6013428c43b79c6a17347644367809e0344023873b0a2a144c2be8e910b7638d2045c3fb2a85013e6e380471b6206246dd4047809e001c06680c91bde011c6e18da91cce0a5c6e48db5009a37041c986151b5a022c6d780f907a2124caa4408b800e01346e083930116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c3844061883246b4b47405f8ec24cf202ac74f0ae64d5201ac3b1002900ce486922c80631b0c374402f8ade1bccb7140258d8647a200ad14524fa220a008c03b1d55003e0078031002200cc4a488df086a0992007c031004a244c00780110ec2018402f802f006a018c032801500664eb49ac894b12864a0c88d92f70c7e0154312943f157229cc517974f141a0ec400388831b6a26ca02ac913001e0044031806100be019400a87610066252446f894b250600c43a293ad0bbe009412f87890ef643bc3b8876f066613dc49382cf2d020a1c53b4033801e00943539593002100c6012825f1226003c00887450ec21e243d5806100be00c401a806300ca4bcc4a4894311be446c00a92f724be4f0c31f837f00aa18943b8876f06720e0421a851b01da00cc3e782cd2fc900ce355803281db27645528a31145500ce01980352bfe207c4d94055806600d4a1f8ab9154a1aac3024025801e00444898105004a248c312862d04ad00960828913001e00443a2876100c2017c019803500c601944be802500aa25dc302881f0c4a19144b0897906721dc4498801529a9015608280551226003c008876100c2017c0318065002a03b49ac8963135225c2012c10512fa015400780110d561abc0128965079218943148257a87e25e2082c055001e00440318065252e041412b86bd0d6e283c012865b079218a4a1f8ab884af4a5c08289130f56003c3c487cf00aa00443a287610ef6018402f806300ca095c012865b254e250c88d8015287e497c55c425780c200c4019803500c618149b98625069226d419c8f6f0ee23a1c851902105e60f82082c913001e0044030805f00c601943618699002a578a02ac011001e244c019803512d64a5c52b89230c4a18cca548a4e804b28844bb4011801e29743a7891300c2017c03180650022260c97989432236455c00a802504ae46f44f24025804a03ec3698913001e29743a7801113064bcc4a1911b245e1a9c92f8abd0bd20154509923914f6041451994c30d562aacb6d8a2c820b1b2cac8969913c901563a7802f006a5d3c8ba8a3326aa29ea012c913001e29743a7801113064bcc4a1911b00c2017c03180650d86538c312943f002a497c55e4011801e29743a7929701f61a648d3800f252e03ec34c89130d860934030805f00c601944a5894311c2446c00a925f24da2af2007c01100aa0094007801100aa0da4082806300c20d2448987611b520ce4231837112d625dc27d8965002225f44b58055122600bc01a852512e25d3c4b3857310da27dc3e58a8e89f7244c030805f00c6019400a8c1688c701546d4800f00220da408284631a96258a231c91313a2118c52741059b52244c0178033136225844cb824d252e1af41458371136a0ab4082899086d301546d48011001e350c1b6837712c625ac4b285cd12ed0156008800f122600bc019803515ba286c4c3824d252e53dc35e828b15a20ab402a89bf26e60da455689eb020b0dfca3d405592261eac0088987252e1f3c56e8a6100c2017c031806505da0ce41a4801513ed0046489801115ba1d845308749001e286c030805f006200bc031806500aa27ac4e8837f002a26fc9e182db12ae25544ae828711be44fc3f383330ee6240c1c5969b028e06cc2b1819480ab004402a89bf06d6350a02ac9130022003c50d8add14c21eac0308031006a018c1768339069204147b790a309f63a1c02a41058fa237443e740558672244c3b087490ef600cc27e9121126624949c482f3203d0046007855b0022018c030852305da0d240f2803300aa0ce480e405580660ce402a40118a4607944898a5d14260044542852514f600bc01a824505a20dfc1aa965d0ace21d407d92a111b25d3c082968f1465148e2918a131eda26e2292c6b9005e00d429245238a46350c4cb861d246a264230ec9130ec2018402f8031005e018c032837f002a1ed44aa913f1206051c2b3819a8a471d1c489876100c2017c03180650c3a265c1b689c906fe005416d87b5050e255c19988df0ee21fd4291461d8c3a3db41b989908c3b1a8c2ef82450c3a1734231461d92261ae43b0877b00c2017c017803500c601941bf8567002a1ed42348959081a108c47986cb1335173616d82870666244c1bf806300c2017c03280150e8e244c3b087b52cca255c46f87710ee61fd4312969b287e15849508ab88ab736a40078a070ab63db44d8455b9b522aac4898a4f13a2496c4ec4525884e156c23445238c4a50fc506401194ba01840188033006a01948128f5509fa40a481585650a61003e008800e80ab40843ce901e8023004402a8a5c84cb1d1c489876104c9118e3a389130ec2018c030805f00ca005421a837f0f6a255c46f82658ee21fd431285cc80ab36a452789131a96496c6c3896b1396267c1bf965e8023018c030805f00ca00546d489130022361c132925b0a460154031806100be019400a923911aa22fc46b928309c61d2448987610ef6177c1d886a113c24bfc2fa8adf124e189417984628a4726944e889ce88c750fc4d942659b522aac4dc8a7b13c20794012cd4b130500466d4891300c200d4032891d1a96361c2af80110a620094b4d90eb076201564ec89d11361009601980351556260c4dc80138762079481840119b0e018c030805f00ca00542bd855f1b52018403183490062) (ReplayFast.packedGroup 6 0x1d9436391ed2dc52c4633087170a712bf63b086fc8cbf197c8cb8b108cbf2bf45b5939316da2d043a78b690ec224b41d6837f0d8e197cb378b65059e5a0257ecb2306e60de45888afd27262db45a089d116d12c8e9c98b6d16662c8c5b48b411eda2bf44e88b4e96672ccc2b290c127262db41bf8b4fa4b62c42599cb6916824e4c5b68b592d3629a45998e7f169e157c8a44e7f8e924e4c5b687610ef615bc4ef84e30d8e19945018b65059e24c4b404e798c76235272bc37328cd365e36f8d969ca70b441aa44b385a212ca4e3c749138d393e3a3887911be17dc3b881d706660c7226dc4db25ad392e34d84a70ddd384e271841307624f2c4f08e0d11ee167445284409c1b0ec497193ca9c0f1e943d3873327a910ee3618245056a0dfcac88d77282a245421d4e0580de4dda700c239047e0c826f7c69b094e5e6a6f4c2d1147937961bf91bf22824c02692d3fb17ca1d5c6924de3861207da1e2c39d0789378601380cf24a104b6096852b24f251926ecc0d12b5929a62b88a689baf157c9b6496381aa1dcc3b7896326c51996334866524cd37563dc856f2685338e3dc856f19c5374e2b8922c8f6b15bc3dc87b5245a23649de4dd185b60c726d4c235063936561fd84852c151ee63dc856f12b64f0c4a68d948f7315bc4ad93c310ea48a43dc8dd124524c2491a8da88f73256c2b7922927861ee443a930906e636a41ea43578e520d5a6cac7b924521ed491687130cba469c6ca4dd18ade4f0c3dc8ac199ea2b040474d959b2a366a6e1cc4f171a4ec458a4da9a456306a6cad22b1a011ee636387b89aef091436182b522b25a7a288c3c32b1e5cd4288406b80d629042b585731aee36546cf971d232e0f5469880171b3a1594bd4964126462fb45b98d8905a20ce412280ed1cf20d6a6cacd312e3a4eac8e34d87828e0a1a6c0c41329d64b7a6a5c09f198529062b595131481350e28f91e29a3758c4558464ba2be569a106c20d0c964a2a565c40909bd29062b6856f159648ac2b6856f1482443410a86d927820f7455880bf23c92b2e565808f19f132c601e9405141d1fa63aa81e50fd232c494e838516b6217a609c77d2f8d2ace0759511263a137222ac455014a2aca1d1c42507452f66013802b005a00a47ad8ee708ba3d5a5eac74f15ba4cdc8d44b7988021362575c4d3265d24b61bf91bf12aa44fc3f1878f0e3224b2568c02b00522b42571c5630bad0dc601680292d360dc256fc24505a2009c01580290c460dfc439887110a6218c13782fd0e26504256ec4e315cd2b5617e92a304dd2b4645f886315ce1ca417e4ac78d3e4a9c93e802b005a1d342fc4ac5819e086c8c488f0801f003c6c04a9d801e2a720b2c00f02c90d9600783649587003c5624abd801e58f2347c00f0d1d2ae600791f283db003c0f64799801e1e62559c00f2b352ac60078bd489e7003c2794aad801e2f62555c00f2d812aa60079262954f003cb1f4253801e094a16fc00f05bd241e007890682c7003c0b14aa5801e548a2a4c00f0a912a5e007947e9257003c4954a85801e4fa2540c00f259929ee00792d094ef003c964490f801e243a539c00f22212986007921494bb003c8f74a57801e477a527c00f22f1008e007802280e7003c039408f801e023a522c1cd04f24f8c9c586ab2c511c462cd871089531a6c2544983807e260a31dc77d0c7528de35096b48a971a5c2a541618cc60582519c751296128c63a7935493571d3c4d54a2f8d46596a40fc03f103d28b63c3936a94571d4494e45558b161552510c75315bd286e35097de86331a8418c4a138d425b7a4d2c747134909960948264885f0f94ad240c1885e0302507c2192b99018e3e28062941b13bca564a0785ce437a4fbc0192e6d0c7600c831c86470064191431f80320c7a3afc0190ebd27ae35794d893cb006498c48878ea6221a4f1c6b31f6d27663b194e093a71abcbdc49cf84aa5ab24e5c747285527263bc95f2937f1d5496744bb8d5612ea4dcc74b2e7526d634e94c085531df415449b38e8e52223aec75d2e1514ee7fc853a93631d84b3149a58ec259924cfd1fd000d266e2b7912e932f1a6c97c4991801e102c11e9190930f53f42d091dc84cb03c40874003887a58543fd809d0006002c132498381aa394a4bec43d09f525e609480f1016655824bbcff70706426a4b8c7e3227e0b44a20866306a925ae0078d1a92cf0dcca8549658d664aba4b1c137026a1dca4b0d239295e443a190c0190641232e465852892bf16048d74927801e2f54198491d801e463c91d4913801e274a40fc3eb08691c8e2df87d08cb7009c87a461d8192395a059c809112a02ca2fdc2212b990c4611b8741062250b42fd865b2b321b349ed4605827a5dba2e6c00f22c61c0c329455b81861b7c9464525a8c2514c22f828b0bfa585a291c7610eca355a283c7450e9e343a280c7450ea2482a27dc0cd2b5913de69482d1096634a4312943f1b2912ce3aa82451b864a641c084b2898f592c19c944c88c7118c7fd83811fd1118e1c397e2886b00ac9e840c184b203021f0c4a70936304a1b8c5070e2e14021b4c8750df223644a7853f05e719843c842cd801e131c9a842878e9e4bd4b55401b803610a4af7952d08d10996016843d07da4c9a12bc17d2121041617a838e81db1d549cd4065af7a4674b4740638d5a)) (q (ReplayFast.packedGroup 6 0x43ec8444f2b96ca58ac0a1840b2ada3caa1e8c39307ca0f42401c803211d3ce62d081b895b32b640d44f2b886e118e2318f2b1fc23bdc06790c69e573cac79c83871e223ec47de481f8372571c41582b920fd118e7158e17218e118c40f90eb1f2d43be5309594a1d73c2c87d8fba9c2f3c747d390072112385c7e250c79ea63bdc7da90eb1f1940068008375064940e62b694e69e573e5c81c8f0a96cb2d943708b5d080e03fcae0817d018642ba5b2c0ff03223c0c07f8f2b02fa06245b24f0381fe1b847814fb19c2e3ec281ccfbb1f631b8407c9549102e471427d84372086135406f846d218d385e07c9549102e471415a957296cb40e45b290ef1f6204ac07c811f102e471470b9572a1df3ec40958e3301f243bc08f50fb9c660484877c4a721dd43ae09091392b592ab607c954882bb057455650c7a80e3cca831cab10655000e0688002930f03544c3401b814a006a0f6c37503d9378e3be917c95a31d5c568443b8d3610ea553c6992f3907a610c81e8836f1b440db4a0d846e378a4b5c73d12d510ae2158a0c923b3aac48e47c38d421f0a221c69b0885161e3ac8586822700a408946b790f24e5a292c6b70a49196e066865a931f1d444c746918d222a9a827cce909363282823c437209d385e15a908881ff385c07f81432c5614c420390469c2f03fc37087d706f22a226ffcdff27b2385a829c46d0c953ce61c38f9a81ff03fc0c290992ed13cd637090ea81ff43ec79a8f3901fe43f4863905320c6440e09e962aa1fb40d407fd06306f25b1407f832aa1f7431c831813d2ede117a863cddd20c52f5e3c8874f17ad42c633d868d08d142be2ca81a8a0c7418c06190c720c6165479a848d032a0ff4adf5063a18e42bc79a8f39216243ec831962b0376065287dc45f032a43d620195bea163431c85790b0a1df44e427d50c7a18e43b60a09218a15f431c87681a3215d43b63708f35036243ae2cb87d4a1cf4d4cad98518a1bf03a426e50c79e6a0652858d3230dc242c279acf35033e42645054f3582f23cd2858d73d208d3cd60b79099201a3c9c79a90908c973c9c7c18f451f5a192c0904b6d88c62db2857d51308712b6606f80c315b1426637097889e6b0ad41c380771e6923b647685f69947328c84c50ada382472401842bf85820afc03950aba8ea1baa84ec6970d3a197a84cd565194d136620384d8a0ff4714783506787d637827bbcf770cbd136606f84d8a0cb1a64afb91a8825f04bc0958f4aa0c71b8426a90529dcb03240668ee486030c041be4f4180ee3d0282dc72f0e7a1cec53d4fb19f623e5c3728fa6a0b319dcbad50538ad2411a827cf4526223c9a795cf0b1e561b9478e5047a1fe4244372910aa087101c26f503d8dba4e7281dc239267140e68b78fe0a06b1b843eb50338d72119a042c0850159151e2a38568812710a40494f038b7e3c0a818c6790d121182817c3811fb140ae33c868908d1295e39e873b14ad40a61c19098a04b0b7c18f4ffda0ca14ec1c2909c89133ff471784891bd9407e33c868b0519328e319862d19451dde35e84668eeb1dd43898776a03b0b9448e4ff98bbe17846c44fdb847a5a5a675c6c319d53e3e33e90b097c31b84bd6863317c13d567aa815e84c7098c03b4e45832a09f40cb481f9c8a207a7b5c12f21cd3d960a1823706913bd6ab7823504ee4ce43a04ef18d665a42774c029005a009c77441d1aa0607447b24e2b9c56034c7784e2b9de2035c0678ef496eb2dd4715865e94af041c52b4b4f80762d3a722c387070a3daa1dcc3f10be60ee47224f658bda1d02621c15b00452d3e01f803d1f1d0ee61dc87fa911b2d3c62143b9911a0ee27b0d0a90706438206ec04101b93c1e7dd8f0b12fa420a778cef1019a03547834ef19de203447ed481f9ec20e0c7b246ef808203640394117822e207c40841c38382070c03946ed8dde19743764fb78d321d148e64b6da0d23f841c1907e96432db459084a116353e06593849b166d023612c808d05493dde319862716e1391613380a096d7099c5b5488f807e39121d9c6af2fa90016097808921ce2044002888f07653d9e6f580771b993d7633c868908c909e613c96f89eb73d6c7ae8229043641627aecf5b209e087c8334f5b843a08ac11390529eb3519424983d29eaf138c3884dd589c637527aac0fb094e128463946078e8a0ce43039592993731c46408c9b2d1e323a244c1310911000e1f680029e4b01dc23e4f218cca19b278cc4a10d8a106423c926123513bfe20084de9dfb1a6c47091d508825e543734913827e03a44894cd199a22a12183c019060d3bee36c939c953b010454e476d87ee08ac3b695da839f073c0fb411581f20fcc08a8ecfad3604b252ec0291d9d0a6607284012b6109c60758703081213620e6c1cd0532010c20285fd200209c452e959c9df303c4aa44eeb93a22d126a1c7491a853b9e0f292bd252a4f2a75dc5a31f892db62538b6c81bb03740394eb18d8659aa755c043065d3a4647185a69d0f010c119807289874324ba690ce897b130c25e80729cff1d4c3ab8be6988751648804b6d89362cc247ac0ed11ea220a5b5c5f30cbd2da648c803087c30f849dd8c4287c30f8460084a117f52d967dd8fc50dca3f325acc0c32a0913de5e28b4b09ee30ba5a7c5a10b3e43ea5a0c4a718c12cce2de97ba9647) (q (ReplayFast.packedGroup 6 0x2b3c1bf8c22954f1d145534ebb9d763f1a90ac40109ad482e22c95209d6b0f941f78eb4a40b1d84a5a8772a3af19fc673416d8e7e2a040b68330a2eb5a9c03891d6a09b088c115904c9ef300a40168f789d674b746ae8eb29dcb3b948ba8ef6a3fb15c42b78cd8a3e730dc2b98c1890b3211c42c515fa2be3c8a542c5612c6d09ee6b2856d1a05074ea3891db228e43d4a1c827a82db074c0b6475f8a2e011454245ff8bfe1d7a57dcb0515f615bc57c51f1802e2f12894d3e70655445677991291fb1182630491149e3315b478c511d87e644728f7c3f30a55437e20090de87f70fecb0851ed8b221f5c3df51eb83ca1a8c13751d98d9615cc8ec4cb19962275a8e5c76106720b441bf8b8728953a465018e9092a309143bf8950954f18b48d491cb154d39e673c929ea3cf02bc95b51e589325d928f1c56b25ed47863f8920491db1a5c47651df8082011482751dd8eaa0ce489751d98ec2143a8e6c3310656557452743db802e344a109d6ed284e0f6c109486b8d8a18b443551c991ae4582485c90b277e2c728dac20f066146be00b8ccea32b18cc32f4fb7826a5b2a658c8d912b618fa5b2c41908262fea5aec6ad0f961e82251c573094524a62f08b648dcf4c7c4584641a9421bac04a840d2f61185e3e58c508947106405d42a584aa0a921d6c7450edd0da6360862d2972185c10083cb0c8102ee37980bb22f90d5e1d6837f06d224a48ca835688df1b2c49643cd8bc21de434c87450c5a1d8c8d48fb7129625243c588e111be52e430b86e711621dbc10d83cd094611bc09c87ed11e621241238202947b1b649ed42ef91be1d2c34b863305de28f24edc6d916b924d63a7874d1849211631687630bc21dfc3a5833905a21bf43cc96a1126613a4275913f10c20d6c17c8249048e32c23ccc74b29650d5e1ab893482cb05944ed88450f31270e3a889c2a34718cc9d851a1845e5a9a8cfc7530115192636686492c2e0fecaf051918c5a3eda8c4c6d305865a128c3c385200d45f61bf952b2459346eb548d1aa2f319f43428706a2eb3b940638f2e9ebb001c1d28f5c900750bc401880a8aa315242a85063846e0cba26eceab0656418c39f83a280cf01bc03384dca2e70c3c1a4488d911a45ca75dcebb1f69457e77b85a31e392236446915ea2e72234805516f8c9e1934039516b8c720ebc14a516788025b328b1cfb50b3e3f2a049c25901251e9e35687a695970b6c18f40eb81d61c0c565515fa01e1674803502f9fd640bc7f147278e4e41ea8acc0f32bbe3afa194c8970651454e14b832e8e7318cc4f244c58e720caa25fc4bf098a40128a8c7f1039e590a7fec427085a1352559cab309a918263048ffca2970064a4d51498e9e1d343a88bbca2831cc40d6513b8ec2147cbb042a584220a9289ac745276d44be3b094790ee11c4627183390e2137a63bf8de894d3147c534512984ce3f3a88cc7d50f4d1bd634c86c30de944563048d7ca2231b1c883c6a70de943f626784c900e543ee80691050b3e442287ac67d0d0a1c3270dce1b25b930c69ab8c309ffb32e424c8cfe9fcf0bd41338af28a7714ec7fe8fe6a1d754f46534f218ade3c82863c76106fe0b44b8b9120a15f592c8a093c29e43138c790508f8286495a83fc12b01f213ec89c811ea0a7102c203870aa09f1b4424a5035880e583275cc00707e20f9475c4fb1887a43e27aac209065d3cae3638a289e071be4af4448d8082011424642138426008a774c4e322953a0e859838321c5385e367922285c3104c17042cb858a0b1c03942c985920b2c0394d4b8de6275a68dcd1b06552c463c88b110f1d31ee0aa879896cb1dec3b2931b24bd2d7605c93a0969f0dd459e42f3875a0dfc2b787b50de6255429c87e305e511ae3b283d481531abc26780a908d61c321ecc4e322a65a3a0dbc3d9036d2b668fb878f128648bc88d891a93ff280c471465386fe188c8a087b484c31b2c13043e18d2e594a07fc3e101fe1b841bd8652903f2d3c2334671aba6507c84743e187c2030c40f817902fa05d433883e0903f0f848578189030a0f8485781810ce31b844ff90528ca7194cacf92690a610f8656c867101fe1b8440f93930fa62d7487f90e30c120dfc1f0836f0ca65744b4b46098c12413c2508c7696bb06240be85690b1606aa40fcad90ce21b849c987d3103e43fc7a28b5d1e4e05e40c281a696bb1b845ae919707c12d7603b908f100a4714ae9843b0c112b6607f8ad9052e2d740a1832e96bb1b8429880712d2e0dd4544832e95b319c440f903515b2061487a845e969f10947414ad98ce2207c93d81a702f205d432549ffa7261f4a40fc18902fa069a3cfd1470ad1192e7a290f721fe11cc32546718dc203fc203950f0b2a19c232cc6992bee27fa231c20b0ad103fe07f818908c51826253904e88c703fc0be8f0308c512960af809f18f5118e07f819116ca102cab6962b0c12050c09386e11fc23d4c7f48ef71f1a0484113803b08c6206c21b8de11c0a129470b460996ca58ac0a1840b2ada1b84304859516ba3cac3cf46098dc22d94205962b00da19640a181272e7a55b456c8f2b1c0a439c30483df0f3f1b842318e17094e126c6a58f548c133ba406980ff2eda146427685690f3e0de41bd84631c2e18243f884a5094e2d3c40f4ad98dc22d94205956d1f2e3eec7858f6915b2) (ReplayFast.packedGroup 6 0x45e39e8323211e0cc47288297022d044e2f385e91d2d03f60be81910002063c05ace091ad1015e21f8b6b0f450006000818300ae35fc71840a3847e4fc202bc18f000302d402b843f0002001439e85e70bda028c9be81f906462a2462b40a380ae0004002879d06f22a24a8d4057816a015c07e811303a2407c0518b3283a31cf42f385ed1bce07f2089c001000a074433c868101fa1c2c829811300ae1a2c14481630b26482a0e8c113000a1f5a089c0571d3d03f602b80010bce17a4205959918ad015e000800500ae03f402b80050002044c0e8819102fa31120e8c001000a1a0433c81430fae414c29841138322268407ed37d03a1015e00285dd000302d40008c5700ae000400280fd02261cf421f8e470646159caaf955d09be583434588d28227000402b843f01fa159c3408e470d161c04a0182a681fb10fc4b540578002315c0898001000a1a2c33c80fd02f639441468e4700ae38c207ec113000203f400281930d0219e43e887d70e1611642c4411381fa0004002873d1bea3af471a8e5107720c7ca9c91931b16044cab48fbe877303f400280010d161f444b59231140a15a208bce312ad2187207ec6810cf2267c2d780b582e2061c6dc4001800a17042318cc7009e380c0c881891c5a37dc0be879d000e00b4345873d0bce1f5c91085910ad210dc26484cf016a31148008f5b1cb2014c3f58891238a32d407e8e371b6200046f640fd9c06001c70e8fdd01fa13f424440b59c5a37dc00383a50d16179c33c83b9016a0a2c5ba82ed022e085c1a38072988b1a2c39e867905163112663c79d0d0219e438587d6996b36f4ad68e2288c717043ce80051bea16442314c4586421a2c39e8d988b2316443e845c18d0219e42e0899f8e12331a2e0c1890b5f17a42f38cb50ca100162d780050b863a7a2d7c18f133e00142e18e670b8216f42d78679251e45ea4cfc005133e170c4fac18f1d3d267e00285c30b8a32d42e0c5bd0b86331a002cc451eba1a0400285bf000e179c33c85e90b8227d43838ee31d92372c4cf843d1c3117066228681000a16fc2e0867928ba3a7ca8d85e90bce38ba622c0050b7e064474f4a778e7a0c847594005800a171c0c48e9e8ff317b42f581198276046492b4005800a063c6ed81770b361fe208cc119004602fc53b4a0d9cba315a380c6790d021c2c6d940058ac6376c0028a0d000e0e9439e8701063e3dcc8c98e9520ae37cc27e8b948e03376c0028c450e021a0433c8707198f001c1d28dfd18964b72622c5e70bd21944228896a941b1a2c33c828d0e7a179c2f68a0d063e07f46dd4a0d8d1619e4146868112d61c2c7238db292d71cf42f385ed05d20c8caa7421992d60df2002c0051bb605f410c87018b621cec2894219988a37dc10c400582fa376c2b286810cf2331c2d88a0d19f638d475e924f1b160014089c73d0642547408940059c3a38d475e8007074a03f46d187011cd636dc21e8004941b331c71e8007074a1a042f386790bda2834724870b16ea1f3c3d58017000e312c7628dfb1b923ec47144c4b8bce17a46254e498bce17a4acc83ff1ce538f6340868b0e7a19e49878375051654e405a8cfb8e161f3c3d585e70bd233ec00b8c4b9882312a663c6810bce19e42f4870d198e38be3288e21877226826edc563032206340bd859b1bb6500c30e4de79c8e0c7a6edc0a314ad18760038e311d2a37cc7108ddb09fa187210cce09000e0e946fe8218930f38f47628edd130e379a6d9cf5d000e0e942f385e920ae36cc74e8e1999463292625c5e70bd2312a10cc0071d92372c10c80029be308ec9f84cc78d02179c33c85e90e1a1944663954101f536ee39e831f28ae3d7400383a51cc637cc7248dbb20ae3f9c73b4dc19eba15a26dcc7350346416a6d9c0071c9217cc74e4dab9d4638c2672c0a5166705ec52b479f8b7a1e7c59941d1800e0e9439d87350bce17b43978eaf03a1122600383a501e63dac24449a18d1619e41458007074a179c913403980720a5c72c41139c6e37b470c8ce51342044a6d1ce351d7a001c1d28e1d070e37c473e8db909fa00120b1c1631cc52dae11d87052d4d2b16003802d1d2a38847178dbb1c92398c72a83ef04ce00f456243b9800e0e9439d87350bce1cbc11b830903a1058e00385e71b7639245b58e9c80af05ec73180471b460ee434485ed0bd615a42a3816323be017402b84d69b4705ec73180471b460ee621b83b89b4717b42f58569248e058a1dcc0071d2a37cc6dd8e491d3a13f41dc4d7faafa3a3208bc007005a551470187eb238a045c050865b1b45045e00383a51b6635fc6d58dc1022e3722716c0471c5a033c6d84e518a8e05ec7ae4463800e0e94344867908c5391e00383a50cf217b411b938a9c6b011c71a80d71c5902d634586792a3e02d2701ceb5000d1fe67018007074a38c482b8dbb0ff2388210cce510432397a717ce31026e3a52707c5632805362e7308d8b0442391a701ce0f1c05377e71790871c6d00e601f80391bbd493e2f385ed2a720dd41744ebd800e0fb41f78ebc9c131cd4021829720b537de6fb8e0899cb001c1d28ce488c71e74231524d84720c72924c6810cf25dea717c139026e38ba730cd8b1cc1491e02e805709bd409e0af809f204d48ee35694d0a44f2f6c6b6865ea4471a0433c870918ba1c3290fc15f013e)))) (q (q (ReplayFast.packedGroup 6 0x7ea239cb9b08762f9a065c9b503ae161a059c0cb08e602ca30eccef1a75185e8c390e08c2b0894816411789e2084408b45ed8d4a1a7c64545e98b0217a22f5c581256a58c439f8331041e1d7a2f4d631256a1cfc8da8a808bcf15d446e88008bbb056462145c19c663c2a2dbc69b0d42348a2d7c90d2a11142ea4b84448003000428545938002452a2c8c00120390c1e0008306811b000404641cd800207322c4c0011459154e000891c862300041884551800236d224fc001093d137e0008d408123000404844cf800251aa25fc0012ee11236000961a810f000404344818002120214dc00105350c4e00083128203000408044898002460a231c0010d251156000874088931d8c435443f8ae632c21dcc0d52d950d968d993ae863724c44b142e98e8a1d3c69d42e1906212c2166c6d32ef90b063b1833f0c621dc2152c6e704331d8c10c425d815e4e8210cc6c1261907eea1f83d483f3306c24d8c0883a31d8454941638aa225120aec73f02b9045e24690ee82271f2c54240fd8f8e185a05ac2c113b501d606396e480bb16f46ee40578db20a92027c44922cd013638984130e3e21fc29c40478ea61f0a021c25d19a100e609b88ca80230044336403788ba1152008c6670cc9003e3a98e12800f158c166400587d23d62001c7531c190006000805d00b2011c2988002800300dc000804f000a011c001803702821a0439d959f26fa1a3c00797270fa235cc6dc8518800700dc0008007074a000c73d902a800700dc00181810099000e00080031dae001c76683ef1bf200e427e80750086371c21e8ec1000a1c147388e1f019e00447084003800200dc001804f83023a62001c62500023b3400385e70cf217a46fc84fd0266010c6e380051bea49dc7608e71087a000c63e81fb04424abcbe88c84809b000474c4047837e00da021ce7b006f000471c80470e5a011475c804d008600dc0008007005a384472d8eb71dae04ac10f83930c2a56d43ef4047800238e4023804f00ae001c1d285e70bd2567c9be8da11dae409c05a80730d1e101c75b8ec1007e0e4c708812b022640c407e4113807e001c0008ed707e200b41d28499087a10bc6e388930fbe08a41128e431ce2291472640fd800e000476b8e39008e0e9433c85ed01fa044c924938a8227001c1f88001005a0e9464e8e4d076a089499240b5800e00046d08ed707e200b4093813d028637e47408e1101e208ac976404f816a000402b85e90bce409ca9d8e391d9a167c76a804f1c1502d605a80011dad02d600080b51bea3b6205ac0012a763af400080571c723b3409b80471195015e02b8e2500ae1cec05a825c81fb17a42f38ca3194a39b465640b5800216dc76c40758bce17a4aaa4057800238e42cd8001008e3844ac3800f1c4d00e62f485e70ca200040038ecd1dae37e427e8c4a800b3b64000c001000a016402e85311c4a0002002c0010e76097400085ad1c49000639d873d0bce19e42f4872f000a000401c8057031a063c0bb818306ca154c03a843f0f46159c32b92771c6203f421f8e9b1b66545405a85a11d2502d618d85e9016901d600080390306015c00281131bba3e1c7338075022e08ec25f917a80eb01d470d4113807206340894117aa8201d40af40578072060c01c8057031a045a02bc057087e00e400080050bce19e42f4872f0ca2545418d91030ace157c0c783650f4637d471d80b582be027c90f8c23094a341c59f82e11a2d015e01c8183016a00e402b8117831e28343458679051a058a05ac057022637d405a41138e7a1cbc39d8001007205dc2a980051b8102d602b868b0cf200e40c7828d0bda179c17485e90ca205dc00286810e1a3a146ee8ac480af063401cc0570072044c0b880b480af015c345867902260a340e880570d1619e4089828d00721cf42f385ed05d20c8c08b8df529ea36ea08bc0570e7a1a2c33c8113051a17b42f382e9064617a432880390002001439d872f244605c42a981168227061c01c4057831200e602b83b90072015c0fc40759dbe39042cf8ed280af06446d5873d0e5e1cec000817b0aa6064401c800500ea116402b856880eb00140008039032205ec10c85e70bda4f8c089873d064617a492b8ce514ae049c0a1940300ea38ec813898684331cf4397873b000205ec2a980050072179c2f693e303221a2c21f89050ad107460e88162807300e462b873b000200143954039800a000401c879d02332a7c3e840399d3e00e40c88e212a3500e6002800100721a2439d873d18ba2b34700823919be064408bc68b0cf20a2c34087bb1dbe35746b68afa80731a0433c870d1c363b7c76485a11c81000608c8001022e001407e89f5007103f63828f87087e159c93540399d3e03f408b8001000a1cec39e87350e5e06440be8219087e159c01c903514f500e693586e11ee6399c0278eb9007255046ef8007005a0e947208e891dc62f6c023904d0c85086607e80011ee61cf4190821901fa00047b982c314ed03f6000811701fa118c02bc6790e5e015a231c0050002045c7c380fd1d3d07e60be80b4822f045c08cc187030605c46dc411781fa36ac00085ed0bd6045c0c681770231045e07e8117087e159c0fc83b9801e064a0fcc17b2806069a08bc11701fa36aa08bc005000203f408b818d02ee1fe208bc5e70bda045c9f18e510325) (q (ReplayFast.packedGroup 6 0x1a48468f97025600ec02080f909f610dc6ca908507d25194719881b0b3e494484984872c1a1c9ca1c8401212a420c1b38435043e3da480d828320a9053e034908d07e6223c7f085a3103a3c2c066899e81133e5c4478fe1102e02240908aad04063da2044c88f1fc23c2c0668817105601a48468f970256095c79981b90b3e424c0d28aad1f7501a64478fe11f2e04ac12b8f33077a01a484485a1212606947dd80f90112205c08f4089a12202240c68089238a095c79983bd111e3f8403490890b42424c0d280410c0a3c1a044c823101a47147cb82571e660ef44478fe100d242242d09093034a3eec07c851b1ed2022475f8757103a3c2c03c8dd912fa4bf40a74069911e095c7998069153a050c5b643bd9f2e095c7998069077a422454e813d1ed204844478fe1102a20a483d8493019a251478544939f2e223ca5e8fe0877b223c7f08f97025603542ee888f1fc203547cb812b04ae3ccc02084932126069430281b9105647141de8f068927223c7f08493130e3eea249c13d111e3f847cb85c11f2e095c799888f1fc201a406c86ef0d1e100c84290832bba124c556499f808200e24a2c1912121095e4a28fbb04ae41ea4c3c1750e4d25ae078941a928b223c7f08bef100e20645568f9685070c543f8825f050655cc785491d87d200e2424c1b3123901a642481b300d224761998b6c87cb00fc01683e52b8d21264478fe080d301a440ed091032241ea101c1731f7501a6834888f1fc23c2c0668237203600ac034807100da293c82a81c5007a08fc84a821700823e5c0958203108621243ef881d07ee0fc4090908d210618147b4488fa0f6062484845e98456223a020cf97037e424448e90890b7a3f84095859b128a3da477c88151052461479980410bd125160bb818d0b823eea48ec91d037e3f8406a90910b36561c0bb8fba923b06fc7f080d50256166c2eed7e71ed10ef60c5872686bf0fcc01c40e182a203840ce4235828616b4b154007800e0dbc1af4007800e05661758159261d001e91f80ab06de0944a0580070d2248cc35e878702b6008c8bf84cf077a4c1423287331565001e1b78691236e09444829233046a02ac0038563038241640cc83bd0bb924361bf87ab0b3624744868955227e25142a884ed1742188c4b88b2719761aec1bd8a26928b24744868955227e2564470837f128a1c843b28355195e0904331866b048a08549368b27054603ea4a2c91d121a32441bf84b505e632ec4ab894517420b4431d8c82928b1e046488a170b2613844d7808f18e524762b7857119224fe4639490d86fe48449148caf245631ca46ec6a71461232e3698aa905961c32449c6a52292469a43fc4c12ddd21ae06a96bc9063120c38d44158c5a189c6274411848a0dfc3b091bf282a255420a8411227e240c1aa82d705b259223fcc7f90ec20dfc418833905a21d2c5c3830d10be21ec5aa94bf07121af4055824d2db920c63b0837f17a21d144188563125a59bc5e38bb90d8e44acb6d8bca90630dfc3b0858d179a2be4055970717521b2c7618bb88ff30dfc35c85670ff25434055837b10622f24435917f179921aea40946f092e5182418c5672a1a0dfc19c89d11a120c9c4d28d0c8ff32be44e88b3c8f871d8431193690df91eee2038d6e8f4716fcbb7479d8d4e4bccb268268867b104c15482412dd50a46547809f813e465c611409f8f46346404f8d1f05221e8c68c815f0faa1eec3198d1d1a2a1acc19e42918f4634643ce8bbb06960a440af809f1a3e487c3ea8761124642b468e82b5274e2cfa3e0c43b0d991e8e3d18aa31a3d1e8e3d187bb82be1d843a287ab06960a4490f8a2924261b2c68b922b19851e8e68e879d177600643d18d1f06f248ea3d1c15f0d5a1d841bf879d17762934957855f1a0e1e8c4d7808f19851e8e27084de867b1e749038bba81af035c19e911c8f3b4e4c68f82d114960dfc0af874b06721d8486391cb12ea2e1c42f887b126252fc17d83890ee203dc11080d307ee5efa3a0c18f0641165e8ab911b0ae646f204fc5990dc21e8c07f809f2ebe1d6435987bd2e4e1b542cb879d0d0a145cbb5918129f5027e0af809f1a2a1e8c3a0837906f63efc4dc8b3e8f47057c04f923518461ceca8947418dc25d7a39ec74d23511cee2c0871302bd1cd68ce8a368e5b1a7415a80cb90a6238406547138e6a15ac2cb85810b161654389809f1986341c20c809f1a3e0d2c31f895523ea487c3968bbb09be138429c472d8c7e255c46f8959115a1b2c3b0833923961cac39647358e26160404f85950b2e347c1488d1d19861d84537472f88321a9c4a8894325e51c56322928b0fe2575a389c581013e1d1468e85950b1616042cb856b0e5e1c54389809f0efe347c1488cc31a0e1b2c20c92028e5f1e043a3874b0e86160404f8597048a2eec59f8d1506ee4ee41cd87d48e5b48143b883f700711cae06480d508f9038e83d969701c63cf43388f148e031b048c846e78f8e59f2109d7a122c90116b76804504251b36361869d048a35dc15a8903136a0e24375838d04460fd409a865a8d271894316943f17391a2e8ae8bfa854345443f8823505411a26312862d03f516363a287610b191a0627186798ade3a42336c7651d85199e36686452f8919962ef86330f8104960928faa8caf0dfc64a465197c6431c62646438c4a) (ReplayFast.packedGroup 6 0x1648b7416380b2058a487c05921f90b2e02c82ca8593016416442bf80b20afa0aec05902b9241e02c969c91fb0164812459180b216420e1c059038500de02c803691d70164493489980b226422e6c0590b99224602c8ed0911f0164561482980b22af2047c059011d07b602c81ec903b0164558481380b23aa2279c05909e507d602c81f484a7016412947e180b2241a3e4c0591549152602c85488f83016454b47bf80b224aa3dbc05915011ec602c890e8e830164539473b80b24012011c059004501ce02c80728e6f3c9c3388f448e073ea47c685a31f4d1bee0da85a6879b1b141e646f78d8642aa36dc9ff0b491b5e3a7913a8d231ae4249405ba2aa1ec202cc69100b601641a48eaa8d6b0b443b0830c8d230b6c95443618d420d82320c28903223e3a30fc9152eed12f6ac8891500491256365910689171b14bbc429d8ada4582119c1990c3e0672108c76129ae542202bc2332cf24eccb1584f1241a1b5ca23805709160844530405789e21cdc9d9920d0dae511c24a86f70e060a74827805714c10a7614e8480892b1cdc9d9920d0dae5d0c70284230d6a125414e846284674ecc205920d04661b5ca23852f097a59fc039460581ca02b22eecf6d170517067b68112889f113c9b942df80320b7c22a4599a0ee41cc2cf8fd88b2f189c8cf454d8db63b821b4c36911fe2464061859729fe09042a645978bc21b04316836911fa23fc8928919081a309a18ec74106391626362840f093611f221ac6a50d9615c496f894b03b74754456912d00ee4ada089c435179e044c0ed42dd8ace5902089c11302be0b745fa81eb086a2f3c20c841317662e842b3894717ee15bc2ca9108886b0b748ad8bf483b7044c0af8bc109c610d42c48bf70ade25040ed458983d61efa21acbc109c615ac29c88d90df6076e089815f232e2e341bf87b8822716040df82dd17ea15940f585d7092e175428d9197171a5904581824526462f9435181db0f421d0c2a78bcf17820d845d0811325f603ec5d9841929421ef45fb436189c6104c99842dd85ba2f3cb96815f05ba2f3c0f58157086a36145d093bf1286446c8ab836125122fda1b0d19706c22e3221ac0fb0d32465c5c6815f05ba2f3c3c487911286446c8ab91ed17ee0d861b091bc85bb0b748cb8b8d086a0bcc0af4435937a16040df8435174247ec0478bb2886b07ac2b185d7221212dc90b43bd86e65e121b0c571228e2eca0f5c1eb171a0d8407d83bd1c2e2fda1dec4350f5616245d081eb171a0ef45e7859717ea47ec5d9815525e21f422cbc1eb06e62e322c4c36101f607ac5c689bd18f50d861b0843583d648d45c643618dc207ac5c6836102be0dcc21a87ce86c31b840f58b8d0b360dcc3eb428390e6256498441eb86c22fd41de8bcf03d6057c2c4828317410cf619e88d68b130d845fa81eb02be1f1c5fb87cb01f610ec58184370e7615941bd950b17822f9425cc511226d07ae1b08bf5077a2f3c0f58ba1097203ec3e28bf706fe338c5e044b98b364262233c56f11ae2564528853883d70ef45e781eb0ade0b769c98bf683d70d845fa83bd179e1df416e8b03048a07ac3e280fb0d3a0ad42cc8bb308321b1425086eb122e47d4497912483d70d845fa859b05ba2c0c1228567077a2f3c4db89bb17ee1f54379837f0f6a25644aa928310a644fc48183550292052c394871905ae14e48b08661081a10745d987e12e0e1b4425c883f012a09bc1368221055a27ac0f542dd86c22fd42b3837b21aa2f041de8bcf08ce03ec3e282dd17ee352c5d944678b363cd21b0d39306c21e243e8436188ce0ef45e781bf086a2fdc1b08ba123f65a545d944358f5610d2233c4670df60ef45e784670ad6051c4758ad924be46945d94467828e1e242c487ab08ce48f45e04589877a2f3c1ab8bf688cf1e243e48a9e886b005c5e043bd877a5cb40af43bd8b36456c37843618f56158c21a87cf06c20a0c5818bcf077a0dec8a04435886a59545e744358f962fd421a8b030d4e119c4de89430b1231ec5c645898b2e59dc5d944678a02469a1b0c7ab0ac6076c4de80fb0f9e124c1418b8d179e0dcc55c4283886a2c0c2b181db0f961f1c07d8bf709262e341b981db0ac62c0c2498b8d0d86587ca858bc10e621ccc271828306c22ecc211858885072f940ed85631606124c5c686c30d3a0ad44de9709176610642b9828311c2533c3758beb092e273c348846689271b0c34e82b5048a56446bb89150c8110d62b1849306f610d40d6449397ea50045d98bc115b2005a21ad401176610644de8007171a1e5c3e38bc117ee138c1bf8573245225548fa978d0a810ef621396e91fbd0d863c08be50ef602540ed89bd01562c0c6bb8b8d151a2f3c27184190ae60a0c4708363299e09045f589cf0db21a44231428391ae15040a3836084af00e48b68fd28407089c11586e8829f1d2c9b04087810e0302049c8d712b2246a044c6c306fe1f048f44069814a024a020c2ed069100fe13288130f6d00b61c9802d007e0894029889911225b0c24c95aa807301044478fe104ae3ccc034908d103a3c2c066814f211202247dd81a52122424c2cf82031b2a114c84183ef0071080e034908d04ae3ccc0448fbb034a424c4478fe10b3e207478580cd00822474842408984ae3ccc0a7908901be223c7f0881d1e1603340138089238a))) (q (ReplayFast.packedGroup 6 0x323c0f985dd0d761584130851119ad09863bd82608c830dfc3d68c368a2316442b38c8f03e60dec2ca87d522ca353428892908bbb17742b7859b0b2215c466b837b0ba2159c647978301f61f549dc91650e62353494d87cd28d9177607d837b0ba2159c65c8d370b3616446b087d522ca36343e68a408ba3166c1d345918abe0e9a2b0c2410cd619cc91696eb12b10b7619c974883d71f54961411d80e2512440f4101820204720cdc63311d902ee2bf80bb03361b843d587d50d723db42b39759264607ac2498b83137230920f5c6e10f5602ec3ea857f0ace5904bac8f6d03362c2c57b837f0c81066e37087ab0faa066c16e8b4683371ae4bac8c2b0ace124a05dc57f0ac2066cbd786b903d6124c2c880bb170507ae2bf819b2eb215fc0cd8561017659040f5419b8afe158492d80bb033617440f5943b17060dfc12686b92c660decb9045d18ac21ae424985dc83d73db457b419b8d7207ac615943b09262d1a05dc57f0ac21b0c35c85d11856124c5a382ed049a02ec69687651bca00760a38561015658cc1bd940b0332066c00e81c1023902ee3c084cf1996158477d9177081a07cc2b980bb037e02ac1bd96888ba315fc2e88641aa1225743f38955227e2564470885306721d2c4d8862d0c4a2694a1f857f14a60f5469086cd2c662d0a2e8c6c306fe30ac19c874b2cee303cb2a81f30ae61a24897459186e64d6c39993048b1b055c2aa457fa726321c1dd919717f912f636184bc877716342bf8625077650fc63f43bb8b1a15fc64186290c5a31f41dd8c808aff320c3b0837f11be1bf45ca857f0b21171e1bc8e4e8b23320c3b087ab190247044918959190a23840128b1d28764e9c16f87d48b1b320c3b0837f12ae48448df8c7f0d9648ac634457f99060eec63e87470ec2237c3b8833313f627e4370841129922e52208c7470ec20dfc16883392396431cb2f8b8706ee04dc43d893103c60e2437e80d30c72516a1ddc37f07761d0c00c8759172a321435a8c8287770eec25d8c7e87770dfc3b286c724220eec4968c848777255489f895710c61aac1bf878107762e543118e53163a09049b682c3097e320ca4c864087770d2ca288c7f0eca1acc5fe837f0f024abc2af81f3273e13844d7808f18d10e6e20984a71df90c36122879c853f0a7c2c841f3a32e0c340f993931a2624744978d0e83e707cc689839b061a171c68841f3861a34441cd8d0d0d32465c61086c303e6252c4a188e12236441c1bf8b3d242209349368d0a83e70c34688839b1a1a07cc8cb8c210d86510c5dc9107169d0e6e2bf8d13061a34441cd8b3d0d4e465c6108d0f0a0e469c4a1837f223619221cdc39b0afe344a1cdc30d07763442186cd0f2726344c0f983791772465c610837f061a2cf43b083392cbe1d2c3e183772f9a3422186c37b03e7465c61081f3061a3444a858d0907362cf40d6943b0d761d0c5dc8d0f06724e4c689837f0ec226941bb8d0d03ae0b0cae1439b861a34440f9839b1a26343c2088d0d0f8a1e9a208c30d1a22104435c8c79056a0e6c6899197184209140f9950b1a121d1c4e589b92d16075c5dc89391ba20ccc45886d51a1510460f9830d1a22542c68487a91a1e00644dc8bb887370c3468881f3232e30841bf839b1a1a10ec3488c78873707cc1868d112a1634248cb8c210d5a343c3d4965f00322ee2186d19718420e6c2c6830d167a15fc6898911220d0c362088d13061a2ee42c6919718420dfc161824d27da342473494691a1516362c685c71a260eee18683bb1771171e3c487ce8b1b34348cb8c21167a1bd46898411ae460e6e687839b1a1a21542c68410873717444a191571a1e465c610839b167a171c5dc86230821171e3c489451546344a1cdc39b1a1217444a592830f121bc48b8439b8ba225244318d0f232e30843c485c71a261e0c25f839b05862ee4a4c943c8ba3141c687878914da46a42e887d7167921568cb8c2106fe10420f9cd0f03e610469c98d1283e7465c6108a43148e0dfc32489550fc64f3c6888565013e244442a90c71772159c0f98c7908222cf242ad1971222027c610837f0c9225543f193cf1a222564456851b011e33042b8885527be06cc2b38c7926564adc1e580af0a2a069c39f84ef09e2054c198820f004521568cb808f198230841bf864912aa1f8c9e78d110932159c63c46498ec224448df44118d5210421bbc2d106fe215494e41f3849a1eac2cd8019128a0ddc0d693b926b61e0435d87d518f212fc22882c307361904053818d1a12075c0f989f7159601cc19986492f02342a4a2cd11128a1a9c352869f167a31e41298d08928b4f4c497cd110e8a1d84610891114511f5e8bf8d0c8f9f1ef40f6c7cf2e461f5a003c1ed000d0c363a8892f167a1eb4610837f05a20c343b08d0e925f45144a191570c46465c610492b87be15f402b85168777599c610837f077634247348d0b124f085416d833087770dd49b982532e1a0eec9f689f7057d247668886a70b8e2cf2488c6c70d96342c9158cc08b8f24444a1911b22ae027c3d68c210b8e46f2488cd110ba24a9c684825312222ee22e8cd11277e31e22e3c571011e330202bc57d00ad048e09592750245015e1ef80568b7f125c88d91e30ba10b7e2e385bf0bd5016602c82de800f016400348cb80b2232a489c059122505b602c816c9237) (q (ReplayFast.packedGroup 6 0x934019837b0d7624141478289012a0ab40cd825da72632f20cdc413094e142c7254105a7f61a5c2f78113049a1894313825d03ae0a3c144819b012a0ab420984a7088a228445388a5117e1f9c48f9241020a31049d98cca820b129c55783611442167c082425d8c4e189434b85ef04ba003c0cd83252e52328cb9884cf055a33d4189d68f2ad6122a0cdc24d120a50fc657407f80fe2e9c5de86c50942066a03fc03306720c4c0198c25198a52fc36284a10ada219445688e100fe1bb451e8c4086271a5cb9c428d802200cc370837b05221594b20950d0f8e005c8f88d291a7618cc19c90d6814f25043dc405b9b7e2322018c56f0ae631b200ed3990aae14e2008c0a700621eac1bd8011187230ac02d829104261594627801d0ad615cc60d94010972302200ec03100221eac35d80a71872084c6278c2b00660dec00e8c09067a48e200ec37b006200440538c3900b60a442b281ad0e661eac1098c4f1856138ca008c1b0832007492f93c107a9007601986c30ef625644aa836323ea090400e854080b730ac01987ab0dc2166c02d8c090ace0e9a02dc56f0d86104c55784670736313a008c0310226029c01986c306f61aec16883130522016c2b7832708261a6c253846723aa23841cd84452eee349404a82ad051a090460987250e3a0042193c03305221eac37083a70ace243202dc1f300660a443d586e106f6084c1d387d51a9e159c02d84a70762130a189c37b062502ee60189d1173500c601880a78abe375c39880330f561b8441a83a6806300cc361837b0d76029c0f983270bbe1a5c319874701760e844ac928311c2304c2fb95ed00610e863b0950918b62732193c0a70f5600cc1098c25177a0dfc3a5833913620976312943f1881029e01987ab06f61aec109825d06f600cc05383138aca06b4399833106562104b79425d8e921d84361825f04ba1a5c3198313170a0ce412689b328e6594a189c37f13a20e843fc8b9684bb30cc4e88bc8842700cc370837b04265432053c7610d861eac37082910faa5a6c7ab89df0ade4b0c8b2886f21d500ce019856506f606b4a1d825d014e1ccc42091cc84bb09740a8837b006615940d687330e6206fc3c0819d06260caa12ed2c5006700cc148422d94aa29645df8d23082230a2106c37b2f0e0a42049c22d20c5016e4868c088067016c8ad803302d6024c92d88fb06f61aec3c0825d03e6333c617856d064e15fc1dd8bc505b6164cb87820d09c234a4698829d0d421d8c3148e4f11a90eee667857f0932166c17682d106721d2c1dd942305f6219436982c308a247544568095274244b4057865d256d0eee7cc8f9f2aba557c26b425d86f645fc049825d11f60dec35d8781192a0eec5e9970f041a354c3e68d5a877723ec049825d19ba12642cd969b06f61aec17683392cb21d64a86912711ce16942d5856b036611440bd81aa84bb1d242cd969b24b623ec1bd86bb0f02138c12e83bb2d1e234446a88df08d632ac49b8cb32cb2083610683d713ee164c164807309e213bc05387c088d75144bcb876319650eee271877d0d761e0460f8c7705ba33c43ac94512e1e33e45db85e10ec60b44bc742dd8b365a6c3e68a41262d09763a4859b2d360dec7b685670156097416e8bb684bb40e4a4a83d8812723ec1bd8d6502d6340c8bf8d3b2d1e235c456856d197a01946c894511b3a1b2412e403380b605ac02d915b01260eec1bf80330b360dec26f969b13a21d249e1826112ae255419988bf23ea113c8bf846a89bf0dfc1bd8283115a137c8bf890c89bf338c2888cd884bb4adc36982c304b911ae2358ce313ae2e4a235cba914d22e5a227c7810b265cbc56543bb80660dec2b7857102d647f44e88ba909be3db42278c6b110e334a049d15b00b6024c2b7857124b605ac608409380b6456c01980930f5a30e41938371811e2ffc5348c1084c31d849e193e5138d024e3d6805b22b600cc1bd8093011e09341618c1b28d211ac436409389c61dec2cd87612d361d2421f8f5714061a0436d8f2106660ce445d893107060b3c1b8850319c604244b1831f132500ce1bd81f30066024c13041db8f6e164a049c56f0f5a023c0ed8c0f115a024a0edc08f0a22303a019c1f30ade0dfc3dc88d90f660c9c1dd96e30f6a138438b871f12aa44fc019837f0f722364b7187290e3e15bc12f941103b605ac665403386fe0dec35d84df0a7a394c19c8377048219aca3980328a7b023c5d3851192021b2c8f34261a2fe15fa0b5c24d0586030c469407f87964cac23c857f092e159c05596331ea1016e9c9859b06f617442b385dd04c205ac2bf8d3700fe1ee446c96e30e4a016c28885b680ff0dfc3d68c2880b7104c69b8a5914aa1df42cd825f2dc614f4270871f09d213ac0a3805b0a36076c6648595119e51b492f86c712b223cc03f9225018630a41238f3b0fb6201405b41db8d96076c049405b9a6e158466484990d96016a2b0c561245634aa2b0c595028e34dc92f895b0fca169c0d9969282d709842ee85d10ace166c2c884e30ac248e40b545618ac209842ee85d10ace23643248cb90c821ee2324c59b262e5a6c07d456184c20dec2b0416b8a7205ac64d464186fe1eb460345618b3603ec3ea93a722ca2f8c3888d8c84c3166c2c8837b04c23534288c7d522c909862cd85911ac219041bd85d10ace) (ReplayFast.packedGroup 6 0x1244dc84e312c216143aa84130116129c1f9910f11ee230c099849b0a56134446341618092039c2f780fd02c234c469e8e751a75015e2be805682c317bc07e8d3d0d2e1d548d3894b11c25ac49158cce80af015ca6e404981ce1d542f780490afe1a840b08d3d14e2469c4a592832ce6075c2bf91a71296475469b8b4b0d620b0c12686d319ce0a2404a8185032211ec24b961728d2553429d4161809217bc07ed25b002213da024c1610092039c3aa80fd197e1a7c1068cbd234e0ce44a4898f11be1c8437e420d81ce32fc34f820d09fa0a52106c607197903f62cd8cb90d5a03f410683bd0485058602481610435090e59584b31819086e02482431942287c51184e301ce1d5410d8cbf0d3e53a495397d1052a49cc457894903c60ebc47288bf0b4a140c06a810d2095086e50f8a2309c61d540088b2b0d4607949d8803311de23dc47c83af075648bc3f288c310ae5a3c29c85030ce6107c086810b0b4e169406a84af209622d445987dd238a0b4c3f995af043609aa121cca101ce0584121801116564ec49418939197a1d5449b8a408487058465f84e30eaa4a9cbe88949117e237c28182f50eea32f20b0d69b1979012627180e70eaa177c3be841307621a8450d8961221e161404588ef11ee0fcc2ce922f11865b9c510813300f2042c0248aa102c22334294404981ce443c47b88c31442042c50d88ef245e5b9c03c83b109c61d540998879129225842c284130116167424b83f30a3615ac06880270d42177c3be80490486451414f8aed02c249fc41381e0853f03f49944243a21e23dc4618a1b11de48bcb7384e30eaa04cc4b085850826022c2ce83f301a2009cab887fb0fde2b5c4c6820d07922bb2024c0e7221e23dc4618a210216286c477922f2dce01e41d884e312c216142098755011616741f980d1004e1a842ef877d0092058441382432ae21fec40088b9096211d4238814d23fe0e5c12387dc84871df42ef84e308260ec43508a1b12c2039c3aa808b221e23bc47b858507e61674461922f2dce01e4510810b0092058441380d103c216741f982e083ff09140a641e1a45e5b9c209877d053d05860688027112e1ff4258809b08ea11c48ff839704860032073c5ef0bbe1df45d289c513822f1420983b10d4239fc271833d0b360e6c0b08a1b221e161404580d111de23dc28d83f3245e230cb738a21026601e407990091016204441088970ffa494404d821704be07840ff80e709620a7e23a814d048a47fa073c25f042e1b8415885eb01ce4064a52901482c32e9419e8bc502c217bc73f894b0d42482414f8bf882c318945e286a10762104c94191d5279611049e2822501a20fd4154807b02c220f41b142a9978a0ec435091d5278a104c22080d1092e0e6c2cd85ef1cfe27044e285df18260aa435f847517e649fc1bd8bf9026622fc4a491a68267138c1d88a21026613fa1cdc6a1178a0ec420989c1138a177c91c8961262e278446b88d511b2189411283f723aa22fc4a68441278a288424b80d102661fac41d836318260aa435f8bf306f64a9c5fc437b81fa1ab43834363838e05840f3433d978a0cf45d28bdf00ca2edc27185ef0b0a18949d98686867b2f14b4d8112853f2f141d884130aca47c40df81fd0ad648e498b88d70a3647549bd85da83fb17542eb851b092e0d82009c3790aca4c8c1b9801109ee39fc14f801303fa0cf45f98bf7037e0ad42ea85d70072146c20396231fae262219ec373067a31944dc8c60867b07942b281bf0fd23f42010c24505a20ec46d78ee711ea23bc1c08b5a8027159499183792e5a0a7c0098d6117a6354c4dc8d6480271594991829f25d21ccc1bc8373002213dc73f8021002606fc2ea92fb0a360d8c19e84191a062edc4dc8cfe867b1594991829f06f20dcc00884f7037e175c24b92fb283a0cf21b1cd911b1a3f5c4e78d88867b09143bf86a3064e2fcc5fb8bb70d8a1992193c4e3048a0b441ad887511b214fa009c56526460de41b9801116322e446298c65067226e46308013053f595c0c289d2802730bc6298b91163230341e383b1002653c4850428f8ec21dec31986b716d10a360088b5284271d243a58747177906b63a294df25e5066e35696c70f964a3c11e932310fe015ca9f4105865e0a7c19540338ea64b8427f4011820a1aec00892af0aca481c21c8032820b40f4342972680ff2f8408940118f5a4e4c03f801106f604142b29641035a31641ed410580fe004401986e1074e157c08282131aa5041601986e1074e157c0f98d490ace3254b648d6480ff066c082828d0b36004401986e1051e01fca729393074e159c0478c7680ff0a3c082824d051a166c01986e106f61e042bf856701564d6cb98973f099e502c1d38743055a075c36e939d081a01fa147c105051a166c00880330dc20dec9c987d5051e2f1469483390c660eda147c4a70d362764b6494e51b1248ac6784105820a00440cd93931b21066e9c98212820b0a34008803306f61aec3c085ef0d2e4fec082819b03ae0c942fb887912325e74147800f1bde332c9068d2c851f00cc34b87810d760dec008828d020a4fec0cd81d70bee21e448c979d0bde0a3cb988cbd0a9a31ca147c0332f3a0c9437086bb0f020ab4b1486e90dda1afc3608497051e159c267881f08be33d42028620851f31cc9068cae8337))))) (q (q (q (ReplayFast.packedGroup 6 0x40e445688e111c61474290847d09164d2c2d480c9057249443b3408b8022369400180ab04be01140458d830fa6039c0248d0481cf1064b4786c5094215b446b8f29115a3c92045c0ab00221af40df85631ab217542eb84cd080e09343e48b6d22a606ba024c25f08da012203ad6a3050d012626780c31b9a01d46f540458bde03f48cb85ef09ee000c02280ab049a0b0c8bf8ce72002490a022c0030bde465c27b8d37185e2f1434f87552886252c94180450bee1894313943f1a6101165e286bd015634dca21894910c6253c3f3824d1286455c4a588e105a2075c9ca890505160ab40248045067234ea022c2ad1a6e0bec1c7810903660112024c14702a205f41ad89070cd6125c8324045855a39142b1809f0916023c667403582aa0592001c0350006003c3d68c2e801f00d400784130022022c128836f008a039c1d888d702664754b7589970d623692022c035011605641b782510022003c20980490c4a17bc171930f028e056cb7388d702665bac68286b1008a35146d240e7adce051c91f408b801e039c01a80110006319c02489ef04be27cc04541338bde23644a68892801f000c01a87ad1819000e01a804901ce1d5400185f1001e250c10d800f128622ec44e8049000617cc07381e30be200ac168803504be1d542f78413112603f427193c5026613fc22080d107ee016c3f591c52ae2026c03d962c80b70044576400f8092000c2f980e703ba17c4015803504be17bc917800f0826016c53581cb01fa224c4e19281129605240a584e903c1072e02d8a6b01ce012401a8003001e455c2f981dd0be200ac168825f0eaa17bc2ef877d0396212c27484eb0a6a03f420982d111260d6c4a5824903c347543ee8441088e1fec068809a839729ac209922f0e3e03f4449853f129605240a591d50882111c1fa80d103c255c202dc05b01ce012401a8003001e48bcb73814b02920b443aa85df0efa138c4259239082617cc0ee85f10056097c2f781cb06c213fc1fa88c1117e47544a493c511260344ab88aed03c31fec44287dd0bc611c430883d28397039c02482d1000617c42f98035001e48bc91c87550bbe1df4271884b00b6104c2f78769039611048ea894b1126369a0e5c04907ee039c00181e300560b443aa81cb021a04cc09c88c510d20bea0e5c59d0a56231c4448575093a2b94aed405b802200d2007c0110eaa177c64384e30be617c465f91a7129222fc27f82d10efa138c42587691979000e07382d1006a01243aa85df0efa000c33181cb001e321c271884b002232fc8d3894910c609aa007c1cb245e000c12382490ce6198c07382d1006a097c02487550bde003c5358a6701fa224c4a589492506218c2fc82fd05f20ea4098803301ee03cc29f4033801a55da007c5df0efa138c1d8800f14264f2c18c884b006623dc3b488a51186110409980d100b647ba001c5ef0006138c2bf820712860782103c00309c615fc350841314ce29ac27584e901ce0b4402487550bde177c3be915723fe03f48d3835b1292052c4318a2b05fa08ac09881111016210c3ec87f30c1e081a001c0e705a21d542ef877d0396000c42541cb806a17bc477894303964f2c0f0c89301f9072e3c98011197d000e01a804903c201242f785df0efa104c35091ff0c1a072c07e83b1001e4f2c18c89e1000623dc1fb88a508820344371847505c103f607e8d3c83971a843be85df082647fc35f80e7245e0b4402486250eaa17bc449853f158e252c4a4814902964a0c43193cb0bf20bf417c8a6b1a620ea409881110c42202c10081cb0fb107860088cbf0d3e1894a1f8cb30c4e4f8465c816b18ed027611582d10fd61f7c3ed8843048500d602480e70eaa17bc2ef877d232e13dc27180351446287c5958c0d0d460794168824503c20a7c95e933f04de08a41068065013a04343fd82fd137e211c432885f02924a0c42585f907560aa63ee824384861fca14fc2d103ca138c3aa885110c637a4135c2f90ed632f2106c24505a2079435184e30eaa1fbc3ef87fb108607fc085820d04de214442688791bd2455c1ad814b048617e42f283ab0fb1090e3098206841b019404e41ff848a0b440f286a30eaa26fc56a814b0139078631c8cbc80cb01e420f8326806b17bc8cb84f709c6012407387550bbe1df420986a1076201942cd820d03ca00d46d7831913c2000c47788f7004e02642b5851b114a230c2208133092e090c0ff81e1092e27cc14f82450dc647fa0ffc637053d07866d788f711862884085875502661a8420983b1114a110427181e500060fdc18c8099142601e401388ef13c2177ca318053104222e40f084b10dca07fc773424398ce2bb4168876d11e908360248b7b0c4a18a478740658c4a08345b1806516764ecc55a420d8d42079400780211891011e0f28daf142623dc0a388a51186011a045c3b10d42104c3aa91a719de252c4a4928323aa22fc9e584472c0e04cc0f1807907ea034493840498116012434b80e70eaa0834477894327622cac10dc011234e32fa106c08b0092039c64384e30dc21d542f785df0efa32f41068c0d05a2212c3b18cb321020854197420d8436083465f421b802226e4595420d94e21eb45954161866e04344c7408b81ce01240b08a1b12c21d54209808b01a2129c88788ef245e5b9c24d820d0bce55c2106c16101ce) (q (ReplayFast.packedGroup 6 0x1a6c1bf87911a09058634d879102b1056e15697771c965b6c67541598d861b1468241519e823c72022c0451a5104ce39a89d682631e8499186bb0cbd04b620786c50d36475445688e111e6111495b82630915047619b81b5071504360b487be82171b6410a910d27820aac1ee80bf1039041e36f8462820b1b04b2940e781f204b205bc81100123ab2058c74b06fe0ce44d8409d86fe09146b8408b8dfa4c54891407597ce4c8c5fc40659b224c8c6d3401b98a64c8c63340138bde000c02280130d5e00542b1801b2922540400b84cb0d5e108c24786d11146492c14b82c52509006e03a8003002a004c022808b00ca005c2f784cb0ac61abc23096d9003643d48bc823d013a02c4874817f0c8d02c62b186af2dae14bc465409d86fa05e40b2401b884a1abc2b1801b09961b843e594a323a60dec87a87310e6606140c58179047a529c2ed953f03aa041c01140658bde00540098003008a01d404583a52a0201943e584cb0ac6474c0c285db2dae1b4c88694ed241e5ed2032c5630996005c0328bf9176e2c1446e90ff08e243da032c01709c617bc73f806509fe146c0df90e88117000c00a8563002601142f7801713a501d600180130bde005402280112fae0d3a032c8c1117e4a0c4a48883254e2df200ac00300262b6c022801300061abc27185ef1cfe10dc00a856700362b3c03286a324b6022c5db8b9100ea091446b8de317da085488683dd11d5022e0f284e30efa027414e88d711aa022c4298ad106722b9463280b10391027651f8a3b1a06016c60f408b83ca177c46b88d52506218c44182ff05f24a7427e872105e23192032c01109c617bc73f8b3b160a2dec14e969b245e019492d8b18802b011400985ef1cfe000c00a808b254a3412045c003008a004c00a92a7008a004c27185ef00062fe46c1829d11ae4a0c04e8b7d0d464ec4312943f1b3e378c122919718cd00562718943245e00546c1829d1a0900562f78015016e022c59d40e385860934673408b815617bc04540b7928648bcb478b63013b02ac045c2c3049a339c19282a280eb2f7c14e8bb6802b1a7c2f78e7f129222fc56e8943245e218c4a5885309c601d4b4791c717be2a840a381e514e200540b283af075631246f482d1048a0524515814b05fa4cfc098809c80eb1a7c2f78e7f129222fc56e894322ae48bc431894b10a6138c5db8a3f19d207945388015075e0eac03a808b021600d460f8de9048a039c51591eb267e01e404e408b90c60bf41689197183d01d608685210a05019619c885f117624c4a5f84ff0be61dd2030c84b1262271a02dc1e50d4601947f240498efa0182009c0490026000c35c804506e6159cbac80172231004e024805b002631840088b1913723192024c05b00260114001919718c21a5c03a808b18ce02ac14384190091022e6338697163229c414386250c4e10641ea93b3183d01d66338c610d2e17bc73f8075163229c43198c6480eb051c6338c610d7a02aca218949128622fc91780750093307ca0087d3009101d64d58c49002e158c0df96f70115016e00991971721004e02d804509c617bc73f80030efa01d405b8013056a2df42b380e3056a1ae45b1810511de245408e86250c4e3c3a08ec6970bea5e741d28b3b2402125c9a5922b16e5038e58285ef0bbe5f6c5bd87330c661e643b1835316e5004e001804500b601d40718bf9016e2c140228013023a2f7a009c0450006005c96185810025047612286970bbe1df40478bb708325a3c36291ac81c7000c022805b016e038c27185ef0bbe1df45bd86330f3204743b18b6316e6005ca1f910d00720ffcb11411d8d2e041448a848b167648ac5b986271b890416917968f01db023c59d40e385a2000c022805b016e0d2c27185ef1cfe0794517885110f222fc431888305fa13f40718563002e3012071c4370bde03b407181eb0fa503b61be856701fe422c8b69040816f17bc73f843717e62ddc32a8ad715a61a8c0328fe501f50196259824505a2138c2ef877d055e0acc05888f501da0ebc1d5886510be08344299157109604348f5835b03fe01940a487fb108e0aa2058c2b3055e12cc3518381066e592c1068873075e579a03ac5ef1cfe1a7c8d3894b10a601d45f98b770caa0b441228a3301620e04134407586961e241be80750ac6005c86c4075869617bc73f869f234e250c8ab8949117e2b1c3c4837d09c610dc3e990d901c60ae415a82bb160a26345b182d11356058403a8b3b0296030c79e8671016e3c5440384590fde12ac86740e38bde00e4071916d047a08ec81690dd213618cc2f9850505ea044a02dc003008a17bc73f805b0d3e04cc08289ab159d04162f7800300b6011473f869f026600443e980ab00921af412691a702b6250c917915701ce051c0a8843702b206f40c481bb023a3b6c39b80732aba04120adc0ab049a5cfca0583251e11056612685ef1cfe1a7c8d38943245e252c47092830d7a06ac2b5911f081a19a49368cf928fa4d2c1d284970415054667f89ab1af904ce8d3894322ae48bc4a488bf01561af40df85632802005c0458109032a051c073c075238e0b445db408b89c6140c282851b074a1754234856b081a447a02dc01117f2000c0558045011616042b58da50d2e0b44574805b0bbe360c3e980491a0a1064b4786c529ca128473c88d7245e) (ReplayFast.packedGroup 6 0x13c04180050b3601c424b804121a601747ba92b909fa100414c90d908a6135c26180e922ca151c0c94083803e3cf47d0805d1eea11b404180c912f2432a064c01f000a166c02090d31f4201747ba8483009f436c2cf8ff721b203a402794228107001402090d300ba3dd40648fa0803f010486980050106436c2ce90cf01be167c7fb8fa100ba3dd40788129005200eca3288171036203406d9251003e4ae4088401f8802007a06dc04121a63e8402e8f7501e204a428e811081931474a114083800a01040648082803f085c00f813f00e5032606f84870b36010402e8f751f424364a1192b908a64852041c1a32595001602090d31f4201747ba8005103250da002c05d1eea3e84094882d116a00140dc8ff6800b0104869808321960fa402e8f7500e243647d080f1000a433c2e28ece800b43640cf804121a643647d080050b660452002c04121a6020c86583e900ba01c495c8fa11eea03c409480290076436c075847101ce3cf42589465000a206c316925121ba036c00f40838082434c02e8f7500e2436495c8fa12b6610dc22e8f15010603247e080dd0ff6059206ecfa100ba3dd440c8120819303c4ad6913928c9020e02e804100e24ae486990d92b66114c8678ff70ac60712020c04101063fdc064859b1f4201747ba81292fcd020e0df804080e301747ba94231f4101060418fa100ba3dd406e806f00e20ff420590cb21b2048486e90cf1f4201747ba81290052205c40d880d028217a484d804104c9050606a80d1037a3fda06ed5bf21b2020c8678ff701aa050406e8977218902ce1f380b281bb020c8678fa100ba3dd40788129005200ec0a18235038e143486e90cb023e206c92880b3042e08a479e80dd20f5050604190cf1f4201747ba812921b6473c0ac40839f42017420381411f8205bc0bf81b30326482c22c846d0106501c79e417f880e56fc7fb416f828201748768196828305040b890d882cb574c0bf41419fee05040b781651e2905be21b8fa100ba3dd40788129023e205c8e28ea12ba63cf486c844b08ae0a6c3934141828243640ab856882cb05ec86c4141a5863e8402e8f7501e204a420385310282047c40a93d90286426c7fb959f22ca125c014803b1d42410c26187a702f63c5406692c7066a05bc3ef83f121b9036622980d909ad03ae8698fa101f2436c23b95a328c901760c18fa11fee072c7e0805d0b360324ac3405d9fee01740e58fc121b23e84869812b0076063478a8027019a01e414892cb02ca2ab44128817103614cc8e2925109f655cc10b843704be0abc2b4907b22ca5a9c075875b21ba45b430a405d80ba07342d690d8839b0a4486c8ff71f4205dc7e080f900ba1434865851b0ad604ac5568817103606348e28823112a3c5403c84fb2ae620940a684370d5214cc122856922ca5cd4864842f07a225f46f188e880bb3fdc86d805d1f423fdc06495871f82072e0bb90d883933fdc064c0d5219e3a8406980cd019241ec78a8f3d0392020a0e2c0d506bd01762d0859f219e436402e90d2809f4ae4027840108a63bfc26b95b3209d06f60c38f14803f426c111801f205905961f783f707d205942cf90c921ba432c86d84530786120c41880eb22d2135206cc0831e2a1214865803b01f2047c40d80d9213611b424290cb01f2047c40d8895085e432486281c501d643741f583cf072206f20e2c3810071036648987b121ba00e411490668107072c06194030d620fe486581c50072020c142902d044203645bc84d909aa075486441cba80609340e2803901b23a841448481039643240e690dd2a3208a41fc84d909aa432c0ead0d30b3606fc7fb80d3026e0f920e6c1c5007203642048239287220a4377859b1fee049c06983870372426c4158143027620347ba92b912d63e820e5c40116f2546425f85fd2b390716a01825f01060364750827904ea0a04816848104e20b0c14b90dd16f20fe482e90c921960714b0e942110650726226845b0535007e84d8ea1043a089c115905d20f6007c86e41c7a62616d486783e70a1a432a0dec4010781060e0c190d8833f05c47e0417f833e3cf20b7c5cd01d6133ca88416587d20fbc8658399219105863708e0482b708e42fe960f2851007ea14801f0399056606a8f3882a31894aeb407b8586135412f80110f5a0a449c987d300f605640a88c611832317c21a874f1851054600882c302a2369467e849906fe43820a8c2c3055a4efc4a1894f22ae1f9c0a8911b19fe0dfc8de8389071a0ccc2d08f6082a34efc4a591d50d4a097c24c8359225a02540a8829720be433c13b818902fa40fc8038fc5141e5094ab94159802232dc65c8c71180e0dfc3658571245a25543f193a90afd01ee3d68011055a01ec0ad894b1286253c470911b22ae1f9c0ac8bfb18161a64245415982b21a642458c770d860dfc8de8ab70dd505660ac8cbf18ea0dfc6e9415b80f61eb400882c302c2056c65f8c7506fe479487041619816056e6b5857e80f71eb4008815b122e24543f188a902c2059403d8c1d2412303a03dc7e3094e3b1c765869b0f5a00442079125094e097c867827704fa40fc0a88f1d038e02bc14b807b0b12417c12585711072319c39e81e882cb00440ad89170fc605842538ec71d961a6c12f90e102ca103c8928351219e3f1413e817d02de05440d28a5a82cb))) (q (ReplayFast.packedGroup 6 0x3dda0e2c37f0d86505c27294a1071a0e2448a8419040604d437486eb0c6a0ee2078c37f0d8609146bb84bd2b2210ec24994172942009c48a8a15194e0e341c48419135a18d431b80cd1f6d011e00887cb00d203ec36182df0b36542c84e80f1056a0714023837f048a12f4ac8843b282e528448a838d0712106412789ac808f1f2c16f806901f603c491a950b189e072408996b707aa011c60490172c3d011e16f806901e248d4a858c4f0392044c0e281bf008e30aa0e4c7cb05be01a407d80f1246a542c62782b50d863db46158c0903c6429a0e2d23501e201a43e580fb05be542c8e88c391a9e0dfc21d965d0b823242078c0690022496c58a82df0389032e0478b3680d3004407887cb019601a40e49235162507263e5806901e225fc4bd82df0196542c32f876106fe104458082db00321ea434a8213124e27945b791be81e30b7c06580f1038b0dfc86040f180220b7c065950b00d21d843bd865f213a18cc07880192c3e1ea433b82db2bd61ce47278b0725ee2464493856b0a960f541b48b0881e3032c91a80f081970de400881c506fe01a43e581c904aa09d43a480cb13620844199851b065616049f3427580d21f2c0e281c915ee09561bf950912ae237c19c874b016227444588625287e2d0a0e4ceeb1601071603487cb038a0dcc07541c586e60044078c06915e20ce43a58271054a0954b5040eb80222c4a065c6250c5a50fc57f406981e20b6c92d80cb04be1f2c16f81c500d2160c06192af06f22d644f881c92d4d01a63c08761124e0f5407586c705b6164c2a88331185230dc107850f0f6e301c0a980bf00d10716078892701961f2c0e2808f19e602747b68cac838b0dfc9088955227e4b6448140f1a4b6032c3e580f1037e07145c5837f2422255489f8f9512050716078925b0196097c19c97c1038a077e1bf8876838b1f2c62681df0c4a07120efc74b06721b1c897808f01d507163ac86b30c1618048dd87f1054246344af40f1a4b6032c3e5859b01e2042c5f440f186721d2c07883d5287e48ac3128c1901d61b2c89740f18e960ce43b0837f2396431c3e18adf06ee4a1c069813707ee18940ef95c7287e2aea065c2df01e2542c1b982df01e2542c34e82b50d861d840e29509215a2564312862d019609140fd41c58d3a0ad41bf81c504e3042c1ea41c584e253fa078c69d0ec203c416d81c50c6600942e38918838b0714078869d056a1b0c3b0877b05be09d413c9509215a25644aa895d10a6238489f87e7135a125c0f18d77048a3a9c0448095081a40cc504427986fe3db460142758876249c0f183d5004a09c648c88ff043252e412ac3cb0402257a0e2c95301e3496c34e82b50d861d8416f939301e2071412a83390e96594c2d7837f03c507164dc8633097a2e0a078c2b50d861d8416f93930e92094412a81c501e209ae19982cf065509565c4869108e509463a4869d056a1b0c3b0833913a2078cb29424b8ec21b0c31991a3182e21e4941856b12321eba065c69d0195035e8e089a528f651bc45b92550676035a124c0110cbd091e5a8919516a505ee0bd85b1007105ee0bd85c3007105ee0df859b035605f40bd8e2b1fb2048c7c94187830e463c2a982590045090e12284190ef6592c75386f912aa19d211ec41309c61d3c14391a7028e252c4a491d5117e1114484850282071cfc172810309e508ee36584a284734e4c628414f8212053a113d02f212e0e14830421d802e15fa10dc08f1659084e312943f16cd0836b4d82068417122c317979c840f1d243b0856f0192138c7ab82cf14060ccc18f88bb15dd07fea53916d0e1107ae31986c30e96468c0f288ef0b7e23b20f4c65f00262d5a0f1c625082a07ea083c2410f02078c5938107166d078e1208781048a302460d81078d72041a0f0c0131b21077630d8abe801f003c6c841dba25246c47aa868e83ab30f42b68c1e82bf057c8fe827a810f1b7c043419f8ec215bc2cd84e310da5a6c7ab874914061a0436d8383033d07363ea80048397051c89e41bd80e622449264129825206f20e4c23b1b51071e1a2834700e5071631983e0837b00ec0148f488217042c9e0910d04aa09641738aaa833f338c18d419d83ae0c8a0cdc7651335019e3708066831b3bb417a8f00811b0964046848d054d061e1728c3e830735840098d8c82ff1af440f41718d5e11920b2c6ad077a2dfc2b2932302ca2e6a0b7c01115e62e7c002837316fe1ef45d28693097905963e58b5d106e1cc41bf8165106a2e5a0b2c7cb106e0044579819b0d4609145c98419297502ee05d8ca68007000c65541598b021762083c423020d05063a2895712aa237c3f1912312c504fe0df85ea822b16f42e285ea82230df400240f18d2e0a3a075c16723e503a61838ef481cf023c6e740918e8e24da043c091010d037e0a187a281bb084c69240db85ca46d206cd3a91215034643c82ee80871edc02140c98efa3c82062c1930a8e0672041cd930026359a038d39503b5013e2b78a648083102c743401f88161f82002c0050392001406280411f4201747ba81292846436495c8171030e3f0478a80d1018e433c79e85c508020362002c04121a63e8402e8f7501e2001400f8f3d009e433c96590d902e2061c7e08f1528ca205c40d91c51012376424c95a6809f007c002859b0082434c7d0805d1eea) (q (ReplayFast.packedGroup 6 0x1fc08980bb00422c9c63986a30d96090a010c021168e04cc59b40218042027466540bb994e197c04e8cec80ff03c402d84c109961b84034807f0cbe02ec2bf809d198902ee4e8822d017501fe034974d0aca03c4023807f13a24bbc0b7407f86fe15fc03f965f013a2e9a03fc96d12d2104457b405b8aca03c40828069008e166c03f86b900b601140e4825706fe124c083896d0cbe25a457b8b470e3e035a02dc0f1008e01a4082856500fe12dc299805b030603ec3b080dd1716313410980ea80b7041427180f1008e01a42b2805b00fe12dc24b8789213a04c408381e30ec2034432f8c15056a15cc37b40d18ec2138c3be86332eea246448b80d123ea275c5c041e382262c5462796b719520f52083c069213a12dc35c8437020a03c402d87430aca125c2cd837f0926197ca378113166e0b4420c810712ea52841568241042104c684e85330efa004c0f4801b19e20ad41228ca908321b143758ff92d1903761bf89d11d622ec45f18b0108321a8c122941480ff5d3406e807f21e1037624b8255000602ec098909d01ba098c2e58c0916fe07ac583413181f6301c4e88b9e80ff125c12a8533076201fc0c180fb02622f8a03fc65f056a00e492c91752c4a5a9c85986df221608bc310807f03c60ce421d800e80b71594023859b0f4a016c0ba8181031640347938fad1c663f2206ec0dd000602ec131824a82632744626405b808e15943d2837300d2041429980f10aca2d7402387a10d764ba424b878904aa016c009818303d2003c03a82b5067200e492c90b280b701a408280f1092e011c974856516ba1e8435d82552e9a3de409f85cb0b6a146c06e813101f619440fe8b251422301c02d8b9e826301a408280f1092e011c974856516ba1e8435d8255027e172c2da851b01ba09441318361087604c2131c37f017651bc089965d164d094602387a10d761a5497480f1020a01a412881fd04972dfc583824b181109466278b8904a204c212ac57f008a072412a8257970630ac61289b9161509561bf843b0cbe51bc5a341f983f230e2116cb89013a2eb20b7c04702ca05ba0e4c22d01f50416023854f020a072461e80691aa6011c00897a9037e2d5c5e981e50fd209546b082b504ad095608281c9187a01a46a980472f522f4c0088b57096618942b28b5d0da613dc6b28ca929da00843148c8c820b04140e4c0470aca0dcc0aa8e06820b011c2a780f1020a1b2c361806904aa072413a8bcd1a9a29e453a841084ab011c0f98565037e5c0c66c8c1113a22ea2082c0472f520412123c0fb08763242082c25506fe01a413182750ec246fc4ab895511be44fc0828011048e2f245e68af90c6612f2123c7610dfa188c123427580d2011c2a7837f0022044c07d8d4f2cba2d4a131c25500d2011c131810503e600445a981131a9e12cc01086252f6e3242131c0470a9e0dfc3b091bf12aa44fc034804703e627440088bc915f2269c4d18565037e091435189032e060d54a0a8ba905ae0b64040975084ab01a40788105170a30cc0088b0d18721d84109c3390407521cbe08642839304140e481f9970a30cc61b89b900222c320e4cc39020b011c2a740f1808e5ea2034d7ab008f1f2c023823900d2011c00b82df27260044078833306722d2c8f882b506f225946e88d2903ae272a078c0f100d21d1c02382df272607e49f540f1802201a4023801727262d2c34e82b5039203c408241f992ca34ba0e4c01727261d8c082c10b1a61040e0858d8881e318b40824069808e005c9c98d3a808f084c101846d0f9601a407d81c90d3a0ad407880470f361e5c00886c305be0de4081895911c226b4012849703f2078caf785872cd21fc447541038206042c61c829307a9093e15a86c312b2257447087e7135a5884012421386e6011a101c04706e601a407889e6839303c4023801100d20dcc58a40f1a2b61f2c0348011040603ec15682df008e03c40e4837f0f361e5c5a98213164e1a6c20994a1048208448e0895923aa22b44708965049e182c12a91e12dc1095659384130d862cdc7c0857308fa098c221424f964e1a6c361926d16e1084e03487cb01f6011c0088203055a0b7c07881c906fe12d4b3b8b3715c2255c4aa913f12ca044c1688e530482084431d8b4684231d94a348b7084071f2c16f806901f6011c07881c906fe0044101821116a6084c390876506aa2dc437c892b12ba2b8459b421386fe47044aa913f12ca394c0894211acaa0842101c98513020dfc361859b0cc6084c10142118f960b7c03480fb008e03c40e4837f0022166c1088213a23648440858b7084232c9c34d898513020dfc361820390f624541c683890dd21bac09a820310d507261bf879b0d860914ac8843b09261cb4a0b884d122a2854439808881e30dfc023879b0f9601a407d86c305be072407882451aee12f4ac8843b0926505c013884d142a329c1c68389257a18d431b8135019a0d0a078c01100d203c45a981c90f9603ec84e837f008e1e5c16f8211215a1894a1f8f768207534c2bb8103093d08463b28b71298a534c2bb81028393004403480f10f9603ec15a81c5ae5a2d4a078c0f10f9601a400880fb056a0712078c0690f9603ec0238011213a1e6c16f859b01e2071696c823b0195041e32f8985130242741bf834b0d86071412081070ae60a0c47086e924da) (ReplayFast.packedGroup 6 0xdfc49e8cd30b2a054a03ac0032d36456c6a985850f9a18947c84069801e000c54793d3008f456c0238b9700d24e4c5e940698226456c534805b811e2ea2023c04722b6005400d813322b6005402d94511aae077c3e28d6480b7000cbc44047a2b6005400d916526460dcc0c781891872011c12393931ac9011e8ad801500b61be44ae887323aa3244354801b28a2355c02383a52bfa33644a38dad1ac9011e8ad801500b6006c008800325d65cac0eb87f12076011c544832c80b7188c3de8d64808f09143ab887310e2214c4318269253a0e1c801400fa4b6067c2718047001e338cb7188d912b601262b7837f24be09c2007c05b008e4e4c0cf86a9020609140248069001e00540e44069a8a201a2024c07517da01240478bb680eb00546ce804903d101a68ad80030faa4c8c8b2958d0312000c00887d5011e069c26a860900d2401c870838501ad016e0cf804700b60b6c9c9800306f201d412281e3148207ac27184130a72235445f88d710a61aa4b4d874909b601fc774843d0212067413741eb924e36720f1c2450d520124001841309c6078c29c88d511be532419981e503d3023c68141e58ec6271a0f1c7810b260b6c0d8c56b02a70cc410787b702a602fc0d84075833e011c9c98075124e0f5203ac05b09c6456c03a88d52502023c0ea407591be22fc02d801909c601d463086ad18ca0b743b18d4318a501d615a807480b7138c671856f2dc60dfc46c892700b50736ba5844e8183093c9084087810e016602c84f1102501d625386a908261df4360859700ea1bac1208245122e47d444f96e72d1e11142208147012a0e94060836d270d03063c08c53183e5cac21580c103e21edc02c419fa4b607340cf8003094a0de40f187ab041a03f20f1c25d000612949c982db29920ccc9e0808f196631dc3b1856d253e4c2c4e3419f80061294089899513322dfcb4d819f27262e920cfc4e30ade0dfc3b0819f1eae1b6c3408dd51aee0cfc1a084ab0cb5035e00180d6839b465c0e68015272603f20ecc56f125107360018a8e8393004c5f34183968230320b7c07922b105968ad9393187904ce92d8c388263128423e847904165752086d073070a3fc2083d02f044e0e0c1c3906a820b30ac00a8b8282072e4400a8c6481fb3024078c90d197903ae122877f0d8a128415a89ad0d3a245c490913f109e3a9c3f3890306aa5a7c207841708360e3416c82d70fee13ea06ec10d2435035e3ea803881a31b840e640b1894e0a42049c76504e101d636095f50c3d01a6b5d8fdb2375016e4ad893e809317843648048802b4e4c3a580150ec2004419c805b05a227448e590c706fe0ddc5c3897503ae217c43d893105f60e2437e80f701a608a4312941b231646ec408859f10b642bc15e89a50cbd016e00a83390022456c001805b24b62c345878f571615016e00a876124b6084c001915b002a496c01983390e96016c8978c550d8e1b2c1ea922b287e30543228c1880b7000c8ad801524b600cc19c80110ec20bb4312943f07aa497c4ab88df138e016c6124033811e013c6184015802a0ce400882ed000600cc0348a8f2d36271c3ba87630c4a46ec97581d70fe20e9492d80032d36456c3a58075187a0f541ec9427183d01d68ad874b000652fc4338f91118601fa034c033002a0044176810b1a621d8c37e862500b746ec3f880932e8d00ce02d806924b600ca034c93310c201d41d288bd0e96000c03f80688067456c0f9805b0162000c05d8033052102ee0088b4a806724cc43094bf0672016c3a582fb005644fc3bf893b0fca24c412281d906b6052c0a48a6b021634c42f08763109613a429a80330a4e1bea058c93310c201d41d288bd22b61d2c0018c3d185e01feb4d97dc80eb005419c874b229a5caa034c2ed000624cc43089390f16005419c915b0e96496c61e82f90efe075c8dd972b021618946ad85e10ec62494270808f19ba463436485150c322a24100832e80b70ce48ad80030e420b4403189c700b6496c61e405b80062b241688063126647d4b47805a80c7496c617405b926622f41688729002a1d64008874b05da000cb4d84ff074a3bc402d8061811e307a02dc1551cad00568ad82ed00361df419c874b0006011400a84e324b6314c168805b0c16040a02dcff91b121d8c030404780060a42010c0030eb24c8c38a87d48037006c92d8c391866008461e8003067207e400886ad0f8a1b3c58681ff03ca07cc810969b15124112010c3390ec200441018b0c8037006c01084b30c4a011ca1f805b1aae077c6b2405b8c4a23eca1f8e6d1aad011e00d8021096618943f481e50d4626e47f2862923960ab47c88063287e3552010c01b000634fc6a78021098e4e4c6a990c70b3e42ba010c37f2726354a00dc249051a4e4c0088b5712e625bc20886330161000e37385650006011c0df85810bad000e92d801101e2159402d84cb020a14cc03480470f120084009800301fa07a400d8075048a0b4496c962c8043016c26084cb092e0414034802100fe02ec6128c0323b2305205dc069020a125c02d84cb0982008403f876116ca03c42b2974d008e02ec0b28213160d02ee05d92ef181d02ee2b986cb026618fc5c18b0b12b20ce48ee88ad2f82189423c83d507964cea03fcc09189e306c0998c2a8043016c26084cb092e03c4082806906fe)))) (q (q (ReplayFast.packedGroup 6 0x2ac4c582ad20ca0a4c24b877681c704d407182a302d602acb7d8cdd192a178436489c8854b0bb412f9197022e04641ed8014854302ac071429f87b6097214dc6c519b90a4e920848b192a158c6a4428f8312001208cc25d000901ce205814300e5000e00181188107000c04140c580060312146c00318690a2e0018b5e8513000c3cf4285800617fa05ec00301790a06001830084fb000c2a3427b80061c8a13cc0032fc109d600197d684e3000c959426f80064ac2131c003257509860018a3884bb000c3e841ed800607b212dc0030fa5095e0018a8284ab000c53f425180062ba2127c0031439092e0018a628493000c60e424780062ed2121c003197508be0018d00845b000c631422b800635ea113c0031a8d08660018a988427000c54a421180062e3a106c00313d9082e00189e88407000c6b141ff800630ea0fec00317e107e60018d3c83e3000c5ee41eb800635d20f4c0031b05078e0018c4683c3000c6cd41df8006369a0eec003193d07660018cf6839b000c63341c98006367a0d8c00319f9067e0018d04833b000c65f4187800636920b6c00316f905960018c5e82c7000c66d41358006359a099c0031abd045e001837c8223000c5fc410f80062f42082c0030ad1040e0018c7481eb000c65b40ed8006324a06bc003174503260018c0a8177000c50c409d80062ca2046c00316a9021e0018b388103000c5b0407f80062c5a03ac0031aa101c60018d3880d3000c6934065800634d2031c003178501660018b4880af000c616405380063332024c00314bd011e067927080471d0412d8163244210c421982eb004500de00191ec806b0b94a7c402f8982015c90683df0afa045a010c03507661abc01080ab2312546416180e32162560c2648429084a2074085832b02da1c6c1884021802a532400a86af068e0d1448784612bde1a34038830900090056001811080271d4416883168023237c470878b0d4e09143c687790d821d8c31687012bea4e9410c88b10ede37bc15882b7072a020429b83e902721084029400fa04641ac1338f1280074e4c0018291005e0084009878106fe1ee446c8037001e3db42bf81032dc5003e0078037002a00445a340158022005457b40378042004c017837f0f7223642b7800f0022000c2718ce30f6a14e44aa8673227e394c01b811315e61ae42b38046806f000c7b68379041a03c2017c0210026003c008800324b62c5400a8af106f2083458540218026003c008915b00062d345a9801515f207cc7b68b1f14d2023c597401d89160aec098401b866e5c7a009c00f002202ec8ad8b5700062d8c5bd80152d362c147b68b2b11a203b2007c00f00264e4c00d80631eda09148ad878103e615fc354859305b6042c69884e1011e054c667856b1bc6472200dc00f00264e4c5e280151a75004e007801322b607cc2b7801d00360dfc122802102261d849e18955227e0d54394808f135e2e9a010c01503be042c696401d801e3db42bf915b001e496c00981f30ade00743c08593124e138459183d4803b09141bf802f0f6a1ca4a07401ba4b60412009c00f0006027a007d393001e3db402c81130eae159c00d8003151e1ae400887890f02008400e801303c201943ac966912ce1f546329639048a0b440248863011e340cb4788db0df20d6c0a389e30da6061c199955f2b0a4a7439d882903ae281c0ca9395006d012646a968f03d100763058757151e138c2b781d903be497c16a82d312b2255c4aa878b15a247d40ee801c8043006c0078f6d00b2044c0018a8f0ace00840f080750ca6465c0018a8f03c2004403480490f6901a64ac8955250647d4b47806880eb3db408991970ca60f52034cc1b2ce2370a010c967002200846ce83d50ade1bccb478ac080b3003c7b685670036000c54786b90022005402380590ec64e4c0e4802117d901663a480150006016449991f5117a5a3c03f83a527263db42b3800303922edc99183b30fa901667b680110006271c89583330c4a01648dd87f1065d016600a93930391011e3a4969b09c63d5c21f87610ade032433c8a030db604d445d8931092e035403f8ae70a0644ac1d283ed01ea043c115920110222674928401b80062a3c007915b0ace3db49c9801b002a2f4c0238bc900b2496c5c24059a2b60054001969b00b22f2c03486cb24562ea2034d15b002a2f2c3b09591126246aa02cc0910d8e56444984047801e159c7b68003151e4e4c00d915b002a2f4c3b087492d3600444b39323170a1f54122837f0cce2f2c36392112b2248144aa8931066644fc895835d0c4a46ec3f8832c803700448ad80030226359400d8967264630e43ea81df0cce355a007c003151e003c023806922b601d49c9808700b20dc40b2405980ea0de48b2939300061f54a28808722b61e0402c8c950cae323429192110b26255c270979680b301d41bc91652726000c3ea80870d5209143a480032d360de435980190f02164c277875d00b2075c046826910a222fc0e6408d8f020ab4369808c810f1acc8ad8781192230e46b2809d19b2164c277808680eb4e4c8ad878101ae01d4081c4e10b25035e61c8bff186630f453487cd1af216ec6084075a2b601d46488d65013a023c66c40758f02164cac782db0006456c03a8c950cae532419981b104c101d63c0859305b60de48ad807514d2) (q (ReplayFast.packedGroup 6 0x56ec7e740278006041c013802d0326002488a402d8006064c7798fd91f163ecc067805d01f223c40f687fb0ffe1b8440c885d023e014415e40278006041c7798fd91f1600b41338fcf046e009c1a4402d80063f6400281ed0dc23bcc0678107005a5574aaf8349149e085c11b8fd51f9e17ec42c82bc805b000c7c582ed27b23d3c0bb8ff2804f0bb418793d91e9d002611b9172800700041c28f9300020e1478280cd0012048c09580cd004e00141c281070b3600b483995b92336000c83c8237046214349609051040a41ba016c59b000a0e1428d85a30b3241c483a803d1f7200fc83c83f7005900fe37f81ec807b0e140d281771e623d8c40184fd20da114c13e402d825600ec0668027070a00b43fe958924a2012c809821f04be1fc4828402d90362ab2004c001070a00240bd9074801f04dc0dc8329105d00261488001000a07b400c83851cca3c1408381b5001204342cc85a320e241d437f907907ee003c09d830f060a05dc96084551f7208942a18105086e243c32d8231007a4142007c001070a0bb47b193d91f2500260da8001000a07b412e86cf070a3c1406681070012003c83890790e1616841fa86af20ee41d428680df20de41b40169013061e0312000c001000a07b4551825c8003001416f8107000203840cc400f847e567c0394009820e050c3dd4001a0d60bb47f5810701a63c4c0028f9d0012011c007902300020c147b8803f016e0992000ce8f003206f409490bd07e60f9c85f8001217506f6191813b07c600640de90c303da0fac1f895d72176540485c404785da0c3c7b882651016205477c8f70801304ac01d80051e263a3c069801905da00241878303008e3dc411482af04ca430c40887fd03da115405086ff086e445c1ce959680133c4c007902304420022094c1ed09a61bfcacf90c307ee42fa023c0d305da0c3c7b881291f39002601382ed008e1fb452e8009107e3dc40f3830f20450a6e352823c851f34ec0df81df2e5a35949d48943245e3e540ef8d3b051e471cb3b8d02852b15cc31f429394da032a12dc25b220109b62b780c905e6255449f421bab66145c20190e6838b48b431e91c30afd06de065939304da465c9c980cb16ee00545a5874f1ad6252446f813f05b62dec28d93c116e61d8ca6d40cba726032c70a8292819706dc0e280cb036f1d140df93cf1292237c4a1911b2e5a0a543b08c5b0436158c26587610b02174c28d877322420ccca648d1b036e2bd210dc76118b606fc14d86a50826160410d8d8703550a6e0478b1a852b1d840478b2f0d9624b48cb8b0c852716040029197002a06fc16d83311e3e06bc14b817d1415086e2bf91fb0435032e56c80ca851f187465e426d85162d2a134c57f1ad62e7a0eac3651ad5013e02781d4840330e463285731835071e297852d057d05468fa87e309220a7209cc97112aa4c2493791428237451408940c9a3ea1f8c58840a991c2214c15a86730cd2106420f969f135a12b48f4409181524e4c606809109da5cb423f8c010ae22fea048c0912726303408d87611811024604880c8823703249c98c0d0236363a054d393181a2ffc09c8573015104e65ff857f09c603249c98c0d26be302208dd393181a1b2c363868a81c71d844a489572692564a054c08f17f502463a7857e80430a7c14d80e317a600141ba8b5701220ab43698d6501521c247c886ab1aa618a401040a981c62f4c09a800506ea2d5c6b28a6d1292237c3a28091055a0b6c14d86250042354caff8d5b0ec61dbc3b8851b06660e1c05495bb0642062c0c08a908153001414d80e317a60064524831503e62a6c14790028043038c5e98135000a0dd45ab8d6514da252c941874501220ab4353829b052a17dc1d281d70042080464a40218da60b6c357802101521c3418e84c9038d02461348d5b01c62f4c16d8d6505360a4c61e80e317a6006409a874514da1d8c186894903ae237c04883330fea1dc40a88d52812304d43a28a6d1292237c1608293187a0914353894b10a609b4941830d03ae1d8c002829b01c62f4c00c8a87063a0c8408d818102ea07cc15095d71aa618a497f87f5012245ac8088fcd0272196a150c13514da252446f894b0e8a00e414d8625054244ac1d68d531a92146c575891a84d304d46b2874503e609a414d8293187a091409a86a701c62f4c00c803925e6252c42986031aa650fc150d283052630f4122825f0c4a17348878fff192909a61498c3d048a04d435380e317a60b6c14d93cd1296214c13481d7063a0d1c01c83d705950a6e0718bd30536249c6ad429b826a038c5e98d6103e60a2c002837516ae0ad43808d648527038cb014201879207ca071c2a516ae1eb409a875101c60904331866b04023584a21894b1292238446f8d65067222c49368d5a840330f407182a516ae359409a86632b26252419c82d10cde098c15196fb0ec613e40f940e3987a0a945ab813501c621944a594431ac23594a5f912303ae0a8464a40e3987a04d407181d704023584a218293129108063c582a516ae04d436982c30546240410096fb0186178466e86c9139232546b282790ec6453a149c863297e3592071c8e1054a2d5c12680e31ac20a6c6ad85e105250a6e09a869924da48ac14d4293826a510c4a18699054a2d5c12688e10ea2098c36095f5081a023c66e89c9192a) (ReplayFast.packedGroup 6 0x1f8c3b08b99132a26642bf822501da02ea00cc0d700621eac2a8857f0522041412e800d0e9e154416d801922123b6c2c9848909c24414b4d8c91033632ba06bc00d012200c409c857f0522075406b8999132a044c05d8761278603b636b89dd0a3e11b40a040d7801a15fc0ea80910f5600642a8815d01e21d8489a93590bd902ee00680910272044c5c9876108dd00c6018856f0ae215fc05d810b18de4fe464640bb801a0244363866c80630244006810b193248444aa897117321544644808f0061008eae2802321c102768cb8090801b0a2c0ee87ab232e03f400680d7012227442bf400d851607742a880ed020602441bf87b911b202ec1ba800d013902ee14581dd0176090a081c55101da0a2c12181dd06d602ee032857e801b03b414581dd06fe15bc12780bb0afe04142718dd52d1e1ed429c814b0292040c4aa841d227e524c16b800d10361654092428d828e2112145c57f232e02442c081bf0486274401380d6832f064c7078196817b4f3c9d48cca8047008c05e427d8312046213cc191023109a612e80c484cf30bc4a88d3084cb158c055819482a31a640a8856d09425e7a12dc25d21c908fe3a2874b042108e6aae80e6808314bc020423784be000a118c43b0ce235da115c497010212842538087013a165443e410182da020402c808d19c60272065c101032900de1ba8036807b1b8401e40378dc200da025c6e10095001e0658006805f00bc00342298526001a112c6e104d10886166800683071b840c1417182e2001a10fc6e1051505ae0b58006842f462400341d383a6001a103c6e107f508168eb800683fb45e400341ed8dc23ff20f3c8d3000d02f637080bc839f0b2400341c58dc213620dec525000d06e633f8006836b223c00341b19136001a0c3d519000d05ee13c800682d3523c0034167af86001a0b2c2a3000d057625d800682a757fc003413b897e001a099c645000d04ae32780068253193400341278dc207b208fc2c7000d046e37f8006821b1b4c00340fb8d5e001a07ac2c3000d03be382800681c3132c00340df8982001a067c4c9000d03363858006818b1c1c00340b78e1e001a050ca6d0235006e3ab801a80cb147c103405da72634ba028d39323e1011e9c991ae801304ec004403783da0012003c007006e023c6644037806e01740288007168a001c002837506de2efc614813f01f6146c86387bd1a6d00de01b805d0f5a019201bc05100ba001c6148239006e011c1bf8ae0808f00dc02386cb0ae6001c4aa806506fe44f44b88147038a59ec5df4065800e2d1202ec00700ba4e4c69b405d8d9600dc2b980470d4e578c07d4051a72600dc0038047013e34dc2b78ad9019233244aa925f00b900de01b84ed000e011c5028d370aa2465c5df8c2906fe5cb423f8139013e15c4664403783e6001e01b8047000e166c3a7803f272601446b0837f0f1e250c88d97052422017466b405189c6001c9c98037008e1d3c179878f128648bc14e808f19fd00fe2c5815702ba4f042aa4037a72600dc0a380470e9e1e3c4a1922f007e4f74028405da45651b2028c007008e30dc63084e3053a09b49158c18807f011c003874f0b361e3c4a1911b02ce014201bc03f02ce011c003859b0e9e00dc3c78943223601464d48c6124be042ca36403f80ca011c67784e3000e1d3c01f87870f1e250c9179399053a5aac2b5856f081a487465c8cff237248dc2ad84cf234100fe02380070e9e1e3c4a1922f273215bc9c98c60800f0a4401f80072e5a011c0df808f00a201745a88cd7092a01968cb8c3680bb011c02a919700b90146023808f037e1eb4028805500bb30647ca835680a31eb412f828d00a1001e148803f037e001c2c1805d0ac612dc14685d680bb011c352865d0cc64e0c9d487ad1286301c1bf84e4800f011c3528291007e001c2b1855900b9001e8e880470d4a0a4401f805d051a001a02ec047191e2b646384007808e1a9c148803f000e438a028c00516a230dc1ba8bcd13a203ea003c04706fe014456c8b51000e30da028cb350f5a306201fc04727260194028803f0cc21a9465c9655004201749d4856b226501460df85630ab2014201fd39300ca005c0df80a11ac215ecb2a803f0bd613642eb40a1a726019467f80470a6628c42b5805c80cb005c02381bf2f16160c01085eb0a3601942eb8497096e0a6c65c4065837e00140be969480bb4e4c023802119fe5a1c07d814715164f3a028c0470e9e358465c84e31f2a3602025c6bd0eee437c234404781f601741158051008e04cc0f6804b0f7a43940c385950ec201940d8404ba32e05941bf804a80cb21b4032405d83da0174039c581037e009a02ec13f03fa03ec28d967d232e061c863816480a3011c099808f036215cc025d393030d011e0ab804703da325a023c58b008e13b423f81b12e5a08ac6c280f50932135412d4047a72613b40c3972d045615c423f81b0807f15ec922403d83da1ef201dc413083231da016c1e306fe07a2013c2db29920cc40a98231068e06bc28c851301721a3a011c4a70942040a005c1690045000e8cb80148003000408380270286043409d8347024e01b40018fd91f163d3c00281ed0016097c88a81cf0fe2490a005c03b1de6033c0908367102e206c7f691c50136028400584372b663fbc1f48de101de08a4110860b1fea))) (q (ReplayFast.packedGroup 6 0x2c8cb81cd0b3610e403f801500ba245488d85510216007a02ec69d056a1b0c4d697770916125c0068a7d04910166271856f014d0156189825504ae03ac0464053849a549404b40498cd219cc168837f1e060d5201ec6730832394c08740318d3607fc0f1856f094e119c8ea859520fa01dc7a3401d84be030c9c99677087200f2008c00b0022023c03180530062009416886c500920dfc02a809f0ae25c14141917d12aa257445688e1227e1f9c729811d0cc619cc00e4055ae5a06fc0f980339f2a08ea018d19700ad00460058011011e014a008c00b27a6015c12580490022016401881f32e5a027c075837f00325d4c0fc4031a7a6015c122869d08325284012d39303f10046008855103e5004616d800b27a6015c9c981f906fe2b844ac88e129920ccc03889a500d2094c0fa834d0019002e34c800b002200c401291f903e5009600880310d32015401280310022002c02e4031806600948d4894b11c20044362939300161a640108061043e26ac51880050ad60dd401895f90b9e125c0068a8f00cf06fc5714061a72600cc01291a912962384008869900e6034404f83751a66122a019c02500224e4c005869900c2008403d8033013e527c0a88f1909c2146c1e58514806701849c9800b004201ec5e28011004a46a44a19157129623840df80670d8a1a648cb8581185e562c5a58033035634c41468d3a80f7002c9c98061004200948d48943245e252c47080110d32087c4d591c7028e08dc0188a8f0d32138c0df85eb0a362f5c0848265001a126c920823d022a185a033cbd514cd01860058011004a2b6402ed1972352250c88d894b11c21e2c34c805d02160f5492f8449187101768d4894b11c21b1434c837f145215e4120926d0a4500ce126926c806306dc5b1402580224e4c34c87170e9e1d44012949f232e00c40198b83178a1bd457b403380e6027a018d19700221a6438b8025293e1d343a786c5272614041ba809f000a00c4006849b23f6196469482ad27d900c63a6967b04a6051c02e823b126900963a7800b03e5007e019893e8023002c9c9801100421b0c34c808f0a0e46a44a588e1232e30441bf8579242609049368cd48023023c9c9802500c22edc3a88031129200443bc8047199e001411b84e3036e0dbc09f8c1f05a2007c67c93a51a05007e1269469287e085405a801f065d0186039801080631a643ca8cce804b00442c08011037e3c7c0088025049a023c0df8073024e06bc00285eb017205f40bc852f0a5a076c2eb82bf1eca262c0e24025a32e00440188147011e166c34c80250f2a33bc143894b06ae02a45844031a58a0042012cc0f0dea2cb2008d1970d320a443c8894b11c24e4c21c8025002a093400886c324da09b2008d3930872009400a80d1046e1a641488791129647540088c1f018600f4006818308f601dc07f85951e8600c47a3859f1e5d00961488011272603441ba802527260182012c6990f22252c470826d287e1894012922b161100f60558f67099d00c60c28189208e0242008c08f272603440188375002233a437a8b3080234e4c018869905e61e44667894911be004439094c90666271c6814011a7260bcc34c87911286034401883751676333c3a78949129628ec51f8d03002200f2018d39300622eac1798bb680634e4c21c834b002a0934a21894911be1d4401882f31a060ce4458803d821633e2018d443129623843a8869919d21b0c1bf926d24263382005d39323a25cb421c800b01a20bb40ab85330aba06240c8818f006200f489895c4807b3f148038f1d02de3df2018c55d001a5cb4058400bae5a002c021800d01625cb49c980d10872002c021825f02ae14cc01e82bb006206440c780671f8a513c78e4067ae5a07b4440404ba2c63f1a018d72d02ae444c018403d807209cc13f865900865cb43c286bf08c610b403d400b8016049c00a400bae5a055c299803d0872034411b80dd0b1e15240058a35031206440c7800d01b25714590894b1e3a401c7be8fc523aa2384254941880874dbc1cf84010156109c2ae878502ae5cb451a89d50e620f14025806704a6032a00cc04303de4e4c00c859b0872010c0424091801a129c2cd90ff2b8a532c2ca820721f502162cd81f9020a4414b4d81de808700642cd939301fe034200cd39303d201cc9c981e9039a044400c81472e5a04d4128810b039221140ef4019a58a07a2006c00d00324e4c0ce401980320272018d5c521fd00669c9800d197a0d2c50f801919425cb40df8c951e3e1604039810b043a051c5d28cb3108a010200cd3930b3609740068cbd0e8a042c0478cb30b1a31dc3648c95083215b455380c90e5e22ac0d88b2a801b465c00c81bf006215acb1887ab004e042c0478f1f035e02e400680410086045c0428091047244a2048c27b0465010e0b2820f04121d7c021919b098a04ea020c1bf035e02e40139631002a036c0c3816500821d7a006c019037e3c7c0a38091001a042c1ab80192e5a02440068a0113fa324464683cd011e31aa018c03100325cb4048800d0f5602ec6358657092a04e49148b1f172e25543f192a70afe322c6b58168817700640df809101760032018c019037e024400680310177072cb4a40318062042c6378765001a4d642bf403195b2003200cc09106fe00640068091006204e408993c312aa) (q (ReplayFast.packedGroup 6 0x47448ed81d3051207f444c81aa80334e4c00a851b052215c42b7815f04e207cc28387612752465c4a4804f11be431c3b98e8b175100569c98291003215c408c856f0012000c12e801b002a5a6c0f781f280374e4c0f7815e802b1d8400a401983de09c200ac0bd220a25240c4818f02fa237c805804b1efe44840b74009a726000c12e80190036007477b8f8d00120bb49ec8f5302e606aa004d3930522000c12e90fb14b60394bdd80ab002a0554004401da726006c12e8f272726061408c401ba726006413c939304ba09f477b4019a726097400c811902fa05e47934019836600260d58003a7260024018939300060024016801904ba0a4400d858b020a10dc08c817d03220074776907f1e990076a118121102e00e4229801d09fa3f1c0218f228073457c0218eba803b3f0c0218f1a80374e4c0018009005a006412e8f530522162ca118121020a400c40b843708a611748e2915f200e574c6ec8f2f034a3ed2001d393001200b400c825d0b161434284801b1ea64f6409082ed102e04149be8a89238a10dc7f4800305ea046477b8fd302fa00747da825f2e21006e9c980090b161424286802d04ba002c082937d007200f4024800300b2017402a8285016e006c0748118800702ac052819108ba0e8c47e800280bb002c02a8059042e056a02cc12f17b20164002817d00ba3dec7be8f4d1ebe0f9c11195c880bb4f6409082f5066a206c81f8983206d0166776818d27b1015600580fb08ca10a426e4049a7260974004850926fa00e401e80492a222122024c00b0092465c0c3801480930bb46ff85928073002c11a8143036a00e201ed3930012162c0828437005a0974097850d0032002c7b790a50242205c8e2803d00de0124854920b1e22010cae98fbd034a3cda024c1211036205c0598f37034a3ef484f804312ee0644788403d8242206c44a8817111600a49be976f0a6258ac0da90a307c642dc854839307a2260c31583b480134e4c024803d001200b412e937d1f064f641768a8921660bd408c9049003a09dc4244049a7260024016801904ba0a445128f8328464f640908a9b05da205c14c91c5032a465c0d280151dca3d1412f84e71e4d00f69c980190079002600c8009272600f612e900c8073002c00d80b70b26423a004d3930012062c08c4009a726097401c801903323a0c00580a31be200240dc91988013002c18580a3001237c4102801480734e4c0ba8118805b4e4c016825d1e9600c47d6403783fa05c2018c18f023100b62c5939304ba00c4016811880634e4c12e80371f46042400c8f8d007a3e2414881951dde064c1c2838300723e6c02487fb101e3afc1768a89020a3ea4018870280934e4c01b825d1e5a00647c6803d1f1255cc12f8297232e0a04198404380f203cc8e2880d104655cc75f814d04be0bb41a58014807b06947964037a726097401b8fad02fa046201bc0af0032069a01ac2ed000500c621b845321f213f47d2402d83223eb200cd39304fa4e4c0d1825d005a3d149c9825d1f5a4e4c12e81a11f9201f407c8119030a00c48829465102e4714411814d06963e0c79393d9018e026c17680188063068c0dd850d2432192a016d39303020462011d3932c565eec134401f905206aa00ec03503ed006e33d86830189006612f801480230bdc38c82fe80170044005801d024e00e40e3813e8023006c5478010801700743d6824d003e0ab400d93930022002c6cb9469003210e40f481e3005a07ac0f88ea500461d9490882d10086255c31d8226803306fcb96801d049a0ab46cb87ad001600c41c2801906fe07fc12485730b02049c807401980620e041c293932e5a098c0df801d049a0ab4a3487ad003e0044005821f039a006408881c9004238fc04b875705a2138c0eb929d10be212c3b181de806306fc15d801b024e3e8c0918ffa803f00dc00ec1270036007409f8290803b007400f834b002a0dfc49380730036002c1098219010203040f5401f8016006c8cb801500e6078a00ec00b272605b400e81cd27a608da00ec0112726002c0b6851b0696005416d81df27821d247eb81c88037002c00893930b3610e400f834b0036007400a816d03be5a6c3a48fd7124e072200ec00b003e0d2c00d8019272600440218021006200740cf4031a9ca077a00dc01f0b360044005837f00ba018413793af12aa47d489f805500925a3c00d86630d361a5c729800d00ea094c087401b8022007c1bf859b00ba002c030826f275e25548fa93930872256402a80492d1e44fc4ab886311c222b4361877f09160ab400d97310061006e24582bb04aa0dd401e810f05a2006c09893008093166c137837f02c60164024824706ea0194117405586fe166c13793af12ba1f9c4aa913f23ea2564470885300c60ad434e808900aa0982031c0872d1e0232030c05d003e0dfc9c9859b0872002c03080c31e7e08c4080822b00ee438c87084591e2d018600e805d2726166c21c800d020a129c87f81612432024202ec157228e007c1bf93930b3610e400590e30aba008a018c4a10b360034ae28ec70259007e9c9859b0872002c8cb81cd003e00c40218881001a10b40f684a7049243fc2b88545220100c69c9800b232e073400881ff00620924049886c8063465c00581ff003e097c9c981cd0b3610e400e80c3001a104c018401fa726) (ReplayFast.packedGroup 6 0x32e5a000c011800b000600142c08011000600040398050800b0004001800b0b0206fc0048005001a158c07085d300e614b40898029000e02ac0e781bd02fd001604780050e9e1d1428391f71995001600086a50f22250c88d808f000a2b640099211001e00aa009c003000216040df919706fe009c5c0400f80e6000a002c0010016000c35287911286446c0079211000a00bc0398bca8023465c020400f800600042c081bf232e0dfc0138b84800b0004001800500e6044a002c003000216040df80050d96009c5d44009800614bc004800b0006465c2c080408013002c00080030012003c280811300260034b9686a52246250c88d801101be046c02880010016000c3b08029000e1eb4a1f8017002a18fa00bc00117023cac5d74015800215cc3658a2917090046005800100060024089800f00265cb4008858100a200a4003800b000600340e0806d00de088431280190666007c0bb81448023000c000800b0012044c0078013001a448c4a1915722365cb40e085d30ad60044014863f237a001c8cb816b1701004e000800300160024089800f0a0207042b180e10ba615ac01f80fb2bde00443b080e30052237c00393ff084a2074b4081668023000c000800900a1003e001972d0045002600181c109e90016352805e8003002c001805905da465c00080f5022e06fc00480ef000a10dc2b190c11fe64334814800f211e4342002c00b0006000400480f5023e06fc00280ad0b0258c2004c00b000203d401a40058016000c006800101ea465c002943f011e5cb401193bf0d4a001c4a18009004200ec00b804f008d0026005800300b25cb401182ed232e000407a93bf1286446c8ab80091292237c431894b0f16001c3a881bf022e023c002862303f6186c3b2925f00920ce400c81ad05823c347f1801107ee04dc04c95c68013000c00082ed211e55742c080e68003002c0019197021a06fc00282ed0066004c00480152abe557400082210b7217240734001822e02b400040158006002c002810d002600cc8cb81bf05da061c05b81170c0a0002009c00b00790026001800b232e06fc00282ed020e2db429d81170b860882002c003000a012c00280090eca004c08581e08027465c001800b00120014b96808f0026006c291821502c9004e0048765000a023c00e837f027215cc0858cf48013000c002972d011e00248cb8013183630e49a28c2a8013000c002972d011e080c1178c5b12ae465c001972d040608b4168837f096a18ec038400580065cb404786250e96001400a8afd1262446c8cb800906fe0092004c0150ec200dc8df40058006002c19c862505da001457e8019126600343f1856301c208a49ff80ab0d0a03d40de8052800b000cb96808f00420014004810b0ec601ac01840098c4a1bf40168932800b000cb9680210c4a0bb400280090dfa24cc4578042800b002c00186252e5a008401c800d025204ac09981c300090026001972d00421d2c3128039001a1c7c3b1800b0006038404786250f1e252c4a19283245e14e48b0840d00624ffc09980072762002201cc04d01150016001800b0ac6038400289330fc6059c114400580060ce437e87750ec6146c0028158806f005436586c700a900ce0058259017e079a016c7e3279d00a601180730142250c88d919700520a540478b81222200ae0858bae8053465c0118073170a125402d4023a32e008a008c02900560042011c07300460844116823f004b07fc016800d002a1d84012402d80160ce400a8761041a082c0ff80fb01c2043404782490d9615cc20c863f225e25644ab895d0c4a22b446f87e7019a07ec89082ad0c620e3c02b872b077d009604782490d9615cc2878056804701cc011810f037e00540478033048d008e00a837f0b360b4401187610e96472c4e88339170e25d442f887b05f60e2407b80d32315008e1018015037e023c019822e801f002c06a800e803b2b6460d401b804230e45a9849519b100663a281d12245001601c8004802b009401f802d00b20a4403991970046007400d824500b20a440df8713003201740068015022e0b44ac5962d10e2051c43181a9029e065a00ec01900b201148cb802300ba1c4c10d8291037e00343a484e3006e4dcc00a8e6f00160b4446a93a502a6007202ec03900160a44070871300cd011602c829100e6011202cc59b0007023c001405582160762027d39304cd00ee9c9803a80974e4c1474021a7260082024d393040101169c9808280874e4c022403da72605ea01cd39304e900de9c9826280634e4c67c402da726077a011d393039900769c981c880374e4c0b64019a72604d200ad393022100269c98cf0800b4e4c6984003a7260974001801522120014001800b020a006400281ef0209001600a80090006006c00e939304ba02540058023005a06ec09e900f1f5e3e140908005102e05f40218fca805b58acbb7803680474e4c12e829104fa223200ec01b002a000c00580cf003a4e4c12e84531f5e4e4c12e80311f0a43cca11401da7260974ae09313201e42d41c1825a80374e4c001825d221200569c980150522006c131815f004215b40cf8ccf279e0ba4271894911be29040f2826b2749006e001800b03de00660ab91db0d0a19f4b1a959f004606ec0d54015a726000c12e800b002a567c00c963502ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41159 : (runProg 6 (evenMask 217) (s41159,get4 s41159 0) p41159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u107 (R u91 (R u79 Z538 79) 91) 107)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have good : Claims4 f s41159 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z7466,(R u1 Z4 1)⟩,⟨Z917,Z4483,Z917,Z917⟩,⟨(R u68 Z1857 68),Z5525,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2607,(R Z6170 u75 75),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z193 1),Z3618,(R Z7663 u46 46),(R u1 Z193 1)⟩,⟨Z1118,Z4642,Z1118,Z1118⟩,⟨Z2007,(R Z5668 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2742 117),(R Z6518 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3789,(R Z7841 u64 64),(R u65 Z422 65)⟩,⟨Z1315,Z5084,Z1315,Z1315⟩,⟨(R Z2158 u46 46),(R Z5750 u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2903,(R Z6805 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z690 78),(R Z4177 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1611 32),Z5329,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u107 (R u79 Z2434 79) 107),(R Z5851 u124 124),(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7167 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3441,(R Z7521 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4510,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1893,(R Z5543 u106 106),Z1893,Z1893⟩,⟨(R Z2661 u123 123),(R Z6254 u30 30),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z254 u14 14),Z3674,(R Z7708 u46 46),(R Z254 u14 14)⟩,⟨(R (R u87 Z1176 87) u95 95),Z4671,(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨Z2038,Z5692,Z2038,Z2038⟩,⟨(R u53 Z2759 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z3832,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1338,Z5131,Z1338,Z1338⟩,⟨Z2255,(R Z5774 u106 106),Z2255,Z2255⟩,⟨(R u57 Z2922 57),Z6875,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4275 u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u65 Z1703 65),(R Z5360 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z5869 u124 124),Z2463,Z2463⟩,⟨Z3205,(R (R (R Z7256 u30 30) u64 64) u75 75),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3496,(R Z7557 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4552,Z1023,Z1023⟩,⟨(R Z1945 u46 46),Z5567,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2691,(R Z6346 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z322 79),Z3712,(R (R (R Z7737 u30 30) u46 46) u95 95),(R u79 Z322 79)⟩,⟨(R u87 Z1211 87),(R Z4700 u124 124),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2064,(R Z5709 u106 106),Z2064,Z2064⟩,⟨(R u53 Z2807 53),(R Z6658 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3868,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1413 32),(R Z5151 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2321,Z5818,Z2321,Z2321⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7026 u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u78 Z797 78),Z4309,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1760 u106 106),(R (R Z5379 u106 106) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2493,Z6002,Z2493,Z2493⟩,⟨(R Z3261 u95 95),(R (R Z7361 u30 30) u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3564,(R Z7633 u30 30),(R u68 Z165 68)⟩,⟨Z1077,(R Z4582 u106 106),Z1077,Z1077⟩,⟨Z1971,Z5583,Z1971,Z1971⟩,⟨(R u53 Z2724 53),Z6450,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3757,(R (R Z7786 u64 64) u95 95),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R Z4724 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨Z2859,(R Z6708 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z637 79),Z4126,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1496 u95 95),Z5176,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2388,Z5834,Z2388,Z2388⟩,⟨(R u57 Z3000 57),Z7107,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z877,Z4403,Z877,Z877⟩,⟨Z1814,Z5403,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3325,(R Z7433 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3386,(R Z7479 u46 46),(R u1 Z13 1)⟩,⟨(R u91 (R u87 Z948 87) 91),Z4491,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨(R u68 Z1863 68),(R Z5529 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2611,(R (R Z6194 u30 30) u75 75),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z208 65),Z3629,(R Z7677 u64 64),(R u65 Z208 65)⟩,⟨Z1124,Z4648,Z1124,Z1124⟩,⟨Z2013,Z5680,Z2013,Z2013⟩,⟨(R u117 Z2747 117),(R Z6530 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,Z3803,(R (R Z7850 u46 46) u64 64),Z440⟩,⟨Z1325,Z5104,Z1325,Z1325⟩,⟨(R u107 Z2216 107),(R Z5762 u106 106),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2907,(R Z6825 u46 46),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z694 78),Z4185,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5334,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u107 Z2439 107),Z5856,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3158,(R (R Z7187 u64 64) u75 75),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3469,(R Z7526 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z4528,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R Z5547 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2668,Z6286,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z269 78),Z3680,(R Z7722 u64 64),(R u78 Z269 78)⟩,⟨(R (R u87 Z1180 87) u95 95),Z4678,(R (R u87 Z1180 87) u95 95),(R (R u87 Z1180 87) u95 95)⟩,⟨Z2046,Z5696,Z2046,Z2046⟩,⟨(R u53 Z2763 53),(R (R Z6600 u64 64) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3839,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z5136,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R Z2264 u43 43),(R Z5778 u106 106),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u57 Z2928 57),(R Z6882 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 (R Z753 u75 75) 79),Z4285,(R u79 (R Z753 u75 75) 79),(R u79 (R Z753 u75 75) 79)⟩,⟨Z1718,Z5365,Z1718,Z1718⟩,⟨(R (R Z2478 u46 46) u64 64),Z5954,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3209,(R (R Z7286 u64 64) u75 75),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3505,(R (R Z7563 u46 46) u64 64),(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),(R Z4562 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,Z5571,Z1951,Z1951⟩,⟨Z2698,(R Z6362 u30 30),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z339 4),Z3726,(R (R Z7747 u30 30) u64 64),(R u4 Z339 4)⟩,⟨Z1221,Z4707,Z1221,Z1221⟩,⟨Z2068,(R Z5713 u106 106),Z2068,Z2068⟩,⟨(R u53 Z2818 53),(R Z6670 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5155 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2334,Z5822,Z2334,Z2334⟩,⟨(R u57 Z2949 57),(R Z7036 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4374,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1764 u106 106),Z5391,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2497,Z6022,Z2497,Z2497⟩,⟨Z3298,(R (R Z7394 u46 46) u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3570,(R Z7642 u64 64),(R u68 Z169 68)⟩,⟨(R Z1098 u30 30),(R Z4586 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,(R Z5653 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2728 53),Z6462,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3761,(R Z7807 u64 64),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),Z4729,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5737,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),Z6740,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4149 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1531,(R Z5180 u124 124),Z1531,Z1531⟩,⟨(R Z2395 u106 106),Z5838,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3060,(R Z7117 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z887,Z4413,Z887,Z887⟩,⟨(R u4 Z1827 4),Z5408,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R Z7443 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R Z7488 u64 64),(R u65 Z21 65)⟩,⟨(R u87 Z956 87),Z4499,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1877 53),Z5534,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2621,(R (R Z6218 u46 46) u75 75),Z2621,Z2621⟩⟩,⟨⟨(R u65 Z219 65),Z3641,(R (R Z7684 u46 46) u64 64),(R u65 Z219 65)⟩,⟨Z1128,(R Z4662 u124 124),Z1128,Z1128⟩,⟨Z2027,(R Z5684 u124 124),Z2027,Z2027⟩,⟨(R u117 Z2751 117),(R Z6538 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3809,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1329,Z5109,Z1329,Z1329⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z5766 u106 106),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z2911,(R Z6838 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z698 78),Z4258,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1659,Z5339,Z1659,Z1659⟩,⟨(R u79 Z2443 79),(R Z5861 u124 124),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7223 u46 46) u75 75),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3475,(R Z7542 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4538,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z5559,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2675,(R Z6310 u30 30),Z2675,Z2675⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3689,(R Z7728 u46 46),(R (R Z302 u15 15) u23 23)⟩,⟨Z1195,Z4689,Z1195,Z1195⟩,⟨Z2055,Z5700,Z2055,Z2055⟩,⟨(R u117 Z2783 117),Z6622,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3858,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z5141,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5782 u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2933 121),(R Z6972 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u95 95),Z4290,(R (R u79 (R Z757 u75 75) 79) u95 95),(R (R u79 (R Z757 u75 75) 79) u95 95)⟩,⟨Z1729,Z5369,Z1729,Z1729⟩,⟨Z2483,Z5970,Z2483,Z2483⟩,⟨(R Z3232 u64 64),(R (R Z7292 u64 64) u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3530,(R Z7568 u30 30),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R Z4570 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1959,Z5575,Z1959,Z1959⟩,⟨(R Z2713 u124 124),(R Z6398 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3733,(R (R Z7759 u30 30) u46 46),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z4714,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z5725,Z2073,Z2073⟩,⟨(R u117 Z2835 117),Z6682,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3880,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1461,Z5168,Z1461,Z1461⟩,⟨Z2346,Z5826,Z2346,Z2346⟩,⟨(R u57 Z2953 57),(R Z7078 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4393,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),Z5395,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2501,(R Z6034 u75 75),Z2501,Z2501⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7407 u46 46),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3593,(R Z7646 u30 30),(R u68 Z173 68)⟩,⟨Z1103,Z4626,Z1103,Z1103⟩,⟨Z1982,Z5659,Z1982,Z1982⟩,⟨(R u53 Z2734 53),(R Z6478 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3776,(R (R Z7814 u46 46) u64 64),(R u1 Z389 1)⟩,⟨Z1291,Z5074,Z1291,Z1291⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5742,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2892,Z6781,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z682 78),Z4158,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1535,(R Z5184 u124 124),Z1535,Z1535⟩,⟨Z2409,Z5843,Z2409,Z2409⟩,⟨(R Z3074 u64 64),(R (R Z7128 u30 30) u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z899,Z4418,Z899,Z899⟩,⟨(R u4 Z1834 4),Z5413,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2573,Z6126,Z2573,Z2573⟩,⟨Z3355,(R Z7448 u30 30),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3425,Z7510,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4505,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z5538,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2635,Z6234,Z2635,Z2635⟩⟩,⟨⟨Z244,Z3651,(R (R Z7693 u30 30) u46 46),Z244⟩,⟨(R u87 Z1162 87),Z4667,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2032,Z5688,Z2032,Z2032⟩,⟨(R u53 Z2755 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3828,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1334,Z5114,Z1334,Z1334⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z5770 u106 106),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u57 Z2918 57),Z6860,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4267,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1689 65),Z5356,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2447 79),Z5865,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3198,(R (R Z7238 u30 30) u75 75),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3488,Z7552,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4547,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1925,(R Z5563 u124 124),Z1925,Z1925⟩,⟨Z2680,(R Z6334 u46 46),Z2680,Z2680⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3696,(R (R Z7733 u30 30) u95 95),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u32 Z1200 32),Z4694,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2059,Z5704,Z2059,Z2059⟩,⟨(R u117 Z2787 117),Z6646,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3862,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1407 32),Z5146,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2316 u46 46),(R (R Z5786 u106 106) u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z2941 121),(R (R Z6992 u30 30) u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4302 u124 124),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1738,(R Z5374 u106 106),Z1738,Z1738⟩,⟨Z2488,Z5986,Z2488,Z2488⟩,⟨Z3237,(R Z7333 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3547,Z7586,(R u68 Z161 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4575 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1965,Z5579,Z1965,Z1965⟩,⟨(R Z2717 u124 124),Z6422,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3739,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),Z4720,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2079,(R Z5729 u124 124),Z2079,Z2079⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z6698 u46 46) u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3884,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1471 u30 30),Z5172,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u78 Z2378 78),Z5830,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z2977 121),Z7089,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z869,Z4398,Z869,Z869⟩,⟨(R u107 Z1802 107),Z5399,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2505,Z6054,Z2505,Z2505⟩,⟨Z3317,(R Z7424 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3613,(R Z7650 u30 30),(R u1 Z180 1)⟩,⟨Z1114,Z4635,Z1114,Z1114⟩,⟨Z1998,(R Z5664 u106 106),Z1998,Z1998⟩,⟨(R u117 Z2738 117),Z6502,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3783,(R Z7833 u46 46),(R u1 Z398 1)⟩,⟨(R Z1310 u30 30),Z5080,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2140,Z5746,Z2140,Z2140⟩,⟨Z2899,Z6798,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z686 78),Z4170,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),(R Z5190 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2429,(R Z5847 u124 124),Z2429,Z2429⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z913,(R Z4473 u106 106),Z913,Z913⟩,⟨(R u68 Z1848 68),Z5417,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,(R Z6154 u46 46),Z2585,Z2585⟩,⟨Z3373,(R (R Z7457 u46 46) u95 95),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R Z7467 u64 64),(R u1 Z8 1)⟩,⟨(R (R Z938 u23 23) u27 27),Z4486,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u68 Z1859 68),Z5526,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2608,(R Z6174 u75 75),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z202 65),Z3619,(R Z7666 u64 64),(R u65 Z202 65)⟩,⟨Z1119,Z4643,Z1119,Z1119⟩,⟨Z2008,(R (R Z5669 u106 106) u124 124),Z2008,Z2008⟩,⟨(R u117 Z2743 117),(R Z6519 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3795,(R Z7843 u46 46),(R u65 Z430 65)⟩,⟨Z1316,(R Z5085 u124 124),Z1316,Z1316⟩,⟨(R Z2159 u46 46),(R Z5751 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2904,(R Z6814 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z691 78),(R Z4178 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1612 32),(R Z5330 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u79 Z2436 79),Z5852,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7169 u46 46) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3443,(R (R Z7522 u30 30) u95 95),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4511,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),(R Z5544 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2665 u123 123),(R Z6258 u95 95),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z262 78),Z3675,(R Z7711 u64 64),(R u78 Z262 78)⟩,⟨(R (R u87 Z1177 87) u95 95),Z4672,(R (R u87 Z1177 87) u95 95),(R (R u87 Z1177 87) u95 95)⟩,⟨Z2040,Z5693,Z2040,Z2040⟩,⟨(R u53 Z2760 53),(R (R Z6586 u46 46) u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),Z3833,(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨Z1339,Z5132,Z1339,Z1339⟩,⟨Z2256,(R Z5775 u106 106),Z2256,Z2256⟩,⟨(R u57 Z2925 57),(R Z6877 u64 64),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u79 Z740 79),Z4281,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1706,Z5361,Z1706,Z1706⟩,⟨Z2472,(R Z5870 u124 124),Z2472,Z2472⟩,⟨Z3206,(R (R (R Z7264 u64 64) u75 75) u95 95),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3498,Z7558,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4557 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1947,Z5568,Z1947,Z1947⟩,⟨Z2692,Z6350,Z2692,Z2692⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3713,(R (R Z7739 u30 30) u95 95),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1212 87),Z4702,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2065,(R Z5710 u106 106),Z2065,Z2065⟩,⟨(R u53 Z2808 53),Z6662,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3873,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1418 u27 27),(R Z5152 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2322,Z5819,Z2322,Z2322⟩,⟨Z2946,(R Z7030 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z799 78),Z4310,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1761,(R Z5380 u106 106),Z1761,Z1761⟩,⟨Z2494,Z6006,Z2494,Z2494⟩,⟨(R (R Z3263 u95 95) u123 123),(R Z7376 u64 64),(R (R Z3263 u95 95) u123 123),(R (R Z3263 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3566,Z7638,(R u68 Z166 68)⟩,⟨Z1079,(R Z4583 u106 106),Z1079,Z1079⟩,⟨Z1972,(R Z5584 u124 124),Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R Z6454 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3758,(R (R (R Z7793 u46 46) u64 64) u95 95),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4726 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2089 57),Z5734,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2865,(R Z6710 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z638 79),Z4134,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1497 u95 95),Z5177,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u78 Z2389 78),(R Z5835 u124 124),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u57 Z3001 57),(R Z7108 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z879,Z4404,Z879,Z879⟩,⟨Z1818,Z5404,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6082,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3331,(R Z7434 u30 30),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3412,(R Z7482 u64 64),(R u1 Z14 1)⟩,⟨(R u87 Z950 87),Z4492,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1864 68),Z5530,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2613,(R Z6202 u75 75),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z212 65),Z3633,(R Z7678 u46 46),(R u65 Z212 65)⟩,⟨Z1125,Z4653,Z1125,Z1125⟩,⟨Z2024,Z5681,Z2024,Z2024⟩,⟨(R u117 Z2748 117),(R Z6532 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z450,Z3805,(R (R Z7851 u46 46) u64 64),Z450⟩,⟨Z1326,(R Z5105 u106 106),Z1326,Z1326⟩,⟨(R u107 Z2217 107),(R Z5763 u106 106),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2908,(R Z6828 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z695 78),Z4186,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5336,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z5857 u124 124),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7192 u30 30) u75 75),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3470,(R (R Z7527 u30 30) u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4530,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R (R Z5548 u106 106) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2670,Z6294,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z274 78),Z3682,(R Z7723 u46 46),(R u78 Z274 78)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z4682 u124 124),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2047,Z5697,Z2047,Z2047⟩,⟨(R u117 Z2780 117),Z6602,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3841,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z5137,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩,⟨(R Z2267 u43 43),(R Z5779 u106 106),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u57 Z2929 57),(R Z6883 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u79 (R Z754 u75 75) 79) u95 95),Z4286,(R (R u79 (R Z754 u75 75) 79) u95 95),(R (R u79 (R Z754 u75 75) 79) u95 95)⟩,⟨Z1720,Z5366,Z1720,Z1720⟩,⟨(R (R Z2480 u46 46) u64 64),Z5958,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3211,(R (R Z7287 u46 46) u75 75),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3517,(R Z7565 u64 64),(R u4 Z150 4)⟩,⟨(R Z1044 u23 23),(R Z4563 u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1952,Z5572,Z1952,Z1952⟩,⟨Z2699,Z6370,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z341 4),Z3727,(R (R Z7753 u30 30) u64 64),(R u4 Z341 4)⟩,⟨Z1224,Z4708,Z1224,Z1224⟩,⟨Z2070,(R (R Z5714 u106 106) u124 124),Z2070,Z2070⟩,⟨(R u53 Z2820 53),(R Z6671 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,⟨Z1447,(R Z5156 u106 106),Z1447,Z1447⟩,⟨Z2342,Z5823,Z2342,Z2342⟩,⟨(R u57 Z2950 57),(R (R Z7052 u64 64) u75 75),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z833,(R Z4382 u106 106),Z833,Z833⟩,⟨Z1765,Z5392,Z1765,Z1765⟩,⟨Z2498,(R Z6026 u64 64),Z2498,Z2498⟩,⟨Z3304,(R Z7396 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3585,(R (R Z7643 u30 30) u95 95),(R u68 Z170 68)⟩,⟨Z1099,(R Z4587 u106 106),Z1099,Z1099⟩,⟨Z1976,Z5655,Z1976,Z1976⟩,⟨(R u53 Z2729 53),Z6470,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3762,(R Z7808 u46 46),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),Z4730,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z5738,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),Z6745,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4150 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1532 78),Z5181,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2401,Z5839,Z2401,Z2401⟩,⟨Z3061,(R Z7119 u95 95),Z3061,Z3061⟩⟩,⟨⟨Z888,Z4414,Z888,Z888⟩,⟨(R u4 Z1828 4),(R Z5409 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R (R Z7444 u30 30) u95 95),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R Z7502 u30 30),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R Z4502 u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1879 53),Z5535,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2622,(R Z6226 u75 75),Z2622,Z2622⟩⟩,⟨⟨Z225,Z3642,(R Z7686 u64 64),Z225⟩,⟨(R u87 Z1156 87),(R Z4664 u124 124),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2028,Z5685,Z2028,Z2028⟩,⟨(R u117 Z2752 117),(R Z6546 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z464,Z3823,Z464,Z464⟩,⟨Z1330,Z5111,Z1330,Z1330⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u123 123),(R Z5767 u106 106),(R (R u107 (R Z2238 u75 75) 107) u123 123),(R (R u107 (R Z2238 u75 75) 107) u123 123)⟩,⟨(R u57 Z2914 57),(R (R Z6839 u30 30) u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4259,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u1 Z1663 1),Z5352,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2444 107),Z5862,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7228 u30 30) u75 75),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3477,Z7543,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4542 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z5560,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2677,Z6318,Z2677,Z2677⟩⟩,⟨⟨(R Z303 u15 15),Z3690,(R (R Z7729 u46 46) u64 64),(R Z303 u15 15)⟩,⟨(R u32 Z1196 32),Z4690,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2056,Z5701,Z2056,Z2056⟩,⟨(R u117 Z2784 117),(R Z6626 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3859,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z5142,Z1394,Z1394⟩,⟨Z2295,(R (R Z5783 u106 106) u124 124),Z2295,Z2295⟩,⟨(R u121 Z2934 121),(R Z6981 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z758,Z4294,Z758,Z758⟩,⟨Z1734,(R Z5370 u124 124),Z1734,Z1734⟩,⟨Z2484,Z5974,Z2484,Z2484⟩,⟨(R Z3233 u64 64),(R Z7297 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3531,Z7576,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R Z4571 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1961,Z5576,Z1961,Z1961⟩,⟨(R Z2714 u124 124),Z6402,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3735,(R (R Z7762 u30 30) u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1244 57),Z4717,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2076,Z5726,Z2076,Z2076⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6686 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3881,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1464,(R Z5169 u124 124),Z1464,Z1464⟩,⟨Z2347,Z5827,Z2347,Z2347⟩,⟨(R u57 Z2954 57),(R Z7081 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4394,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z5396,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2502,Z6042,Z2502,Z2502⟩,⟨(R Z3314 u96 96),(R Z7410 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3594,(R Z7647 u30 30),(R u68 Z174 68)⟩,⟨Z1104,Z4630,Z1104,Z1104⟩,⟨Z1984,(R Z5660 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2735 53),Z6486,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3778,(R Z7816 u64 64),(R u1 Z392 1)⟩,⟨Z1296,Z5076,Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z5743,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2895,(R Z6783 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z683 78),Z4159,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1536 78),Z5186,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2415,(R Z5844 u124 124),Z2415,Z2415⟩,⟨(R Z3075 u64 64),(R (R Z7133 u30 30) u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z901,Z4419,Z901,Z901⟩,⟨(R u4 Z1836 4),Z5414,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,(R Z6130 u30 30),Z2576,Z2576⟩,⟨Z3357,(R (R Z7449 u30 30) u46 46),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3427,(R Z7511 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4506,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1887 53),(R Z5539 u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2639,Z6238,Z2639,Z2639⟩⟩,⟨⟨(R Z249 u14 14),Z3670,(R (R Z7696 u30 30) u64 64),(R Z249 u14 14)⟩,⟨(R u87 Z1165 87),Z4668,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2033,Z5689,Z2033,Z2033⟩,⟨(R u53 Z2756 53),(R Z6558 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3829,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1335,Z5127,Z1335,Z1335⟩,⟨Z2242,(R (R Z5771 u106 106) u124 124),Z2242,Z2242⟩,⟨(R u57 Z2919 57),(R Z6862 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4270,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1692 65),Z5357,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z5866 u124 124),Z2454,Z2454⟩,⟨Z3199,(R (R Z7247 u64 64) u75 75),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3489,(R Z7553 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z4549,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,Z5564,Z1928,Z1928⟩,⟨Z2681,Z6338,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z316 79),Z3707,(R (R Z7734 u30 30) u95 95),(R u79 Z316 79)⟩,⟨(R u32 Z1202 32),Z4695,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2060,(R Z5705 u124 124),Z2060,Z2060⟩,⟨(R u117 Z2788 117),(R Z6650 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3863,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1409,Z5147,Z1409,Z1409⟩,⟨(R Z2318 u46 46),(R (R Z5787 u106 106) u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6998 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4303 u124 124),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1741,(R Z5375 u106 106),Z1741,Z1741⟩,⟨Z2490,(R Z5990 u30 30),Z2490,Z2490⟩,⟨(R Z3258 u123 123),(R Z7342 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3548,(R (R Z7588 u30 30) u95 95),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R Z4576 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5580,Z1966,Z1966⟩,⟨(R Z2718 u124 124),(R Z6434 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3741,(R (R Z7767 u30 30) u64 64),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4721 u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2080,Z5730,Z2080,Z2080⟩,⟨(R u117 Z2846 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3885,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1472 u30 30),Z5173,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2382,Z5831,Z2382,Z2382⟩,⟨(R u121 Z2979 121),(R Z7091 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z871,Z4400,Z871,Z871⟩,⟨Z1803,(R Z5400 u124 124),Z1803,Z1803⟩,⟨Z2506,(R Z6062 u30 30),Z2506,Z2506⟩,⟨Z3319,Z7428,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3614,(R (R Z7651 u30 30) u64 64),(R u1 Z181 1)⟩,⟨Z1115,(R Z4638 u124 124),Z1115,Z1115⟩,⟨Z2000,(R Z5665 u106 106),Z2000,Z2000⟩,⟨(R u117 Z2739 117),Z6510,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3784,(R Z7836 u64 64),(R u1 Z404 1)⟩,⟨(R Z1311 u30 30),Z5081,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2145,(R Z5747 u124 124),Z2145,Z2145⟩,⟨Z2900,Z6801,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z687 78),Z4173,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1546 78),(R Z5191 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u79 Z2431 79),Z5848,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7157 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z914,(R Z4475 u106 106),Z914,Z914⟩,⟨(R u68 Z1851 68),Z5521,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2601,Z6162,Z2601,Z2601⟩,⟨Z3375,(R (R Z7460 u64 64) u95 95),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3384,Z7472,(R u1 Z11 1)⟩,⟨(R Z941 u27 27),Z4488,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1860 68),Z5527,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2609,(R Z6178 u75 75),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z206 65),Z3620,(R Z7672 u64 64),(R u65 Z206 65)⟩,⟨Z1121,Z4646,Z1121,Z1121⟩,⟨Z2010,(R Z5670 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2744 117),Z6526,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3799,(R (R Z7845 u46 46) u64 64),(R u65 Z431 65)⟩,⟨Z1317,Z5087,Z1317,Z1317⟩,⟨(R Z2161 u46 46),Z5752,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2905,(R Z6819 u30 30),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z692 78),(R Z4179 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1614 32),Z5332,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u79 Z2437 79),Z5853,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7171 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3445,(R Z7523 u30 30),Z35⟩,⟨(R u4 Z986 4),(R Z4514 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),(R Z5545 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2666,Z6262,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z263 78),Z3677,(R Z7717 u64 64),(R u78 Z263 78)⟩,⟨(R u87 Z1178 87),Z4674,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2042,Z5694,Z2042,Z2042⟩,⟨(R u53 Z2761 53),(R (R Z6597 u64 64) u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),Z3835,(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨Z1340,Z5134,Z1340,Z1340⟩,⟨Z2258,(R (R Z5776 u106 106) u124 124),Z2258,Z2258⟩,⟨(R u57 Z2926 57),(R Z6878 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4282,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z5362,Z1712,Z1712⟩,⟨(R (R Z2475 u46 46) u64 64),Z5871,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3207,(R (R Z7271 u64 64) u75 75),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3500,(R Z7560 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4558 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),(R Z5569 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2693,Z6354,Z2693,Z2693⟩⟩,⟨⟨Z334,Z3715,(R (R (R Z7740 u30 30) u64 64) u95 95),Z334⟩,⟨(R u87 Z1215 87),Z4705,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2066,(R Z5711 u106 106),Z2066,Z2066⟩,⟨(R u53 Z2809 53),Z6666,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z595 u75 75),Z3874,(R Z595 u75 75),(R Z595 u75 75)⟩,⟨(R u91 Z1422 91),(R Z5153 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2323,(R Z5820 u124 124),Z2323,Z2323⟩,⟨(R u57 Z2947 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4311,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5381 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2495,Z6010,Z2495,Z2495⟩,⟨Z3292,(R Z7387 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3568,(R Z7639 u46 46),(R u68 Z167 68)⟩,⟨Z1082,(R Z4584 u106 106),Z1082,Z1082⟩,⟨Z1973,(R Z5585 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2726 53),(R Z6456 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3759,(R (R Z7795 u64 64) u95 95),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4727 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2091 57),(R Z5735 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,(R Z6730 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z639 79),Z4142,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1498,Z5178,Z1498,Z1498⟩,⟨(R u78 Z2390 78),(R Z5836 u124 124),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 Z3010 57),(R Z7109 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z882,(R Z4410 u124 124),Z882,Z882⟩,⟨(R u4 Z1822 4),(R Z5405 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6086 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3337,Z7439,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R (R Z7485 u46 46) u64 64),(R u1 Z18 1)⟩,⟨(R u91 Z952 91),Z4494,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨Z2618,(R Z6206 u75 75),Z2618,Z2618⟩⟩,⟨⟨(R u65 Z214 65),Z3635,(R Z7681 u64 64),(R u65 Z214 65)⟩,⟨Z1126,Z4655,Z1126,Z1126⟩,⟨Z2025,Z5682,Z2025,Z2025⟩,⟨(R u117 Z2749 117),(R (R Z6534 u30 30) u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z456,Z3806,Z456,Z456⟩,⟨Z1327,Z5107,Z1327,Z1327⟩,⟨(R u107 Z2220 107),(R Z5764 u106 106),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z2909,(R Z6829 u30 30),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z696 78),Z4187,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5337 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2441,Z5859,Z2441,Z2441⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7201 u64 64) u75 75),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3471,(R (R Z7530 u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4532,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1911 117),(R Z5549 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2671,Z6302,Z2671,Z2671⟩⟩,⟨⟨Z277,Z3684,(R Z7726 u64 64),Z277⟩,⟨Z1182,Z4686,Z1182,Z1182⟩,⟨Z2052,Z5698,Z2052,Z2052⟩,⟨(R u117 Z2781 117),Z6606,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3854,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z5138 u106 106),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u107 Z2273 107),(R (R Z5780 u106 106) u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u121 Z2931 121),(R (R Z6916 u64 64) u75 75),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4287,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1724,Z5367,Z1724,Z1724⟩,⟨Z2481,(R Z5962 u75 75),Z2481,Z2481⟩,⟨Z3230,(R (R (R Z7289 u46 46) u64 64) u75 75),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3527,(R Z7566 u64 64),(R u4 Z153 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4564 u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1954,Z5573,Z1954,Z1954⟩,⟨Z2704,(R Z6386 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z345 4),Z3729,(R (R Z7755 u30 30) u46 46),(R u4 Z345 4)⟩,⟨(R Z1234 u96 96),(R Z4710 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2071,(R Z5715 u106 106),Z2071,Z2071⟩,⟨(R u117 Z2833 117),(R Z6674 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3878,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1458,Z5165,Z1458,Z1458⟩,⟨Z2344,Z5824,Z2344,Z2344⟩,⟨(R u57 Z2951 57),(R Z7067 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4384 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z5393,Z1771,Z1771⟩,⟨Z2499,(R Z6028 u64 64),Z2499,Z2499⟩,⟨(R Z3311 u124 124),(R Z7397 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3589,(R Z7644 u30 30),(R u68 Z171 68)⟩,⟨(R Z1100 u30 30),Z4622,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,Z5656,Z1977,Z1977⟩,⟨(R u53 Z2731 53),Z6474,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z384,Z3763,(R Z7812 u46 46),Z384⟩,⟨Z1288,Z4731,Z1288,Z1288⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5740 u124 124),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z2884 u64 64),(R Z6747 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4151 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1533,Z5182,Z1533,Z1533⟩,⟨Z2403,(R Z5840 u124 124),Z2403,Z2403⟩,⟨Z3072,(R Z7124 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z895,Z4415,Z895,Z895⟩,⟨(R u4 Z1831 4),Z5411,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6110,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,(R Z7445 u30 30),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z7504,(R u65 Z24 65)⟩,⟨(R u91 (R u87 Z961 87) 91),(R Z4503 u124 124),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R u53 Z1881 53),Z5536,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2623,(R (R Z6230 u64 64) u75 75),Z2623,Z2623⟩⟩,⟨⟨Z228,Z3645,(R Z7687 u64 64),Z228⟩,⟨(R u87 Z1158 87),Z4665,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2029,Z5686,Z2029,Z2029⟩,⟨Z2753,(R Z6550 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R Z465 u14 14),Z3826,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1331,(R Z5112 u124 124),Z1331,Z1331⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u123 123),(R Z5768 u106 106),(R (R u107 (R Z2239 u75 75) 107) u123 123),(R (R u107 (R Z2239 u75 75) 107) u123 123)⟩,⟨(R u57 Z2916 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4265,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u1 Z1672 1),(R Z5353 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 (R u79 Z2445 79) 107),(R Z5863 u124 124),(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7234 u46 46) u75 75),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3481,(R Z7545 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4544 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1919,Z5561,Z1919,Z1919⟩,⟨Z2678,Z6326,Z2678,Z2678⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3691,(R Z7731 u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨(R u32 Z1197 32),Z4691,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2057,(R Z5702 u124 124),Z2057,Z2057⟩,⟨(R u117 Z2785 117),Z6634,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3860,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1405 32),Z5144,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2308,(R Z5784 u106 106),Z2308,Z2308⟩,⟨(R u121 Z2939 121),(R Z6988 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4298,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1735,Z5371,Z1735,Z1735⟩,⟨Z2485,Z5978,Z2485,Z2485⟩,⟨(R Z3234 u64 64),(R Z7306 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3533,(R Z7577 u64 64),(R u68 Z159 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4573 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1963,Z5577,Z1963,Z1963⟩,⟨Z2715,(R Z6410 u30 30),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z352 4),Z3737,(R (R Z7763 u30 30) u46 46),(R u4 Z352 4)⟩,⟨(R u57 Z1245 57),Z4718,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2077,Z5727,Z2077,Z2077⟩,⟨(R u117 Z2843 117),(R Z6690 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3882,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1469 u30 30),Z5170,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2376,Z5828,Z2376,Z2376⟩,⟨(R u57 Z2955 57),(R Z7085 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z859,Z4395,Z859,Z859⟩,⟨(R u107 Z1796 107),Z5397,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2503,Z6046,Z2503,Z2503⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7413 u30 30),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z175,Z3595,(R (R Z7648 u30 30) u46 46),Z175⟩,⟨Z1105,Z4633,Z1105,Z1105⟩,⟨Z1985,Z5661,Z1985,Z1985⟩,⟨(R u53 Z2736 53),(R Z6490 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3780,(R Z7817 u64 64),(R u1 Z395 1)⟩,⟨Z1302,Z5077,Z1302,Z1302⟩,⟨(R u121 Z2128 121),(R Z5744 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2896,Z6787,Z2896,Z2896⟩⟩,⟨⟨(R u78 Z684 78),Z4162,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1543 78),(R Z5187 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2426 u15 15) u43 43),Z5845,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨(R Z3077 u64 64),(R (R Z7136 u30 30) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z908,Z4420,Z908,Z908⟩,⟨(R u4 Z1837 4),(R Z5415 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,Z6138,Z2581,Z2581⟩,⟨Z3359,(R Z7451 u30 30),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3428,(R Z7512 u30 30),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4507,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1888 53),Z5540,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2649,Z6246,Z2649,Z2649⟩⟩,⟨⟨(R Z250 u14 14),Z3671,(R (R Z7701 u46 46) u95 95),(R Z250 u14 14)⟩,⟨(R u87 Z1167 87),Z4669,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2034,(R Z5690 u124 124),Z2034,Z2034⟩,⟨(R u53 Z2757 53),(R Z6562 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3830,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1336,(R Z5128 u106 106),Z1336,Z1336⟩,⟨Z2253,(R Z5772 u106 106),Z2253,Z2253⟩,⟨(R u57 Z2920 57),(R Z6873 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4271,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1694 65),Z5358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z5867 u124 124),Z2459,Z2459⟩,⟨Z3200,(R (R (R Z7248 u30 30) u75 75) u95 95),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3491,Z7554,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4550,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z5565,Z1937,Z1937⟩,⟨Z2684,Z6342,Z2684,Z2684⟩⟩,⟨⟨(R u87 Z317 87),Z3708,(R (R Z7735 u30 30) u95 95),(R u87 Z317 87)⟩,⟨(R Z1205 u23 23),(R Z4698 u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2061,(R Z5706 u124 124),Z2061,Z2061⟩,⟨(R u117 Z2789 117),Z6654,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3864,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1410,(R Z5149 u106 106),Z1410,Z1410⟩,⟨(R Z2319 u46 46),(R Z5788 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z2943 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4304 u124 124),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1744,(R Z5376 u106 106),Z1744,Z1744⟩,⟨Z2491,(R Z5994 u95 95),Z2491,Z2491⟩,⟨(R (R Z3259 u95 95) u123 123),(R Z7352 u64 64),(R (R Z3259 u95 95) u123 123),(R (R Z3259 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3550,(R (R Z7596 u30 30) u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R Z4578 u106 106) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R Z5581 u124 124),Z1968,Z1968⟩,⟨(R u53 Z2721 53),Z6442,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3750,(R (R Z7768 u30 30) u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R Z4722 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2081,Z5731,Z2081,Z2081⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6702,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3886,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,Z5174,Z1473,Z1473⟩,⟨(R u78 Z2383 78),(R Z5832 u124 124),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z2981 121),Z7092,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z873,Z4401,Z873,Z873⟩,⟨(R u107 Z1805 107),Z5401,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2507,Z6070,Z2507,Z2507⟩,⟨Z3321,Z7429,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3615,(R (R Z7656 u46 46) u95 95),(R u1 Z186 1)⟩,⟨Z1116,(R Z4640 u124 124),Z1116,Z1116⟩,⟨Z2001,(R Z5666 u106 106),Z2001,Z2001⟩,⟨(R u117 Z2740 117),Z6514,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3786,(R Z7838 u46 46),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),Z5082,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2151,Z5748,Z2151,Z2151⟩,⟨Z2901,(R Z6802 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z688 78),Z4174,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1548 u96 96),Z5192,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u107 Z2432 107),Z5849,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z915,Z4481,Z915,Z915⟩,⟨(R u68 Z1853 68),(R Z5522 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2602,(R Z6166 u64 64),Z2602,Z2602⟩,⟨Z3376,Z7461,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3385,(R Z7478 u64 64),(R u1 Z12 1)⟩,⟨(R (R Z942 u23 23) u27 27),Z4490,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u68 Z1862 68),Z5528,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2610,(R Z6182 u75 75),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z207 65),Z3621,(R Z7674 u46 46),(R u65 Z207 65)⟩,⟨Z1123,Z4647,Z1123,Z1123⟩,⟨Z2012,(R Z5671 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2745 117),(R Z6529 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z436 u75 75),Z3801,(R Z7847 u64 64),(R Z436 u75 75)⟩,⟨Z1319,Z5103,Z1319,Z1319⟩,⟨(R Z2162 u46 46),(R Z5761 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2906,Z6823,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z693 78),Z4182,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1623 32),Z5333,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u107 Z2438 107),(R Z5854 u124 124),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3446,(R Z7525 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4526,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),(R Z5546 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2667,(R Z6278 u46 46),Z2667,Z2667⟩⟩,⟨⟨(R u78 Z268 78),Z3679,(R Z7719 u46 46),(R u78 Z268 78)⟩,⟨(R (R u87 Z1179 87) u95 95),Z4676,(R (R u87 Z1179 87) u95 95),(R (R u87 Z1179 87) u95 95)⟩,⟨Z2044,(R Z5695 u124 124),Z2044,Z2044⟩,⟨(R u53 Z2762 53),(R (R Z6598 u64 64) u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z546,Z3837,Z546,Z546⟩,⟨(R u91 Z1369 91),(R Z5135 u124 124),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2261,(R Z5777 u106 106),Z2261,Z2261⟩,⟨(R u57 Z2927 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u79 (R Z752 u75 75) 79) u95 95),Z4283,(R (R u79 (R Z752 u75 75) 79) u95 95),(R (R u79 (R Z752 u75 75) 79) u95 95)⟩,⟨Z1717,(R Z5363 u106 106),Z1717,Z1717⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5872 u124 124),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3208,(R (R Z7282 u64 64) u75 75),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3501,(R Z7561 u46 46),(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),(R Z4559 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1949 u46 46),Z5570,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2695,Z6358,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z335 4),Z3725,(R (R Z7744 u30 30) u46 46),(R u4 Z335 4)⟩,⟨(R u87 Z1218 87),Z4706,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2067,(R Z5712 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2817 53),(R Z6669 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,⟨(R u91 Z1423 91),(R (R Z5154 u106 106) u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,Z5821,Z2325,Z2325⟩,⟨(R u57 Z2948 57),(R Z7035 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4312,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),Z5390,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2496,(R Z6014 u46 46),Z2496,Z2496⟩,⟨Z3293,(R Z7391 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3569,Z7641,(R u68 Z168 68)⟩,⟨Z1088,(R Z4585 u106 106),Z1088,Z1088⟩,⟨Z1974,Z5586,Z1974,Z1974⟩,⟨(R u53 Z2727 53),(R Z6458 u95 95),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3760,(R (R Z7796 u64 64) u95 95),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4728 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2093 57),Z5736,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2880 u64 64),Z6734,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4146,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1499 u95 95),Z5179,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u78 Z2394 78),Z5837,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3024 u27 27) u43 43),(R Z7114 u46 46),(R (R Z3024 u27 27) u43 43),(R (R Z3024 u27 27) u43 43)⟩⟩,⟨⟨Z885,(R Z4412 u124 124),Z885,Z885⟩,⟨(R u4 Z1825 4),Z5407,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6094,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3339,(R Z7440 u46 46),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R Z7487 u64 64),(R u65 Z20 65)⟩,⟨(R u91 (R u87 Z954 87) 91),Z4498,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R u53 Z1874 53),(R Z5532 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2620,(R Z6214 u75 75),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z218 65),Z3637,(R Z7683 u46 46),(R u65 Z218 65)⟩,⟨Z1127,Z4658,Z1127,Z1127⟩,⟨Z2026,Z5683,Z2026,Z2026⟩,⟨(R u117 Z2750 117),(R (R Z6536 u30 30) u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3808,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1328,Z5108,Z1328,Z1328⟩,⟨(R u107 Z2226 107),(R (R Z5765 u106 106) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2910,(R Z6835 u46 46),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z697 78),Z4188,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5338,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u79 Z2442 79),(R Z5860 u124 124),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7220 u75 75),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3472,Z7541,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4534,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R Z5550 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2674,Z6306,Z2674,Z2674⟩⟩,⟨⟨Z281,Z3686,(R Z7727 u46 46),Z281⟩,⟨(R u32 Z1193 32),Z4688,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2053,(R Z5699 u124 124),Z2053,Z2053⟩,⟨(R u117 Z2782 117),(R Z6614 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3855,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z5140,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩,⟨(R u107 Z2275 107),(R Z5781 u106 106),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u121 Z2932 121),(R Z6945 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u79 (R Z756 u75 75) 79) u95 95),Z4288,(R (R u79 (R Z756 u75 75) 79) u95 95),(R (R u79 (R Z756 u75 75) 79) u95 95)⟩,⟨Z1726,Z5368,Z1726,Z1726⟩,⟨Z2482,Z5966,Z2482,Z2482⟩,⟨Z3231,(R (R Z7291 u64 64) u75 75),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3528,Z7567,(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R Z4566 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z5574 u124 124),Z1957,Z1957⟩,⟨Z2705,Z6394,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z346 4),Z3732,(R (R Z7758 u30 30) u64 64),(R u4 Z346 4)⟩,⟨Z1235,(R Z4712 u124 124),Z1235,Z1235⟩,⟨Z2072,(R Z5716 u106 106),Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z6678,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3879,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1459,Z5166,Z1459,Z1459⟩,⟨Z2345,(R Z5825 u124 124),Z2345,Z2345⟩,⟨(R u57 Z2952 57),(R Z7072 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4390,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),(R Z5394 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2500,Z6030,Z2500,Z2500⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7401 u30 30),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3591,(R Z7645 u30 30),(R u68 Z172 68)⟩,⟨(R Z1101 u30 30),Z4624,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1978,Z5658,Z1978,Z1978⟩,⟨(R u53 Z2732 53),(R Z6477 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z3775,(R Z7813 u46 46),Z387⟩,⟨Z1290,Z4732,Z1290,Z1290⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5741,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z2885 u64 64),(R (R Z6763 u64 64) u75 75),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4157,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1534 78),Z5183,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2404,Z5842,Z2404,Z2404⟩,⟨(R Z3073 u64 64),(R Z7127 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z897,Z4417,Z897,Z897⟩,⟨(R u4 Z1833 4),(R Z5412 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,Z6122,Z2560,Z2560⟩,⟨Z3353,(R Z7446 u30 30),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R Z7508 u46 46),(R u65 Z26 65)⟩,⟨Z970,(R Z4504 u124 124),Z970,Z970⟩,⟨(R u53 Z1883 53),Z5537,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2634,(R (R Z6232 u64 64) u75 75),Z2634,Z2634⟩⟩,⟨⟨Z238,Z3647,(R (R Z7688 u30 30) u95 95),Z238⟩,⟨(R u87 Z1161 87),Z4666,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2030,Z5687,Z2030,Z2030⟩,⟨(R u53 Z2754 53),(R (R Z6553 u30 30) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3827,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1333,Z5113,Z1333,Z1333⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u123 123),(R Z5769 u106 106),(R (R u107 (R Z2240 u75 75) 107) u123 123),(R (R u107 (R Z2240 u75 75) 107) u123 123)⟩,⟨(R u57 Z2917 57),(R (R Z6855 u64 64) u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4266,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1680,Z5355,Z1680,Z1680⟩,⟨(R u107 (R u79 Z2446 79) 107),Z5864,(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,⟨Z3197,(R (R Z7237 u64 64) u75 75),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3483,(R Z7551 u64 64),Z88⟩,⟨(R u68 Z1010 68),Z4546,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z5562,Z1924,Z1924⟩,⟨Z2679,Z6330,Z2679,Z2679⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3692,(R Z7732 u64 64),(R (R Z307 u15 15) u23 23)⟩,⟨Z1198,Z4692,Z1198,Z1198⟩,⟨Z2058,Z5703,Z2058,Z2058⟩,⟨(R u117 Z2786 117),(R Z6638 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3861,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1406 32),(R Z5145 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2313,(R Z5785 u106 106),Z2313,Z2313⟩,⟨(R u121 Z2940 121),(R Z6991 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4301 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1736,Z5372,Z1736,Z1736⟩,⟨Z2486,Z5982,Z2486,Z2486⟩,⟨(R Z3235 u64 64),(R Z7328 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3534,(R Z7584 u46 46),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4574 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1964,(R Z5578 u124 124),Z1964,Z1964⟩,⟨(R Z2716 u124 124),Z6418,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3738,(R (R Z7764 u30 30) u46 46),(R u4 Z353 4)⟩,⟨(R u57 Z1253 57),Z4719,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2078,Z5728,Z2078,Z2078⟩,⟨(R u117 Z2844 117),(R Z6694 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3883,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1470 u30 30),Z5171,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2377,(R Z5829 u124 124),Z2377,Z2377⟩,⟨(R u57 Z2956 57),Z7087,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z864,Z4396,Z864,Z864⟩,⟨(R u107 Z1799 107),Z5398,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2504,Z6050,Z2504,Z2504⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7419 u46 46),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3596,(R Z7649 u30 30),(R u1 Z176 1)⟩,⟨Z1113,Z4634,Z1113,Z1113⟩,⟨Z1986,Z5662,Z1986,Z1986⟩,⟨(R u117 Z2737 117),(R Z6494 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3782,(R (R Z7829 u46 46) u64 64),(R u1 Z396 1)⟩,⟨(R Z1309 u30 30),(R Z5078 u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2138,Z5745,Z2138,Z2138⟩,⟨Z2897,(R Z6792 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z685 78),Z4166,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1544,Z5189,Z1544,Z1544⟩,⟨(R u107 Z2428 107),Z5846,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R Z3078 u64 64),(R (R Z7144 u64 64) u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z911,Z4470,Z911,Z911⟩,⟨(R u4 Z1838 4),(R Z5416 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2582,Z6150,Z2582,Z2582⟩,⟨Z3372,(R (R Z7452 u30 30) u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3430,(R Z7518 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4509,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),Z5541,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2660 u123 123),Z6250,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z253 u14 14),Z3672,(R (R Z7704 u64 64) u95 95),(R Z253 u14 14)⟩,⟨(R u87 Z1174 87),Z4670,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2035,Z5691,Z2035,Z2035⟩,⟨(R u53 Z2758 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3831,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1337,Z5130,Z1337,Z1337⟩,⟨Z2254,(R Z5773 u106 106),Z2254,Z2254⟩,⟨(R u57 Z2921 57),(R Z6874 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4274 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1698 65),Z5359,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z5868,Z2461,Z2461⟩,⟨Z3204,(R (R Z7251 u30 30) u75 75),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,(R Z7556 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z4551,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1943,Z5566,Z1943,Z1943⟩,⟨Z2689,(R Z6345 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3710,(R (R Z7736 u30 30) u95 95),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1209 87),(R Z4699 u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2062,Z5707,Z2062,Z2062⟩,⟨Z2806,(R Z6657 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z589 68),Z3866,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1412 32),(R Z5150 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2320 u46 46),Z5817,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z2944 121),(R (R Z7008 u64 64) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4306,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1750,(R Z5378 u106 106),Z1750,Z1750⟩,⟨Z2492,Z5998,Z2492,Z2492⟩,⟨(R (R Z3260 u95 95) u123 123),(R (R Z7353 u30 30) u95 95),(R (R Z3260 u95 95) u123 123),(R (R Z3260 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3563,(R Z7622 u64 64),(R u68 Z164 68)⟩,⟨Z1076,(R Z4581 u106 106),Z1076,Z1076⟩,⟨Z1970,Z5582,Z1970,Z1970⟩,⟨(R u53 Z2722 53),(R Z6446 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3756,(R (R Z7783 u46 46) u95 95),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z4723 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2082,Z5732,Z2082,Z2082⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6706 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3967,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1495 u95 95),(R Z5175 u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u78 Z2384 78),Z5833,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7094 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z875,Z4402,Z875,Z875⟩,⟨(R u107 Z1808 107),Z5402,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6074,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,(R Z7430 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3617,(R (R Z7659 u64 64) u95 95),(R u1 Z192 1)⟩,⟨Z1117,Z4641,Z1117,Z1117⟩,⟨Z2004,(R Z5667 u106 106),Z2004,Z2004⟩,⟨(R u117 Z2741 117),(R Z6517 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3787,(R (R Z7839 u46 46) u64 64),(R u65 Z421 65)⟩,⟨(R Z1314 u30 30),Z5083,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2157 u46 46),Z5749,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2902,Z6803,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z689 78),Z4175,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1557 32),Z5328,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u107 Z2433 107),(R Z5850 u124 124),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7166 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z916,Z4482,Z916,Z916⟩,⟨(R u68 Z1854 68),Z5524,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2606,(R Z6168 u64 64),Z2606,Z2606⟩,⟨Z3378,(R Z7464 u46 46),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41159 ok41159)
