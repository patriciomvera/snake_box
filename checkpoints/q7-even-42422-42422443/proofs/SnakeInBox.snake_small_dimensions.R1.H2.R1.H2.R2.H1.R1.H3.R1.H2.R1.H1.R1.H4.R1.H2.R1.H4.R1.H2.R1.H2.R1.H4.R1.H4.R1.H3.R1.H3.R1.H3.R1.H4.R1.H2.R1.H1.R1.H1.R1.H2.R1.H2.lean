import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s28600 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 112159112134684) (lf 114362363281476) (lf 286731)) (node (lf 15637881001) (lf 126452897923174) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 1008905281033994292) (lf 14430134419) (lf 14430134419)) (node (lf 1007667) (lf 1022431477239513148) (lf 1007667) (lf 1007667))) (node (node (lf 11476770955) (lf 94567060717612) (lf 11476770955) (lf 11476770955)) (node (lf 837768498751226002) (lf 1116994970222805020) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794139) (lf 9298122885732774887482) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933528) (lf 81373390077966) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 125353251864630) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 981879282806997036) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321377) (lf 1135043453861691470) (lf 15101321377) (lf 15101321377)) (node (lf 3440941) (lf 6936804515414115024916) (lf 3440941) (lf 3440941))) (node (node (lf 1812127759) (lf 138546787237893) (lf 1812127759) (lf 1812127759)) (node (lf 15638077641) (lf 9150422825756193669166) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 1130525561790906382) (lf 892971) (lf 892971)) (node (lf 3457381) (lf 127553684439066) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 136348368306204) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 94563234840604) (lf 12550758539) (lf 12550758539)) (node (lf 1098997070428668052) (lf 1135009369000722486) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1859795) (lf 5682263784414951669772) (lf 1859795) (lf 1859795))) (node (node (lf 918813498284261508) (lf 1026916379263352837) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 981902372551442460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101288653) (lf 9298194943326812946490) (lf 15101288653) (lf 15101288653)) (node (lf 14020088513050675347516) (lf 87970459942926) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893717) (lf 981886979388424197) (lf 5972893717) (lf 5972893717)) (node (lf 12617973920) (lf 918828887218683948) (lf 12617973920) (lf 12617973920)) (node (lf 107598678076773038304280644) (lf 8486511200076538052698) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 6936669408524805292054) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 117656670683222) (lf 2617548835) (lf 2617548835)) (node (lf 12248998395249496195084) (lf 1026916381008625710) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958059) (lf 1130525562327777302) (lf 1958059) (lf 1958059)) (node (lf 3539307) (lf 8191201133424225517600) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 837764092583575557) (lf 1237127) (lf 1237127)) (node (lf 1062952877763674276) (lf 1008901980485435420) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804250415303) (lf 119855223881782) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072821) (lf 84671790792716) (lf 2072821) (lf 2072821))) (node (node (lf 2214731789) (lf 918833285130780677) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289616048152) (lf 1117018059967332380) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701903) (lf 8486484170782192386124) (lf 69825498701903) (lf 69825498701903)) (node (lf 3383707) (lf 7969840194643703595022) (lf 3383707) (lf 3383707))) (node (node (lf 3959660571) (lf 112155421147141) (lf 3959660571) (lf 3959660571)) (node (lf 15369543875) (lf 963864886713696300) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 9298185957018279116896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309885) (lf 108861718052886) (lf 3309885) (lf 3309885))) (node (node (lf 125906229502117) (lf 1026943867054456837) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707800064226900869260) (lf 837768491972378676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941709) (lf 1022435873407041568) (lf 1941709) (lf 1941709)) (node (lf 3473789) (lf 101166076067876) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1646727) (lf 1026915279751708677) (lf 1646727) (lf 1646727)) (node (lf 130853629149326) (lf 1135006070465789980) (lf 130853629149326) (lf 130853629149326)) (node (lf 12691900407449987498008) (lf 8265060181606887161914) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712130791) (lf 9395634188) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1135006071070359604) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 9150368781461153497132) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269373654) (lf 1008923970718318670) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440925) (lf 7674539170375017906196) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 1135019265209892940) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286983) (lf 9298194935630231552044) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 1022401787203895308) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490135) (lf 91269800181786) (lf 3490135) (lf 3490135))) (node (node (lf 1384489) (lf 1035953267547095140) (lf 1384489) (lf 1384489)) (node (lf 14027432137) (lf 1035926877187457076) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 15235072038) (lf 16040911023) (lf 16040911023)) (node (lf 9060728837) (lf 12348489776) (lf 9060728837) (lf 9060728837))))) (node (node (node (node (lf 1204357) (lf 117656804573212) (lf 118761215164496) (lf 1204357)) (node (lf 3959808043) (lf 136347898544133) (lf 3959808043) (lf 3959808043)) (node (lf 14564352197) (lf 9150620987438333214772) (lf 14564352197) (lf 14564352197)) (node (lf 111830139851395718072385586) (lf 15235481688) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624270987) (lf 95666571755566) (lf 13624270987) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 1026932871938015260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765696389844703002650) (lf 8486484160886587736122) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1121531562716496056) (lf 6124994650483552600078) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 118207768879251) (lf 136347495350277) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091067) (lf 1135001672419295276) (lf 16980091067) (lf 16980091067)) (node (lf 15101272225) (lf 9150566962934502342742) (lf 15101272225) (lf 15101272225)) (node (lf 3408175) (lf 7969840197942238478356) (lf 3408175) (lf 3408175))) (node (node (lf 1288081172622163990) (lf 8926511182) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 6107537483) (lf 9150503890549486485550) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 15234924564) (lf 811083) (lf 811083)) (node (lf 3408231) (lf 8560289133987883630618) (lf 3408231) (lf 3408231)))) (node (node (node (lf 303109) (lf 138546786828295) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 1026915279751708700) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1008918473160097846) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 81373255860236) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1116988373152940037) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 117656200593436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843405) (lf 1135009369135480890) (lf 1843405) (lf 1843405)) (node (lf 8523849849) (lf 6125057700878335901710) (lf 8523849849) (lf 8523849849))) (node (node (lf 10268893333) (lf 1026922976333217797) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 9150503889449974857772) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 8486529214475047567450) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 87970996813846) (lf 3473719) (lf 3473719))) (node (node (lf 11476983971) (lf 1008926172358901850) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531337228) (lf 1116988373556199470) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056363) (lf 1022420479841370138) (lf 2056363) (lf 2056363)) (node (lf 3391859) (lf 118757993938976) (lf 3391859) (lf 3391859)))) (node (node (node (lf 139269) (lf 918828887084204037) (lf 139269) (lf 139269)) (node (lf 1062952877763625100) (lf 1135002771930857500) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609976533143) (lf 1135030259721961526) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007221) (lf 6936696424625011425292) (lf 2007221) (lf 2007221))) (node (node (lf 5436088337) (lf 981883683739484212) (lf 5436088337) (lf 5436088337)) (node (lf 136901614280857) (lf 1135033558256893980) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451415) (lf 8412724216084984234060) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 114358739402766) (lf 3260681) (lf 3260681))) (node (node (lf 3959644171) (lf 981896874993221637) (lf 3959644171) (lf 3959644171)) (node (lf 1630279) (lf 9150566939844758159404) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 1035951068054077536) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375437) (lf 8191246163922941165590) (lf 3375437) (lf 3375437))) (node (node (lf 8412526040113556504708) (lf 1035951068523839584) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 52232104534087) (lf 8412553066105004310580) (lf 52232104534087) (lf 52232104534087)) (node (lf 15906676909) (lf 1022420480512458788) (lf 15906676909) (lf 15906676909)) (node (lf 3383707) (lf 114360215797796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646725) (lf 1035922481221517356) (lf 1646725) (lf 1646725)) (node (lf 11215841098488869093392) (lf 5234933788) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272279) (lf 9298077849736501100602) (lf 15101272279) (lf 15101272279)) (node (lf 2039929) (lf 7674692288364302270476) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 102263507337270) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 7527082324569524437036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 117656200593486) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 87970862596116) (lf 3408159) (lf 3408159))) (node (node (lf 33537319477269) (lf 117653516173317) (lf 33537319477269) (lf 33537319477269)) (node (lf 7047028805) (lf 1135001672554086444) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 1022439170599796748) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293529) (lf 101165404979226) (lf 3293529) (lf 3293529))) (node (node (lf 7046766631) (lf 1135032458745249797) (lf 7046766631) (lf 7046766631)) (node (lf 15101206673) (lf 8486466143189543338036) (lf 15101206673) (lf 15101206673)) (node (lf 15973843176) (lf 1022435873809694758) (lf 15973843176) (lf 15973843176)) (node (lf 95666437472284) (lf 14898937904) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 1204359) (lf 123154228576284) (lf 8191327260602071187536) (lf 1204359)) (node (lf 11745468587) (lf 138547391611004) (lf 11745468587) (lf 11745468587)) (node (lf 1777861) (lf 1116991672091082804) (lf 1777861) (lf 1777861)) (node (lf 2007251) (lf 1022435875957178438) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 95662746484741) (lf 1155085) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 112158642372636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967070931) (lf 8486511182484352008250) (lf 14967070931) (lf 14967070931)) (node (lf 1040507) (lf 7969669057857863204878) (lf 1040507) (lf 1040507))) (node (node (lf 117657878806662) (lf 138547525812278) (lf 117657878806662) (lf 117657878806662)) (node (lf 12685058221) (lf 7896044227642150830124) (lf 12685058221) (lf 12685058221)) (node (lf 827491) (lf 9150593984532266614870) (lf 827491) (lf 827491)) (node (lf 3211569) (lf 114359142055956) (lf 3211569) (lf 3211569))) (node (node (lf 2214830105) (lf 981902375571374166) (lf 2214830105) (lf 2214830105)) (node (lf 13758980235) (lf 95665967972398) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 1022408384944848918) (lf 1958125) (lf 1958125)) (node (lf 3539303) (lf 6789149504627947126816) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1351813) (lf 8455946247) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 94566456066076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151126) (lf 136347495546934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 5903633720499123699724) (lf 8389566565) (lf 8389566565))) (node (node (lf 79174434898054) (lf 1135002772535476270) (lf 79174434898054) (lf 79174434898054)) (node (lf 11437512781245968695334) (lf 1135026961187029020) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1826911) (lf 1135019264605536332) (lf 1826911) (lf 1826911)) (node (lf 211114555015264) (lf 846754799298150414) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 10805780629) (lf 1116994970222804997) (lf 10805780629) (lf 10805780629)) (node (lf 14161600707) (lf 1026915279751987244) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 9150621008329054142554) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309881) (lf 90170020102166) (lf 3309881) (lf 3309881))) (node (node (lf 55528894308389) (lf 1117012562409111557) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027432133) (lf 963869282075590708) (lf 14027432133) (lf 14027432133)) (node (lf 8389501029) (lf 1022407286104293408) (lf 8389501029) (lf 8389501029)) (node (lf 3252619) (lf 7969930276531855818784) (lf 3252619) (lf 3252619)))) (node (node (node (lf 598033) (lf 963864887183458348) (lf 598033) (lf 598033)) (node (lf 11142328842871013457958) (lf 918833285130780700) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8191327264458147414166) (lf 1135033558256894006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 8191075021639542636556) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940559) (lf 1026919680013271092) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 138546921832476) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 8486529206778466173004) (lf 8523604059) (lf 8523604059)) (node (lf 3260685) (lf 8191327224318187470862) (lf 3260685) (lf 3260685))) (node (node (lf 102264984453258) (lf 1008918475643289676) (lf 102264984453258) (lf 102264984453258)) (node (lf 127008023044291) (lf 8486511174787770613804) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 9298194966416557129828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359055) (lf 6936696432321592819738) (lf 3359055) (lf 3359055))) (node (node (lf 88859811084653856798556166) (lf 1117015860944044039) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 918833285265195060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 1022431475628900388) (lf 8523735143) (lf 8523735143)) (node (lf 3506559) (lf 6936804525309719674918) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1384601) (lf 1116987273641295879) (lf 1384601) (lf 1384601)) (node (lf 3691421747) (lf 138546787041308) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043033) (lf 1026922976333381690) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121032761) (lf 114358605185036) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 117656670355510) (lf 1220629) (lf 1220629)) (node (lf 33539064504349) (lf 8264952087519248678956) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332689952801) (lf 1135026961187029070) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 6125057704176870785044) (lf 3211553) (lf 3211553))) (node (node (lf 10478020865789331144716) (lf 119855693643854) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490512069) (lf 837765192095285294) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 1022401787338113038) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440987) (lf 7674692296060883664922) (lf 3440987) (lf 3440987))) (node (node (lf 3825606697) (lf 125353252077668) (lf 3825606697) (lf 3825606697)) (node (lf 6107586627) (lf 8412697181293080428596) (lf 6107586627) (lf 6107586627)) (node (lf 15839592656) (lf 1859632) (lf 15839592656) (lf 15839592656)) (node (lf 98965106622492) (lf 122058139484216) (lf 98965106622492) (lf 98965106622492))))) (node (node (node (node (lf 1335435) (lf 126450682527749) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 810742494416699420) (lf 11745452195) (lf 11745452195)) (node (lf 16443449493) (lf 981886979388424246) (lf 16443449493) (lf 16443449493)) (node (lf 2023635) (lf 1130525566756962392) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 963865986829303854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996995749) (lf 126450682937372) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698504347) (lf 9150611983537613340730) (lf 14698504347) (lf 14698504347)) (node (lf 2056411) (lf 84671925010446) (lf 2056411) (lf 2056411))) (node (node (lf 3825410071) (lf 918836587491065914) (lf 3825410071) (lf 3825410071)) (node (lf 1135011022429913260) (lf 8486340038001930223660) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 9298276023513268551766) (lf 1859779) (lf 1859779)) (node (lf 3326257) (lf 7305793440084505690132) (lf 3326257) (lf 3326257))) (node (node (lf 15100813465) (lf 1117010364258517078) (lf 15100813465) (lf 15100813465)) (node (lf 1679437) (lf 8412724199592309817390) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 1022425977131155478) (lf 1941675) (lf 1941675)) (node (lf 3359083) (lf 101165807632416) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 810742499852582956) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 918829986595848220) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311441748167) (lf 1135024762163740726) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114405) (lf 5903651734897633214476) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187857) (lf 95666572345390) (lf 1187857) (lf 1187857)) (node (lf 31339772813353) (lf 1117015860944044060) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338139) (lf 9298122895628379537484) (lf 6510338139) (lf 6510338139)) (node (lf 3416479) (lf 101164599672846) (lf 3416479) (lf 3416479))) (node (node (lf 14563942553) (lf 1135009369605242938) (lf 14563942553) (lf 14563942553)) (node (lf 55530236715075) (lf 94566456344620) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074083391570215076) (lf 1117012562812010586) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 101165136543766) (lf 3440955) (lf 3440955))) (node (node (lf 99517413499043) (lf 1135026961925505114) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306155323533) (lf 1116991671687888948) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 1130506871300915232) (lf 8389500973) (lf 8389500973)) (node (lf 3375485) (lf 91270471270436) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1106053) (lf 981879285827190828) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 1008905279020367900) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 138546921832502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 90169349013516) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 1116991671687872517) (lf 1543675923) (lf 1543675923)) (node (lf 94905178115550791936065562) (lf 7527055302971760164908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523604047) (lf 9298276018015710412876) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 5903651739295679725588) (lf 3277077) (lf 3277077))) (node (node (lf 981886983751221386) (lf 1035940073407561804) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1035945575462789254) (lf 9150611975841031946284) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500755045) (lf 9298276032309361573990) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 8191075029336124031002) (lf 3211601) (lf 3211601))) (node (node (lf 8486285992611741450374) (lf 1135030260460388448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 9150503893848021368884) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 137999849750566) (lf 8523735087) (lf 8523735087)) (node (lf 9060139013) (lf 114360350015526) (lf 9060139013) (lf 9060139013)))) (node (node (node (lf 1006739467) (lf 1135001673158066220) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 963872580610506780) (lf 12148170915) (lf 12148170915)) (node (lf 16711885001) (lf 102263037739066) (lf 16711885001) (lf 16711885001)) (node (lf 136905775325369) (lf 5534689832924518449166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182836931263069331460) (lf 123151745204229) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570860061) (lf 9297969755648862617644) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510288929) (lf 123153758814286) (lf 6510288929) (lf 6510288929)) (node (lf 3309861) (lf 91269397528596) (lf 3309861) (lf 3309861))) (node (node (lf 6375612443) (lf 125353251864654) (lf 6375612443) (lf 6375612443)) (node (lf 14027399365) (lf 7896044228741662457902) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 1130494775464869902) (lf 909421) (lf 909421)) (node (lf 3318163) (lf 108861986488346) (lf 3318163) (lf 3318163))) (node (node (lf 12416524455) (lf 1135033558861054054) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 981883683269722164) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 15235219512) (lf 958515) (lf 958515)) (node (lf 102258473926661) (lf 7969930291925018607676) (lf 102258473926661) (lf 102258473926661)))))) (node (node (node (node (node (lf 286739) (lf 5234720773) (lf 122058944790596) (lf 286739)) (node (lf 1400875) (lf 1135043453861691397) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 9150611980239078457396) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 1022435875286089788) (lf 811091) (lf 811091))) (node (node (lf 13624254603) (lf 810743599364210734) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 1135009369000722460) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 963872583295090746) (lf 52232909905995) (lf 52232909905995)) (node (lf 1121531563521933496) (lf 8191020979543525720078) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3691192343) (lf 125353386082358) (lf 3691192343) (lf 3691192343)) (node (lf 11658900734476825231388) (lf 1008900880973873196) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 123710025179345) (lf 136347898544206) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 101165002326036) (lf 3457325) (lf 3457325))) (node (node (lf 6375563287) (lf 138547391594574) (lf 6375563287) (lf 6375563287)) (node (lf 15638143177) (lf 9297996778346138517550) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 1022401787740766228) (lf 909411) (lf 909411)) (node (lf 3506533) (lf 8191237158922709663770) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 963864884028997660) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 102263037575222) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 5903624713299868942348) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 1026916381478387758) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 1008923970718318620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794253) (lf 1035930177333149754) (lf 1794253) (lf 1794253)) (node (lf 1139548161054703804) (lf 7674566188674247294990) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825475609) (lf 981886982274367546) (lf 3825475609) (lf 3825475609)) (node (lf 1540256) (lf 8265060173910305767468) (lf 1540256) (lf 1540256)) (node (lf 107598678076773038304280612) (lf 9150593986731289870426) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 84672461881366) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 117656804900950) (lf 11208532131) (lf 11208532131)) (node (lf 100344827885064449117683724) (lf 9150620984139798331438) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859787) (lf 1022405086678351898) (lf 1859787) (lf 1859787)) (node (lf 3285391) (lf 107762877497376) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 837764097616855084) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 1026916379263352860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 1026943867054456886) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 7674539165976971395084) (lf 16980549813) (lf 16980549813))) (node (node (lf 3288473613) (lf 918833288956182580) (lf 3288473613) (lf 3288473613)) (node (lf 12416622761) (lf 1135032458745249820) (lf 12416622761) (lf 12416622761)) (node (lf 6510338127) (lf 9150566957436944203852) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 8191201123528620867598) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 963882476215304197) (lf 6107144219) (lf 6107144219)) (node (lf 125907840344261) (lf 8265123224305089069100) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 1026943868799320160) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 114359276273686) (lf 3350935) (lf 3350935))) (node (node (lf 6641602578041397330052) (lf 1026943869269082208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 52232238784583) (lf 7896044232040197341236) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941677) (lf 1022439171941974048) (lf 1941677) (lf 1941677)) (node (lf 3506557) (lf 103365099356196) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1187973) (lf 1026915281966759980) (lf 1187973) (lf 1187973)) (node (lf 130853629116558) (lf 98964502642716) (lf 130853629116558) (lf 130853629116558)) (node (lf 12691900403601495359512) (lf 8412634134196832010298) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 6936804511016068513804) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 1135006071204577332) (lf 12013707411) (lf 12013707411)) (node (lf 1126003273486450858) (lf 783720901618548780) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15034212570) (lf 1026938369496236110) (lf 15034212570) (lf 15034212570)) (node (lf 3473693) (lf 8191048004439824875540) (lf 3473693) (lf 3473693))) (node (node (lf 33537051025429) (lf 112158642372613) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047028807) (lf 1035922480751755308) (lf 7047028807) (lf 7047028807)) (node (lf 16712016103) (lf 1022405085738827788) (lf 16712016103) (lf 16712016103)) (node (lf 3211609) (lf 846761396367917082) (lf 3211609) (lf 3211609))) (node (node (lf 2751782949) (lf 1035953267681312868) (lf 2751782949) (lf 2751782949)) (node (lf 15101206733) (lf 1116991671688085556) (lf 15101206733) (lf 15101206733)) (node (lf 16040927441) (lf 16845684774) (lf 16040927441) (lf 16040927441)) (node (lf 94560953008133) (lf 12616958000) (lf 94560953008133) (lf 94560953008133))))) (node (node (node (node (lf 1335429) (lf 119852807454725) (lf 122059750096976) (lf 1335429)) (node (lf 3959775267) (lf 136348368355448) (lf 3959775267) (lf 3959775267)) (node (lf 14564352149) (lf 9298194940028278063156) (lf 14564352149) (lf 14564352149)) (node (lf 2023669) (lf 16846094424) (lf 2023669) (lf 2023669))) (node (node (lf 11476885643) (lf 837765197128482862) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337380) (lf 1035940071326973980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696389844702937114) (lf 9150566947541339553850) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1121530463204868280) (lf 6936651389728249266190) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 83573018345606) (lf 136348368306230) (lf 83573018345606) (lf 83573018345606)) (node (lf 103916399665325) (lf 94566456148012) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101206689) (lf 9298140915524447191126) (lf 15101206689) (lf 15101206689)) (node (lf 3440943) (lf 8191201126827155750932) (lf 3440943) (lf 3440943))) (node (node (lf 1288081172622163982) (lf 9060728910) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 6107553867) (lf 918829989951537198) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 1022439171136667668) (lf 811051) (lf 811051)) (node (lf 3424615) (lf 6125057710773940551712) (lf 3424615) (lf 3424615)))) (node (node (node (lf 565253) (lf 138547525812252) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 1035922479140667420) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232641470535) (lf 1117004865827602486) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389599349) (lf 7674512144379207122956) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301985295) (lf 1116988374025961518) (lf 5301985295) (lf 5301985295)) (node (lf 9002857885867424645268) (lf 1008926169741606940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2072801) (lf 963882476215320652) (lf 2072801) (lf 2072801)) (node (lf 8523849825) (lf 90169483231246) (lf 8523849825) (lf 8523849825))) (node (node (lf 10805780631) (lf 1026922978548154426) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 918828890439909420) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 9150612001129799385178) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522871) (lf 7969714098252183502870) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 1026940570734198874) (lf 12013854883) (lf 12013854883)) (node (lf 14027432139) (lf 1135002772065714222) (lf 14027432139) (lf 14027432139)) (node (lf 1663147) (lf 1130506870898262042) (lf 1663147) (lf 1663147)) (node (lf 3424627) (lf 122056528871456) (lf 3424627) (lf 3424627)))) (node (node (node (lf 204805) (lf 918828890909671468) (lf 204805) (lf 204805)) (node (lf 1433647) (lf 95665967710236) (lf 1433647) (lf 1433647)) (node (lf 135804653068439) (lf 123153758814262) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 87970325725196) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1008905279020367877) (lf 5436219409) (lf 5436219409)) (node (lf 16711622825) (lf 126452293746716) (lf 16711622825) (lf 16711622825)) (node (lf 6376087639) (lf 9150593979034708475980) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 118756785979406) (lf 3293449) (lf 3293449))) (node (node (lf 6107389979) (lf 981896877879017548) (lf 6107389979) (lf 6107389979)) (node (lf 56630151028807) (lf 9298140892434703007788) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288167) (lf 9298276029010826690656) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440973) (lf 8191327228716233981974) (lf 3440973) (lf 3440973))) (node (node (lf 8412526040113757855876) (lf 1035951068658057312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 43435743043599) (lf 9150422829054728552500) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 1130506871569350692) (lf 16980484269) (lf 16980484269)) (node (lf 3408255) (lf 122056797306916) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1253521) (lf 1035922481355735084) (lf 1253521) (lf 1253521)) (node (lf 1369121227842846736) (lf 117653515976732) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16711885015) (lf 918836587021303866) (lf 16711885015) (lf 16711885015)) (node (lf 8121147481) (lf 7969840193544191967244) (lf 8121147481) (lf 8121147481))) (node (node (lf 14161207443) (lf 112155286749189) (lf 14161207443) (lf 14161207443)) (node (lf 1126002723126591642) (lf 810742496161595436) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690018385) (lf 1008926169741606990) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440927) (lf 7674566191972782178324) (lf 3440927) (lf 3440927))) (node (node (lf 33537319477261) (lf 117656670355534) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973352521) (lf 6862999539014284247086) (lf 5973352521) (lf 5973352521)) (node (lf 16712016101) (lf 1130525561656688652) (lf 16712016101) (lf 16712016101)) (node (lf 3342681) (lf 8191183115727181119514) (lf 3342681) (lf 3342681))) (node (node (lf 3288670245) (lf 1135032459349426276) (lf 3288670245) (lf 3288670245)) (node (lf 1008921229187940496) (lf 9150548929844295155764) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 130857723298000) (lf 1130525563401519142) (lf 130857723298000) (lf 130857723298000)) (node (lf 95666571690012) (lf 15570108464) (lf 95666571690012) (lf 95666571690012))))) (node (node (node (node (lf 1335431) (lf 123154362794012) (lf 8560289168072744091736) (lf 1335431)) (node (lf 11611234467) (lf 138546921832455) (lf 11611234467) (lf 11611234467)) (node (lf 2007257) (lf 1135006070600597556) (lf 2007257) (lf 2007257)) (node (lf 2007219) (lf 1022439174492110918) (lf 2007219) (lf 2007219))) (node (node (lf 42334217805837) (lf 95666571952174) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447603) (lf 117653516173340) (lf 103916265447603) (lf 103916265447603)) (node (lf 14967070923) (lf 9150593969139103825978) (lf 14967070923) (lf 14967070923)) (node (lf 1007707) (lf 8191029986742780477454) (lf 1007707) (lf 1007707))) (node (node (lf 1253401) (lf 8926511158) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 8043618180232095678508) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 9298167937122211463254) (lf 843875) (lf 843875)) (node (lf 3244337) (lf 118757188632596) (lf 3244337) (lf 3244337))) (node (node (lf 2214830097) (lf 1008923973201428566) (lf 2214830097) (lf 2214830097)) (node (lf 14698504387) (lf 9150566940944269787182) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 1130494776001740822) (lf 1941731) (lf 1941731)) (node (lf 3228009) (lf 91270202834976) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1613957) (lf 9060728860) (lf 1613957) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 810743593928343580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215052822) (lf 8456355894) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566517) (lf 6051207673089068548108) (lf 8389566517) (lf 8389566517))) (node (node (lf 783705509597364358) (lf 1135002772669693998) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11437512781245968695318) (lf 119855223881756) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 53332690034775) (lf 112158642389068) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227907) (lf 9529851918) (lf 3227907) (lf 3227907))) (node (node (lf 12416393365) (lf 1116994971095728186) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 1035922479140945964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 9298194960918998990938) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326265) (lf 6789149499130388987926) (lf 3326265) (lf 3326265))) (node (node (lf 55528894341157) (lf 1117012563281772634) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323589) (lf 981883680853508148) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 1130493677161185312) (lf 7315693645) (lf 7315693645)) (node (lf 3449251) (lf 8191291205416773091360) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598041) (lf 963864887317676076) (lf 598041) (lf 598041)) (node (lf 11142328842871013457934) (lf 98961281417244) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 9076798002144061571222) (lf 126452293746742) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 6125057699778824273932) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 1026919680147488820) (lf 10805715085) (lf 10805715085)) (node (lf 11585104750433446281258) (lf 6641611587432091074604) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825364418639) (lf 9298185946023162839116) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 5903633724897170210836) (lf 3162383) (lf 3162383))) (node (node (lf 119857170497674) (lf 1008918473160097799) (lf 119857170497674) (lf 119857170497674)) (node (lf 963880284776317062) (lf 9150593961442522431532) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8781695141208057757862) (lf 1035953267077333092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440975) (lf 87971265249306) (lf 3440975) (lf 3440975))) (node (node (lf 127005338443943) (lf 1117015861950873696) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 8043699249423435006004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927759) (lf 1022435873675477028) (lf 7449927759) (lf 7449927759)) (node (lf 3539327) (lf 101166210285606) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1646745) (lf 1116987274648551468) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 8456159260) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 1035930175722340410) (lf 15101272265) (lf 15101272265)) (node (lf 8120901689) (lf 118756651761676) (lf 8120901689) (lf 8120901689))) (node (node (lf 29139004465171) (lf 117656804573238) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723570860085) (lf 8412526040109193527340) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 119855223881806) (lf 6510338081) (lf 6510338081)) (node (lf 3244321) (lf 6936714443421567451156) (lf 3244321) (lf 3244321))) (node (node (lf 10478020867438799912972) (lf 123151745400837) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14027399367) (lf 1008901980485500974) (lf 14027399367) (lf 14027399367)) (node (lf 16712016073) (lf 1130488178395004942) (lf 16712016073) (lf 16712016073)) (node (lf 3473755) (lf 7969840201240773361690) (lf 3473755) (lf 3473755))) (node (node (lf 7046832169) (lf 125353386295396) (lf 7046832169) (lf 7046832169)) (node (lf 6107586579) (lf 8486484157588052852788) (lf 6107586579) (lf 6107586579)) (node (lf 974965) (lf 2056240) (lf 974965) (lf 974965)) (node (lf 3624108037) (lf 8191327247407931654200) (lf 3624108037) (lf 3624108037))))) (node (node (node (node (lf 1597579) (lf 126452763508764) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 94561624227868) (lf 12550791339) (lf 12550791339)) (node (lf 2007237) (lf 1008908577555300406) (lf 2007237) (lf 2007237)) (node (lf 2023603) (lf 6124958620587021942796) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017453136398098436) (lf 981880385204600878) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915996995733) (lf 136347495546908) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610245001371) (lf 9298185936127558189114) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056379) (lf 8191048001141289992206) (lf 2056379) (lf 2056379))) (node (node (lf 5972893719) (lf 102263507501114) (lf 5972893719) (lf 5972893719)) (node (lf 12685090977) (lf 9150422824656682041388) (lf 12685090977) (lf 12685090977)) (node (lf 1859747) (lf 1117010363788755030) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 8560172037099036901396) (lf 3375413) (lf 3375413))) (node (node (lf 15100813457) (lf 1135024762163740677) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 9150593962542034059310) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 1130512368188047382) (lf 1958115) (lf 1958115)) (node (lf 3391851) (lf 103364830920736) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 94561624227845) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 95662746484764) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610110881991) (lf 117656200593462) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040053) (lf 6051225687487578062860) (lf 2040053) (lf 2040053))) (node (node (lf 1140973581) (lf 98964972421172) (lf 1140973581) (lf 1140973581)) (node (lf 31339772813337) (lf 1135030259721961500) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690001999) (lf 963882478899740748) (lf 53332690001999) (lf 53332690001999)) (node (lf 3482023) (lf 103363622961166) (lf 3482023) (lf 3482023))) (node (node (lf 14564139161) (lf 1135009369739460666) (lf 14564139161) (lf 14564139161)) (node (lf 55530505183301) (lf 8043744281021662281772) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1135026961321525338) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 103364159832086) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 119855223881733) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480325) (lf 1135006070465806388) (lf 15906480325) (lf 15906480325)) (node (lf 7315497005) (lf 15235022880) (lf 7315497005) (lf 7315497005)) (node (lf 3391869) (lf 7305658340891777351716) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1187975) (lf 1008900880973791237) (lf 1187975) (lf 1187975)) (node (lf 96218677297294) (lf 1026919677798285340) (lf 96218677297294) (lf 96218677297294)) (node (lf 1777753) (lf 918836583800078394) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 6936723446222775697420) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 1116991672560844852) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 8043564137036567134252) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195735) (lf 1117004866230616140) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293461) (lf 6789095454835348815892) (lf 3293461) (lf 3293461))) (node (node (lf 18143888236565) (lf 1117004865827602437) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 9298185928430976794668) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 1135033558391292006) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 6936714446720102334490) (lf 3244369) (lf 3244369))) (node (node (lf 1035920284480454790) (lf 123154228822112) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396576851988690042896) (lf 918833288486420532) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449731119) (lf 1130504672680280102) (lf 7449731119) (lf 7449731119)) (node (lf 9060335621) (lf 118758396592166) (lf 9060335621) (lf 9060335621)))) (node (node (node (lf 1812045835) (lf 94566456066053) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 981886979388424220) (lf 12148170899) (lf 12148170899)) (node (lf 16711884953) (lf 8043744288718243676218) (lf 16711884953) (lf 16711884953)) (node (lf 136905641238745) (lf 5682263785514463297550) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147925139) (lf 123154228576310) (lf 12147925139) (lf 12147925139)) (node (lf 33538661785629) (lf 810742499382820908) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510223393) (lf 1117018059967332430) (lf 6510223393) (lf 6510223393)) (node (lf 3211559) (lf 7231871355800711905300) (lf 3211559) (lf 3211559))) (node (node (lf 2214780943) (lf 126450682937349) (lf 2214780943) (lf 2214780943)) (node (lf 14564270277) (lf 8043618181331607306286) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 15234875406) (lf 893027) (lf 893027)) (node (lf 3514795) (lf 114359544709146) (lf 3514795) (lf 3514795))) (node (node (lf 15637749927) (lf 1135033558995271782) (lf 15637749927) (lf 15637749927)) (node (lf 1728659) (lf 8486511179185817124916) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 1130512370469748792) (lf 974947) (lf 974947)) (node (lf 102263507337244) (lf 8191291220809935880252) (lf 102263507337244) (lf 102263507337244)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9060335644) (lf 114362497499206) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1135043454465704056) (lf 3154485291) (lf 3154485291)) (node (lf 14698569875) (lf 9298185932829023305780) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 15235317828) (lf 811059) (lf 811059))) (node (node (lf 10403045515) (lf 95661135872005) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 102263037575196) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033349713947) (lf 8265123232001670463546) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531563521802424) (lf 5682272792713718054926) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5838921751) (lf 126450682740741) (lf 5838921751) (lf 5838921751)) (node (lf 12685107381) (lf 1026915279751790636) (lf 12685107381) (lf 12685107381)) (node (lf 123710025113761) (lf 138546921832526) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506477) (lf 103364025614356) (lf 3506477) (lf 3506477))) (node (node (lf 6375563279) (lf 138547525812302) (lf 6375563279) (lf 6375563279)) (node (lf 1663051) (lf 837765196658720814) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 1022405086275698708) (lf 909387) (lf 909387)) (node (lf 3539301) (lf 8191246166121964421146) (lf 3539301) (lf 3539301)))) (node (node (node (lf 106501) (lf 138546786828293) (lf 106501) (lf 106501)) (node (lf 26941055131661) (lf 981879282806915100) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 963882476215304246) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 6789068428839538032652) (lf 1728691) (lf 1728691))) (node (node (lf 918828891447050372) (lf 1026916381612605486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 1117010363385823260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2072795) (lf 9298276008120105762874) (lf 2072795) (lf 2072795)) (node (lf 8523735135) (lf 7969714093854136991758) (lf 8523735135) (lf 8523735135))) (node (node (lf 5972959257) (lf 1008908577555300357) (lf 5972959257) (lf 5972959257)) (node (lf 1507488) (lf 8412634126500250615852) (lf 1507488) (lf 1507488)) (node (lf 107598382910851810972958756) (lf 9298167939321234718810) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408183) (lf 8191048005539336503318) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 1008926169741606917) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386380) (lf 9298194936729743179822) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 1130491477735243802) (lf 1859755) (lf 1859755)) (node (lf 3482023) (lf 108862389141536) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 837764092583575559) (lf 1630343) (lf 1630343)) (node (lf 1062952877763674252) (lf 1035923578652311580) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804250415255) (lf 1035951066443415606) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007269) (lf 8191048000041778364428) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 963869285229969460) (lf 5435957261) (lf 5435957261)) (node (lf 12416622745) (lf 125352782102556) (lf 12416622745) (lf 12416622745)) (node (lf 8523620447) (lf 9298140910026889052236) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 107761669537806) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442059) (lf 963882479369502796) (lf 50029725442059) (lf 50029725442059)) (node (lf 15369609413) (lf 8412697176895033917484) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777095) (lf 9150621011627589025888) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 118757322850326) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 1026943869403299936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523106831) (lf 8043618184630142189620) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 1130525562998865952) (lf 16980484325) (lf 16980484325)) (node (lf 3539325) (lf 107763145932836) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1253509) (lf 1026915282100977708) (lf 1253509) (lf 1253509)) (node (lf 26941189365777) (lf 102258474139676) (lf 26941189365777) (lf 26941189365777)) (node (lf 103972048137830297584074776) (lf 8486421110491804434490) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 101164465455116) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 98964502642693) (lf 14161191059) (lf 14161191059)) (node (lf 1126003273486450842) (lf 810742494550982700) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15034212566) (lf 1117010363385823310) (lf 15034212566) (lf 15034212566)) (node (lf 3490077) (lf 6789122476433113088020) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025421) (lf 112159112544332) (lf 33537051025421) (lf 33537051025421)) (node (lf 5436416069) (lf 9298276000423524368428) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 846753702403866636) (lf 15638257865) (lf 15638257865)) (node (lf 3227993) (lf 10335158298) (lf 3227993) (lf 3227993))) (node (node (lf 3288670247) (lf 1117018059967332357) (lf 3288670247) (lf 3288670247)) (node (lf 14027432081) (lf 1135006070466002996) (lf 14027432081) (lf 14027432081)) (node (lf 15906709713) (lf 1022425978204897318) (lf 15906709713) (lf 15906709713)) (node (lf 94566925828124) (lf 999902477677985840) (lf 94566925828124) (lf 94566925828124))))) (node (node (node (node (lf 1597573) (lf 119855693643804) (lf 122060286967896) (lf 1597573)) (node (lf 3959775243) (lf 136348502573176) (lf 3959775243) (lf 3959775243)) (node (lf 1728709) (lf 1035926878798266420) (lf 1728709) (lf 1728709)) (node (lf 2056437) (lf 16846143582) (lf 2056437) (lf 2056437))) (node (node (lf 13624369291) (lf 918829986595848197) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337364) (lf 1117004865827602460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388194831515674) (lf 9298140900131284402234) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056315) (lf 82472901722126) (lf 2056315) (lf 2056315))) (node (node (lf 963853893275631750) (lf 138546787041285) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139100906021045) (lf 7527109346167288709164) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622460577) (lf 981902374967394390) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457327) (lf 107762072190996) (lf 3457327) (lf 3457327))) (node (node (lf 1288081172219478030) (lf 981902372551442437) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 13758980291) (lf 1116988373153202222) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 1022401787874983958) (lf 614443) (lf 614443)) (node (lf 3457383) (lf 90170691190816) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1155205) (lf 8455946245) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 1116987273641295900) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232641372183) (lf 1135019264605519926) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 8191020978444014092300) (lf 8121131109) (lf 8121131109))) (node (node (lf 81605370723237347941498886) (lf 1116988374160179246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772796951) (lf 1026940568519524380) (lf 31339772796951) (lf 31339772796951)) (node (lf 2072781) (lf 1008918473160114252) (lf 2072781) (lf 2072781)) (node (lf 8523817057) (lf 6936723447322287325198) (lf 8523817057) (lf 8523817057))) (node (node (lf 12416393367) (lf 1026922978682372154) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 963864884029276204) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 9298185953719744233562) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227961) (lf 8191075027137100775446) (lf 3227961) (lf 3227961))) (node (node (lf 1351717) (lf 1026940570868416602) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 837768490630168628) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 16845586458) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473779) (lf 127554087092256) (lf 3473779) (lf 3473779)))) (node (node (node (lf 335877) (lf 94563234840581) (lf 335877) (lf 335877)) (node (lf 26941189349391) (lf 98959670804508) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804116066455) (lf 125352782102582) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 7674566187574735667212) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731956877) (lf 1008905281503756340) (lf 9731956877) (lf 9731956877)) (node (lf 16711622809) (lf 1135043453861691420) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451407) (lf 9298167931624653324364) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 122055320911886) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 981896874993221639) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687948871) (lf 981879285223211052) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1117015861346893920) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457357) (lf 8560289131788860375062) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 1117015860944044037) (lf 1368103) (lf 1368103)) (node (lf 52232104501263) (lf 9297996781644673400884) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906480301) (lf 15235055652) (lf 15906480301) (lf 15906480301)) (node (lf 3441023) (lf 127554355527716) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1384593) (lf 1116987273641295877) (lf 1384593) (lf 1384593)) (node (lf 1369121227708629008) (lf 123151745204252) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 136904298930391) (lf 981886979388588090) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131097) (lf 8191201122429109239820) (lf 8121131097) (lf 8121131097))) (node (node (lf 12013756563) (lf 112159112134710) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 7896017206044386557996) (lf 1548349) (lf 1548349)) (node (lf 6510338137) (lf 1026940568519524430) (lf 6510338137) (lf 6510338137)) (node (lf 3490079) (lf 7969714097152671875092) (lf 3490079) (lf 3490079))) (node (node (lf 33537050976269) (lf 117656804573262) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047094345) (lf 9150395804158429397038) (lf 7047094345) (lf 7047094345)) (node (lf 15638241481) (lf 1022399588314824718) (lf 15638241481) (lf 15638241481)) (node (lf 3359067) (lf 103364428267546) (lf 3359067) (lf 3359067))) (node (node (lf 3825541157) (lf 1135032459483644004) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 963869284760207412) (lf 1728595) (lf 1728595)) (node (lf 15973843152) (lf 124807186710576) (lf 15973843152) (lf 15973843152)) (node (lf 98964972404764) (lf 8191201146618365050936) (lf 98964972404764) (lf 98964972404764))))) (node (node (node (node (lf 1597575) (lf 125351036682245) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 138547525828732) (lf 12550774955) (lf 12550774955)) (node (lf 1777813) (lf 918836583665713206) (lf 1777813) (lf 1777813)) (node (lf 2056439) (lf 1022435876628267088) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 963865983540641797) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 119852807864348) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967070875) (lf 9298167921729048674362) (lf 14967070875) (lf 14967070875)) (node (lf 1007675) (lf 5903651735997144842254) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 9060728886) (lf 1677910037) (lf 1677910037)) (node (lf 16980091053) (lf 8264979109117012951084) (lf 16980091053) (lf 16980091053)) (node (lf 1876195) (lf 1008923972731666518) (lf 1876195) (lf 1876195)) (node (lf 3260721) (lf 122055723565076) (lf 3260721) (lf 3260721))) (node (node (lf 6509830173) (lf 1026938369496236037) (lf 6509830173) (lf 6509830173)) (node (lf 14698504331) (lf 9298140893534214635566) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 137998776008726) (lf 2056429) (lf 2056429)) (node (lf 3260777) (lf 8560036935707285307424) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1105927) (lf 783720902088310828) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 95661135872028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 103367511432038389123694614) (lf 1035945568885194806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 82472767504396) (lf 7852564533) (lf 7852564533))) (node (node (lf 95667176464518) (lf 95665967710213) (lf 95667176464518) (lf 95667176464518)) (node (lf 11437512780695877238806) (lf 1026943867054456860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034767) (lf 8265105227498765598796) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260675) (lf 936826793187737614) (lf 3260675) (lf 3260675))) (node (node (lf 14563877013) (lf 1116994970222804999) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 1116987273641574444) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1035947769519194202) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359035) (lf 8191102048734865047574) (lf 3359035) (lf 3359035))) (node (node (lf 88253503491431971867082756) (lf 1135026961187028997) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724033677) (lf 1008905279020384308) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 1022408385615937568) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 8191327234213792120864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 598057) (lf 981879282806915077) (lf 598057) (lf 598057)) (node (lf 11142328842871013425166) (lf 963869282075574300) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 9076770979996205891734) (lf 1135043453861691446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 6789140486433576091660) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 1035926877187244037) (lf 14026940557) (lf 14026940557)) (node (lf 11585104750433446281242) (lf 783720896786710572) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6376054863) (lf 1026932873683042380) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 82473304375316) (lf 3195157) (lf 3195157))) (node (node (lf 119859250946194) (lf 1026932874152804428) (lf 119859250946194) (lf 119859250946194)) (node (lf 1035937878814244998) (lf 9298167914032467279916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 1117018060370149476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457359) (lf 7674566195271317061658) (lf 3457359) (lf 3457359))) (node (node (lf 127005338427555) (lf 1135030259721961477) (lf 127005338427555) (lf 127005338427555)) (node (lf 100949364644899552838074382) (lf 8265060178308352278580) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 1130522264732368932) (lf 7449927727) (lf 7449927727)) (node (lf 3342721) (lf 103365233573926) (lf 3342721) (lf 3342721)))) (node (node (node (lf 1646761) (lf 1135001672419213317) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 918836583665713180) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 1116994970222968890) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456473) (lf 122055186694156) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182728842672787832836) (lf 119852807667717) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064438813) (lf 8486313016404165951532) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510288977) (lf 1117015860944044110) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 90169885884436) (lf 3195173) (lf 3195173))) (node (node (lf 2214813719) (lf 123154362794062) (lf 2214813719) (lf 2214813719)) (node (lf 14564270279) (lf 1135002771930923054) (lf 14564270279) (lf 14564270279)) (node (lf 16712016041) (lf 1022405085873045518) (lf 16712016041) (lf 16712016041)) (node (lf 3490139) (lf 8191201130125690634266) (lf 3490139) (lf 3490139))) (node (node (lf 7046897705) (lf 1117019159478976517) (lf 7046897705) (lf 7046897705)) (node (lf 1761491) (lf 9150566944242804670516) (lf 1761491) (lf 1761491)) (node (lf 958563) (lf 138001997414448) (lf 958563) (lf 958563)) (node (lf 8925921308) (lf 8560289150480558047288) (lf 8925921308) (lf 8925921308))))) (node (node (node (node (lf 1335443) (lf 126452897726492) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 837764092583575580) (lf 11745452171) (lf 11745452171)) (node (lf 1613973) (lf 1026922976333217846) (lf 1613973) (lf 1613973)) (node (lf 2056403) (lf 6936615359831718608908) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835723) (lf 1008901982968873006) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447573) (lf 138546787237916) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956382669815962) (lf 1026922978078392378) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 6125039686479826386958) (lf 2072701) (lf 2072701))) (node (node (lf 2214797333) (lf 963872580610506757) (lf 2214797333) (lf 2214797333)) (node (lf 12617973920) (lf 9297996777246626889772) (lf 12617973920) (lf 12617973920)) (node (lf 1876069) (lf 1135024762298269782) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 8191327227616722354196) (lf 3391797) (lf 3391797))) (node (node (lf 123156108083344) (lf 1135024762768031830) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388872717) (lf 9298167915131978907694) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 1022435872735952918) (lf 2056431) (lf 2056431)) (node (lf 3457387) (lf 7674692299359418548256) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 94566925910060) (lf 581639) (lf 581639)) (node (lf 130304812884133) (lf 963865983540641820) (lf 130304812884133) (lf 130304812884133)) (node (lf 135804653084887) (lf 1117012562409111606) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114357) (lf 6789095450437302304780) (lf 16712114357) (lf 16712114357))) (node (node (lf 3288473615) (lf 837768490630152197) (lf 3288473615) (lf 3288473615)) (node (lf 66524279136309) (lf 123153758814236) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701911) (lf 8265123241897275113548) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 7305757407988951777294) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 102263037575173) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 8265105209906579554348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 8486529217773582450784) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 8191201127926667378710) (lf 3506491) (lf 3506491))) (node (node (lf 99517413531813) (lf 119855693938778) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931085) (lf 98964502659124) (lf 13758931085) (lf 13758931085)) (node (lf 1941733) (lf 16845635616) (lf 1941733) (lf 1941733)) (node (lf 3416479) (lf 11006246948) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 1008900883457245228) (lf 1253511) (lf 1253511)) (node (lf 130853629149350) (lf 1035926877187244060) (lf 130853629149350) (lf 130853629149350)) (node (lf 12691900407449987498056) (lf 7896125300132025040954) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986798647) (lf 91268860657676) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648923) (lf 8264925065921484406828) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160269373654) (lf 1135019264740130892) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162391) (lf 6936669407425293664276) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 1117004866700378188) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899528773) (lf 1026915281496997932) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757233557544) (lf 1135043453995942008) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424599) (lf 90170288537626) (lf 3424599) (lf 3424599))) (node (node (lf 1035923583082487942) (lf 123154363039840) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12396644407632502259728) (lf 963869282075787316) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958119) (lf 1022420480646676518) (lf 1958119) (lf 1958119)) (node (lf 117656804573189) (lf 122056931524646) (lf 117656804573189) (lf 117656804573189)))) (node (node (node (lf 9597722763) (lf 94566926499884) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 1008908577555300380) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930329) (lf 8265105217603160948794) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238713) (lf 5903624714399380570126) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147957909) (lf 123154362794038) (lf 12147957909) (lf 12147957909)) (node (lf 68723570810925) (lf 837764092583657516) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321433) (lf 1135032458745249870) (lf 15101321433) (lf 15101321433)) (node (lf 3309867) (lf 846758097833033748) (lf 3309867) (lf 3309867))) (node (node (lf 6375612439) (lf 136347495546885) (lf 6375612439) (lf 6375612439)) (node (lf 15638012101) (lf 8264979110216524578862) (lf 15638012101) (lf 15638012101)) (node (lf 1007725) (lf 16845488142) (lf 1007725) (lf 1007725)) (node (lf 3375461) (lf 118757591285786) (lf 3375461) (lf 3375461))) (node (node (lf 12416524453) (lf 126452293746693) (lf 12416524453) (lf 12416524453)) (node (lf 14698602707) (lf 9150593965840568942644) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1130525564609478712) (lf 974931) (lf 974931)) (node (lf 102263641554972) (lf 8191327249606954909756) (lf 102263641554972) (lf 102263641554972)))))) (node (node (node (node (node (lf 1138821) (lf 117656670355484) (lf 122059079008326) (lf 1138821)) (node (lf 3959791659) (lf 1135043454599921784) (lf 3959791659) (lf 3959791659)) (node (lf 1777875) (lf 1026919679543509044) (lf 1777875) (lf 1777875)) (node (lf 679987) (lf 16845946950) (lf 679987) (lf 679987))) (node (node (lf 11476787339) (lf 95666437537838) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 1008918473160097820) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844703002698) (lf 8412697184591615311930) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9187586568371679461560) (lf 5903633721598635327502) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84023517546404981246148614) (lf 126452763508790) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107373) (lf 1116987273641377836) (lf 12685107373) (lf 12685107373)) (node (lf 15101272273) (lf 8265123247394833252438) (lf 15101272273) (lf 15101272273)) (node (lf 3522861) (lf 7674692292762348781588) (lf 3522861) (lf 3522861))) (node (node (lf 6375530511) (lf 8456355845) (lf 6375530511) (lf 6375530511)) (node (lf 5302231115) (lf 8043699246124900122670) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 1130493676355878932) (lf 909355) (lf 909355)) (node (lf 3359079) (lf 8191327230915257237530) (lf 3359079) (lf 3359079)))) (node (node (node (lf 172037) (lf 138547391594524) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 1008900880973791260) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775720983) (lf 981896874993221686) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 6936642381429482881036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918828891648401540) (lf 1035923580867362862) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 1135024762163740700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980336845) (lf 1116994970625966138) (lf 16980336845) (lf 16980336845)) (node (lf 14093884496544902529118) (lf 8191075022739054264334) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5973155865) (lf 1008908580038639674) (lf 5973155865) (lf 5973155865)) (node (lf 12617973920) (lf 8486421102795223040044) (lf 12617973920) (lf 12617973920)) (node (lf 107598678058756990325784612) (lf 1008926171754922074) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424567) (lf 6936696430122569564182) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 1008926172224684122) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 9298276001523035996206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 846761398985261082) (lf 2056395) (lf 2056395)) (node (lf 3359091) (lf 114359947362336) (lf 3359091) (lf 3359091)))) (node (node (node (lf 598023) (lf 837764097751072812) (lf 598023) (lf 598023)) (node (lf 8707709974640019669132) (lf 1116988373152940060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118211661586583) (lf 1117015860944044086) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 6789122472035066576908) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288604689) (lf 981883680853491717) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 1117019159478976540) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938767) (lf 981896877409255500) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 108861181181966) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 963882479503720524) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412634141899923931268) (lf 8486484153190006341676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 9298194964217533874272) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 122055857782806) (lf 3260741) (lf 3260741))) (node (node (lf 8412526037914533249156) (lf 1035951066443415557) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 52232238784527) (lf 8264979113515059462196) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676941) (lf 1022408385884373028) (lf 15906676941) (lf 15906676941)) (node (lf 3359103) (lf 108862657576996) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1384581) (lf 1035922479140667397) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 112155286749212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900407449987383320) (lf 9150503897146556252218) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136356019618006) (lf 103363488743436) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 10403111059) (lf 98964973010996) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486385306) (lf 6862999537914772619308) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14967062742) (lf 1135024762163740750) (lf 14967062742) (lf 14967062742)) (node (lf 3522845) (lf 6936696429023057936404) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 112159246762060) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973286981) (lf 1116987274044571692) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 1022420478901846028) (lf 15638257833) (lf 15638257833)) (node (lf 3277145) (lf 6936804518712649908250) (lf 3277145) (lf 3277145))) (node (node (lf 3825541159) (lf 1117018060839911524) (lf 3825541159) (lf 3825541159)) (node (lf 15101206729) (lf 98964502855732) (lf 15101206729) (lf 15101206729)) (node (lf 130857723298000) (lf 1130512369261789222) (lf 130857723298000) (lf 130857723298000)) (node (lf 94567060045852) (lf 13153894448) (lf 94567060045852) (lf 94567060045852))))) (node (node (node (node (lf 1138823) (lf 123151744991237) (lf 127558247841886) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 138546921832453) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728661) (lf 9298276004821570879540) (lf 1728661) (lf 1728661)) (node (lf 2007267) (lf 15571116136) (lf 2007267) (lf 2007267))) (node (node (lf 7453250302387237781643) (lf 918829990421299246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568007182266614972436) (lf 1135019264605519900) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584825607806998102042) (lf 981886981804605498) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024123) (lf 7305586271203111387150) (lf 1024123) (lf 1024123))) (node (node (lf 117657945956486) (lf 138547391594550) (lf 117657945956486) (lf 117657945956486)) (node (lf 139100906021037) (lf 837764093925867564) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976446263456) (lf 8412724221582542372950) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522863) (lf 108861583835156) (lf 3522863) (lf 3522863))) (node (node (lf 1318945) (lf 981902375437156438) (lf 1318945) (lf 1318945)) (node (lf 14698520779) (lf 1135002771931119662) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 1022405086409916438) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506535) (lf 8560027928508030550048) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1220741) (lf 8926511132) (lf 1220741) (lf 1220741)) (node (lf 90671650296583557193433100) (lf 1135001672419213340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 103367511432038939215151174) (lf 112158642372662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131061) (lf 5682272791614206427148) (lf 8121131061) (lf 8121131061))) (node (node (lf 783705509597364358) (lf 1135002771930857477) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 1117012562409111580) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553499271372) (lf 1117004865827618892) (lf 138553499271372) (lf 138553499271372)) (node (lf 8389599329) (lf 91268994875406) (lf 8389599329) (lf 8389599329))) (node (node (lf 14563877015) (lf 1035930177802911802) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 1008900880974069804) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 1026940570264436826) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277113) (lf 6936714444521079078934) (lf 3277113) (lf 3277113))) (node (node (lf 55528894275619) (lf 1035947767908483077) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758980237) (lf 918833285130797108) (lf 13758980237) (lf 13758980237)) (node (lf 1941613) (lf 1130525562596212762) (lf 1941613) (lf 1941613)) (node (lf 3506547) (lf 7674737335355692335136) (lf 3506547) (lf 3506547)))) (node (node (node (lf 598021) (lf 963864884028997637) (lf 598021) (lf 598021)) (node (lf 26941189316623) (lf 837768490630152220) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571270) (lf 1117019159478976566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 7969714092754625363980) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715087) (lf 1026919677798285317) (lf 10805715087) (lf 10805715087)) (node (lf 1116994424494424216) (lf 136347898544156) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6376087631) (lf 1008918475173527628) (lf 6376087631) (lf 6376087631)) (node (lf 3244301) (lf 127552879132686) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868939) (lf 1008918473160097797) (lf 120409073868939) (lf 120409073868939)) (node (lf 127008023060679) (lf 8412724198492798189612) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 1135030259856408672) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 6789122479731647971354) (lf 3490125) (lf 3490125))) (node (node (lf 56628540203047) (lf 1117015861816655968) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465414) (lf 837768495193604148) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 16845668388) (lf 1957999) (lf 1957999)) (node (lf 3473791) (lf 11140464678) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1646737) (lf 1116987274514333740) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 136347495350300) (lf 1466419) (lf 1466419)) (node (lf 123709622509721) (lf 1008908577555464250) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121032793) (lf 107761535320076) (lf 8121032793) (lf 8121032793))) (node (node (lf 7748434236364146507923) (lf 117653515976709) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064504365) (lf 8043591158634331406380) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 1117012562409111630) (lf 6510338129) (lf 6510338129)) (node (lf 3522847) (lf 8191075026037589147668) (lf 3522847) (lf 3522847))) (node (node (lf 10478020867438799962124) (lf 119852807864325) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7047159881) (lf 810743598894448686) (lf 7047159881) (lf 7047159881)) (node (lf 15638241449) (lf 1130485979371716622) (lf 15638241449) (lf 15638241449)) (node (lf 3391835) (lf 7305757414586021543962) (lf 3391835) (lf 3391835))) (node (node (lf 7046766629) (lf 125352782102533) (lf 7046766629) (lf 7046766629)) (node (lf 6107619411) (lf 8265123228703135580212) (lf 6107619411) (lf 6107619411)) (node (lf 15973810384) (lf 138001326243888) (lf 15973810384) (lf 15973810384)) (node (lf 98959536390151) (lf 107764488110136) (lf 98959536390151) (lf 98959536390151))))) (node (node (node (node (lf 1204363) (lf 125353251864604) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 783720896249823260) (lf 11611234443) (lf 11611234443)) (node (lf 14564237461) (lf 963872580610506806) (lf 14564237461) (lf 14564237461)) (node (lf 2023651) (lf 1022439175700070488) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 963865986695086126) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 123151745400860) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569883) (lf 1008908579568877626) (lf 14698569883) (lf 14698569883)) (node (lf 2072827) (lf 6936669404126758780942) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 918836583665713157) (lf 2214797335) (lf 2214797335)) (node (lf 139100905971885) (lf 8412553061706957799468) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 9298194958719975735382) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 127553281785876) (lf 3309873) (lf 3309873))) (node (node (lf 10625756950164750401552) (lf 1026938371710943318) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 981896882577490058) (lf 981880384734838830) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941707) (lf 15234940950) (lf 1941707) (lf 1941707)) (node (lf 3309929) (lf 10737811488) (lf 3309929) (lf 3309929)))) (node (node (node (lf 122887) (lf 810742494416699397) (lf 122887) (lf 122887)) (node (lf 103915460059301) (lf 837765192095219740) (lf 103915460059301) (lf 103915460059301)) (node (lf 122610110882003) (lf 1117010363385823286) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980582645) (lf 8191029985643268849676) (lf 16980582645) (lf 16980582645))) (node (node (lf 95667109314694) (lf 95666438127662) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 1035951066443415580) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 9150548943038434689100) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293443) (lf 6936804512115580141582) (lf 3293443) (lf 3293443))) (node (node (lf 12416458905) (lf 1135009369000722437) (lf 12416458905) (lf 12416458905)) (node (lf 42336097181763) (lf 1135001672419491884) (lf 42336097181763) (lf 42336097181763)) (node (lf 8707908163813707907236) (lf 9298276025712291807322) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391803) (lf 10066722838) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 1135026961791287386) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027432077) (lf 1035926877187260468) (lf 14027432077) (lf 14027432077)) (node (lf 8389501005) (lf 1022420480244023328) (lf 8389501005) (lf 8389501005)) (node (lf 3219847) (lf 6936723459416915230756) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869320014184452) (lf 981879285692973100) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328842320922066958) (lf 981883680853491740) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9076798002144061472918) (lf 136347898544182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 6936714439023520940044) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 1035926879268028468) (lf 14027071633) (lf 14027071633)) (node (lf 11585104750433446215706) (lf 6862972516317008347180) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8523604055) (lf 9150621000632472748108) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 8191029990041315360788) (lf 3227925) (lf 3227925))) (node (node (lf 119859250946186) (lf 1035940071326973957) (lf 119859250946186) (lf 119859250946186)) (node (lf 8486466154191170060422) (lf 1008900882987483180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1135032458879664228) (lf 1908841) (lf 1908841)) (node (lf 3490127) (lf 7969714100451206758426) (lf 3490127) (lf 3490127))) (node (node (lf 783718705347707014) (lf 1135030260326170720) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1712209) (lf 8486421107193269551156) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 1130525563267301412) (lf 8523735119) (lf 8523735119)) (node (lf 95666571689989) (lf 107763280150566) (lf 95666571689989) (lf 95666571689989)))) (node (node (node (lf 7379454317793767374980) (lf 1135001673023848492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 102259816349724) (lf 12550840499) (lf 12550840499)) (node (lf 15101272217) (lf 1135009369000886330) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456441) (lf 127552744914956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182836929063844724740) (lf 119855693643830) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 9150395803058917769260) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287299617) (lf 1135030259721961550) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260709) (lf 6789149498030877360148) (lf 3260709) (lf 3260709))) (node (node (lf 2214813711) (lf 125351037091845) (lf 2214813711) (lf 2214813711)) (node (lf 15638012103) (lf 95665967775790) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 1130491476929937422) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539291) (lf 107762474844186) (lf 3539291) (lf 3539291))) (node (node (lf 11342766245) (lf 1135033558256893957) (lf 11342766245) (lf 11342766245)) (node (lf 1794259) (lf 9298140896832749518900) (lf 1794259) (lf 1794259)) (node (lf 958547) (lf 138003608223792) (lf 958547) (lf 958547)) (node (lf 9060139036) (lf 122058407919676) (lf 9060139036) (lf 9060139036))))) (node (node (node (node (lf 1597587) (lf 136347495137285) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 918828887084204060) (lf 12550758563) (lf 12550758563)) (node (lf 2007189) (lf 1035930175722176566) (lf 2007189) (lf 2007189)) (node (lf 2056371) (lf 78074720927756) (lf 2056371) (lf 2056371))) (node (node (lf 774698310208405636) (lf 1008901983103090734) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973625493) (lf 8456355868) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843419) (lf 9150620990736868098106) (lf 1843419) (lf 1843419)) (node (lf 8389566525) (lf 6936696425724523053070) (lf 8389566525) (lf 8389566525))) (node (node (lf 3825410069) (lf 963872583764852794) (lf 3825410069) (lf 3825410069)) (node (lf 1540280) (lf 837764097147093036) (lf 1540280) (lf 1540280)) (node (lf 57731139018789) (lf 8412724223781565628506) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 5903651740395191353366) (lf 3424565) (lf 3424565))) (node (node (lf 1335331) (lf 1135024762902249558) (lf 1335331) (lf 1335331)) (node (lf 12249124497688531386436) (lf 1008901982499110958) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 1022439171270885398) (lf 1958091) (lf 1958091)) (node (lf 3506539) (lf 7969840204539308245024) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1171591) (lf 94567060127788) (lf 1171591) (lf 1171591)) (node (lf 130304812884109) (lf 981880382318559260) (lf 130304812884109) (lf 130304812884109)) (node (lf 122610110881943) (lf 1135026961187029046) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549861) (lf 6936669403027247153164) (lf 16980549861) (lf 16980549861))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289750265880) (lf 1035953265466703900) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510338135) (lf 8412697194487219961932) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 7674692289463813898254) (lf 3547567) (lf 3547567))) (node (node (lf 1946378259) (lf 102263507894330) (lf 1946378259) (lf 1946378259)) (node (lf 13758931139) (lf 8412679162496524402732) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 9150612004428334268512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 107762206408726) (lf 3522875) (lf 3522875))) (node (node (lf 125905692598437) (lf 119855828156506) (lf 125905692598437) (lf 125905692598437)) (node (lf 15906480269) (lf 7527109350565335220276) (lf 15906480269) (lf 15906480269)) (node (lf 2072813) (lf 1022431475360464928) (lf 2072813) (lf 2072813)) (node (lf 3441021) (lf 6936804524210208047140) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1384583) (lf 1008900883591462956) (lf 1384583) (lf 1384583)) (node (lf 1071952929991475342) (lf 1116991671687872540) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12691792317210438467608) (lf 8043699252721969889338) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986667575) (lf 846753699786522636) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1135006070465789957) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 8486285994806401679404) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160269373654) (lf 981902372551442510) (lf 123160269373654) (lf 123160269373654)) (node (lf 3375389) (lf 84672327663636) (lf 3375389) (lf 3375389))) (node (node (lf 33537319477275) (lf 1135019264605519877) (lf 33537319477275) (lf 33537319477275)) (node (lf 5436416071) (lf 9150620983040286703660) (lf 5436416071) (lf 5436416071)) (node (lf 15638257893) (lf 1022398488668962828) (lf 15638257893) (lf 15638257893)) (node (lf 3473751) (lf 6789149501329412243482) (lf 3473751) (lf 3473751))) (node (node (lf 1035923583015338118) (lf 1035953265466703877) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632368042000) (lf 1008905279020580916) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958063) (lf 1130506871703568422) (lf 1958063) (lf 1958063)) (node (lf 138547525812229) (lf 127554489745446) (lf 138547525812229) (lf 138547525812229)))) (node (node (node (lf 10403029131) (lf 94566456066055) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 1035930175722176540) (lf 12550824083) (lf 12550824083)) (node (lf 9150593986187843141784) (lf 8412679170193105797178) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904835801273) (lf 6936642382528994508814) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 810731505810817156) (lf 125351036895237) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810909) (lf 963864884029079596) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321425) (lf 1135033558256894030) (lf 15101321425) (lf 15101321425)) (node (lf 3375405) (lf 9932505108) (lf 3375405) (lf 3375405))) (node (node (lf 6375612431) (lf 136348502523982) (lf 6375612431) (lf 6375612431)) (node (lf 14564335817) (lf 8412553062806469427246) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 1130512367651176462) (lf 893003) (lf 893003)) (node (lf 3424613) (lf 122056126218266) (lf 3424613) (lf 3424613))) (node (node (lf 15637749925) (lf 126452763705446) (lf 15637749925) (lf 15637749925)) (node (lf 14430134467) (lf 9298167918430513791028) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 15235252284) (lf 974899) (lf 974899)) (node (lf 112155286536197) (lf 108864805060676) (lf 112155286536197) (lf 112155286536197)))))))
set_option maxRecDepth 524288 in
private def p28600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19542e883e312aa25e42db83890e11445e2ce85a904ba01dc01f88a5222b37cc6f1824f1af9444e8178724a223119c364c0570d921d9a363c6c70f621d6a887c59d0bd127ce4f889f300ed44362ce910b8ad617a2884c0d100ed441e88286991a5a1a6c64d8ac3028e36b2882c6990d3605523bac46b08a5055e32b84c907de12243ba877b0e7a1f4416b85870d4d05560ab801702a9440e2668ce6a1ff177c13050fd85ae438424750fb83d606d285bc27f04fa42da870c73f0e8a1dda86ac65f21c11d763d9875c97732ee45e582eb85d63042824d049219142e63bd8756a0af1a540a3905697732ee42df8c0ea1571d1439f4bb9977243ea851c729213b1e943c64bb997721f243dc82f70d2a16bc2de8c03212318c43504bb985ee1cd41038bb9204b1a5484e4751a0961ee2360c3ef0966121a35cc695029612e424544578f921d42175c2eb0ede1ae43e5845717c6175c87e449b8a26428a175d0d5181e0bac2de8c030c621a4422b8bb914be196487f87b90d821f1c35385d717c50bae8128b6d04361a6c24d90910c460baa848c49b0d22115c85c8bf5212242ac24550b9a04a2db410d869b11ba236c2ef82eb04c216b413e827f011242e2870c105056943361a6853e893704f48128b6d04361a44870869b11ba236c8668bf50936053c0a690af0bbe16b286ad02516da086c86a50ff8d2216bc350830121f7170c57b50cd88ae42442455025a1f62fd422b9025181e1aac5fe90cd21fd409687d8bf50d22115c812876f0d721f2c87f510186fa01da87fc5d908ae43f68288bb8a1931dbc3cd90c8a04b12b45ec902514bd43ee2528c0f0d56127c5fe50f98d92015a396c7b10e591da63b487318ef21cc2872c46921c943de2a68576a1eb0f8c2e085eca1e31b0437f50e1a1e20c1c57b8a5f21c2115c46d84a917b243d4035806d03360b3c19250f58732024c0538e74a1e3297c22b90f1181e43d457b83011fed43363e586b90ede42ac86650f58b86085434d88db05c609f487a8241063e07f40e350cd8d26122c1c490cca1eb0854120831f064606fc879c137059d43c625590e0a1df177c2f650ed8f3a163a875c5df04b943a634d862504fa09fc85c849c8f771ae43dd42e78d36086c17350e7843616b2868d0d10eb943961fa84528edb1f243b650e1a1c2437434d864107f5438e2ec9050a1c30c2486e50df80de01cc0ce50dd981e436e5fe86ab182143660828f46a1af039c08850d586121a6c171861307f716fc35143f987f20fec01150d38d360baa22bd0d31821114622b861908a1434e26c8be2a1a31ecc3e650cf8a26150a866c4a917b1432e0fd81f70a6942b62df90aca193121c301858ea18f0e9484b87490c06431636087990b1d430e3a7877b0e0943062af85e8a17f1a6c17350bd8d361a8c30982e28d7b1af43ba50bb8f7a1dba85cc393004542de1c8838d004542d6824876ea167007c0a950b1a14a1f32857c5190a36008a3a6c7a50e99425684a83a69f1f17347c750ad8d36190418486a2a157050c52f50a984360982853c5150b923e3a848c38b17c51c3e84887c68e13144c2c7879b0d721c243c487cb04ae150c1e686a68d77144c39b873b0d721aec38487890f3a095c2a183cb0b1d1afe35f870e8e171c2c852c7b30f154086810858ea1470d342a150a18d4e423c128509f8b1e1dcc3d2879ca07f40fc353509d84ea0b4a84dc2570b1a0f4284cc20904ea0b6a84bc487074a42563b687c90e91424e3b690918f921ee212ac6910d4e423c12a470d8f4a1c32847c70d0f4a1f3a846c1d70bc2076a845c04303ae17848325089857e015c39786c98f461b22843c32b06a90aae01881f70346071a150c2a10c260aaa842c0e501c6189a282c27705c510f628285ec886f10dc21e8626a10700bc0998076a10315341bb906ea0ff068c0e2507d8c920a9283dc50307d53e567d283631f593e3e34d82150b59078e0f48f9503c63e3a0f4c1e903de3e2a837c04320dd41e602181f900ed41de07080fea0eb038409980fea0e708442e69071871e16b237ac6f504cd41be0ed802106ad41b6022837700ed41ae11d809ea0d3038414f80fea0cf027c05085cd0481027e016809e8deb1c443db86f4a0c3010c830506583ee010c0d181daa0c7010c0fc906183b6002c03b505f8e6e1ef4374505d8d1e416424582d50eda17e482dc6c10f721a8282cc68f0e6a1cf436086bd0f721dd4244848b0bee15fc350418b8156062a81ec6950712051c81e86c10e6a1db482bc2d90c0e123281ec6df0e9240f40b750558d2e171431f86a2a0a70b2c1668076a0a31a4432c86a68af715ec2c0860905a61eac3d98738a06f1a4481b90310d4d413e380874b209b40b42c683a6a0971f2439a50498d721f2a823c3d9208b0e1c1d24405880a1272821c69b042a0c1c173502d8b7640b2820c5cb062a091281fd03105ad40a628886350b6a40a281ec4fb074940ee13b82a8a073145429950258286409281bc69102820bd410382d6a06b0b1c152437b86f61a02819c515068a14e2818c7cb205f1ef439b502d812608ca815c27305a540a60d98528a04f052c10484890c0e0b6a812c3890915408e2c787cb20431ef43cd501f8d26052c16b501d8f921f1a80dc6bd0fa14066049816e880b100c2028022a02f12ec1c3834d079d4056104820715c1) (q (ReplayFast.packedGroup 6 0x27e433085dd03ae1542059c5b5000e016403180b31162002c033853b03b21aec4878069001a016429d83550caa08142eb8691005a00c40e783cb2142089c1148e5a8d77019c02c800b0a760764034800d06aa19542da88b1040a001c03180b30bae1a4401882ed121e073c1e586bb03664094470830512710f2e32a85d70d22073c7548fbb07961c222d4c5150b511a36016803104920bb418888e104861a44101821512721a9c13987cb205e0b4a306c78b0f661d4a2d4c6390ad614ca126c24d005a00c488785630aae229448186990d1a16a434d9117048623f41f1892d113216c401780310c3e18344538991858e0a9a496c9b7142224e44fc887713ae260c10386550ba216d425b838b21921ef43e586a691fb00bc019861d0c1a1ed403183ea91e711ac22748a78c621444346889305fa06cc350879b0a45227e3d28780913321f4355885c9127239c35588cc8f6b11d421047a98ba214fa1eec3dd0d8f1b1c02b479b8efe1ecc3df4737825a01da126c24d222d1b7623d86848d8b1ed436e46158f7a1ea4304424d914a1cdc88785631206093436288930b3a010c2d4803f04be185488a88a68c2b167402185a9007e097c30e80410c2a011422a88991c161e6c7034899808623cc49688989127185430690530d091ede23e80f50ec61b563db86d48f37167401f85a904be0104214834d1b2a35bc6c9824f11251b161f483e50d3212ba241cafb05e62c7a23ec36708cd0ab636686c4849b093406b83e901a211ac34c84dd1afa37146c082ad02f63682156c06b00b6043a126c67f0ac615d42ab85a90b3a093423e850308da302c8368041007e010c12f82ad090636546d08d6f1b36093c1e68892890700fc3cd8d7f090636023cdc2ad008616742d4803f04be1e6c2418dfd1b9e37da241c42d09051e6e021859d0b5200fc12f8df51b9e37ea241c69912da268c2668990855b010c01f80411af2364c6f38deb085a0f344b6424d8c6216c4288868d0b521674235847b00ee010401f80431352097c44f88fd137e175432e81cf0a8235e46ed8dd91b261e243c5824d055a1ef43d9879b0f521f342c7860907de120c35389a2937f280435589ca91fb23f4355891493531a644d486ab137d373e157824f1111227e45c86ab113d35f66be8db39b6612cc25a84b719d136ce6d98cf9098e34526d9c4c9099a33826bec6991afa349c683cceb09a6341a6bec69916c212ee68684bb19e52d8625e84c119bd1cde8878575120616742f6873716c11cb6097810a857f09ac15f872d0e25302e23e8c0587d201da5b0c6150c1a1a142d4859d1be60c9409c80d700ee00fc02182611afa378c12788b28e6f443c33f859d0bda158c2ba8557114a147448185a9058e0b3439b8b6120a641e401f89fb1222097c49688b296c316742f685a901aa035c1f480d104860aac6f9825d1c16378c6de8d7d09f2093c5ce47378a3a072c5b0807701ae1cda5b0c879180a238a39bc51d03961444346861d0c2a01dc06a83e907ca36cc1ac8dcf0e6e04045b08c051826338c6054b6196c2338c5b44dcf8d32373c6028b4b16d2133459b4dcf8d32304c5fb84cd17c936ce30e86151bae040439b84b1089e373a39bc2b70d1a1a6c88185b51b6630146098c0b0caa1cda6d9c69b179a32540d98dd509f236ca824c6550cba316239bcbbb040e1a3482482b30e4a1cac3de87450e6e1f4c16982ef1826174435350498d321a3461f8c59185a1744353838920912eee13982751775440e58e8b6116122da432c82750ba21a9c863c2b30f9a38663d987269baf1a6430e8615218e115426e8dd71bee38646e28d6b045213e45aa50c78c3a185425884531b9d418e31a8def8f661eac3044ddf8f960a2c38ec7bd0e391d963d887648da71ed43694dcf8d32372e6a88d3b1a0a131c68e4d519aa2440c6854d518992134c6784ce38caa174422a845309620d2435390b10a7d334e84e873a8eb31d64366c7b70d9930160d98dce93c70bdc1798838925b073c6f148a58b3a442c481859d114a15d42f449038c2a167430685730bce234e1bf8680914b338c88390630b52167434d85ed0bd2158c33f8c05114a234c06a8245058e240c8868bc892070bcc88c48d3858e234c829892b05e62342469c92d05e6234a452c5a90b3a326c8308ddf19a600fc4f1890304be073c4524cd38c3a183482990830066108264dc0d7064530161eb86990d1a16a434d8d571a5a326c4f589ed1aa201dc16385d101aa0fa41f28c05048a350467e8cd316b6072c25b838b0b76081c1778dcb218e08a46f7511b81ae01da671d063220e183430a86830aea15cc2ce85ed2236338c0c78326a23727ac4f6807701ae0c9a88ccc0505f2296a883d063220d443617e8b16a20f0b3430a860d0d0a04e419350638c2a1834831868508f64464831910d220e16742f68ce38c1a185434185730aea1a1467180d70649338e34c89f3135a1aac4e2846d0a1a140c6718dc4a233063c8318324a22f16742f649ad935a26ac03b4ce38992133467149c59386271403b5063a21a441c88782010ae6158c33f82cd22361a6434685a90b3a1a6c2f6911d0d56447c831911704ba26ac49589e1138624044518209039e446288fc5a90b3a016c1f480d104c237cc6be81dd1732093c6f1511d93e60fa46a184f91c15446e18d8dbca233) (ReplayFast.packedGroup 6 0x1ea430486a70856226423688508e4f01a4033806300ca01641e585630a86155c059868f006616a439385b90e6a0f26495890113c227c4103865d204a144c2e8873b0e7e1e943a2878d0f3a1f4c3d4858f0d4e0f244bc473580c6019c03283cb0ac601a483085df0a86155c12e82030f32229c31885b90d1e1cd23ccc6310a2216e42ef868f117e24bc49f81b30caa1744724891b0f921e1c3cc87c70f52163c1e486a68e6b081c0d98273114a3922393c06900ce018c03280590796158c2a185571afe02cc347883910d2210c43e86330a2609cc32a85d10e121f043df87b90f4a1ecc3e4878d0f561f1c3d486090d4e0d2421583ed09622264428846d0cc6113a384c0330b521c9c43145438bbe086c830825c80b302cc01985a9005e0164005803100ce150c384863d058e1e04150826f0c36075c17683110d0637d42ab868f117616e44c8820705a61cd439d87c90f4a1ee43c68d6f2122228a6b7c9cb120227844e4c5131391272e34790909393175432e8ef6932316e4347892b111623a449785110c62073c2ea865d0a82416c3c348bb90d220f441a88430a26175432e81cf041235ba384c0b30a863aa43848883117e0824453c8a70f721f2439a90251175229e01985a911a21e2e31887278b621a8634786a08e1302cc2a18ea90d1e00cc2d486330e1216e439388a3139624aa393c0b30a863aa438481b30166088c754803106323f0a384c5430d1e00cc2d48709114624ac43189f10f1617646f585571bf6278439d85130caa1e943c68541039e2402384c6330a861a3c01680310b621c9c1388709106a222c121820313211c2602c80670016075c6fa85b10c66150c347802d00621c22393c8870b6218cc34789cb0a8623a2384c727114e1e2c1218557040616842f689c907c6272c2ec8659125e246448d81cf070e1c224e4c5d90cb214443478ef11bf61cec35587a513921e3477bc1cf0a813bc635589269d5300b401882ed0492278c45f82fd1085368608f908891af43c439a48a78c661a3c01985a9106a210c4318dfb0b6223f2393c0330b5236844f845438a8618f413b87808a870164033800b03ae37d4018802d1cb600cc2d488a70a861c9c17e888311ae073c7dc822d1cb91c9e0178031106a20e443481cf1f720a1c77c454380b2019c00581d7005a00c401985431d521964393888311a2235c2ec82050a22073c7eb8fb91cba147c11485410e160942393c05900ce002c0eb802d00621c9c45189e1039e3ee472e82291f9d1c9e2dc805900ce002c0eb8065001206cc08582710c6600c47dc8f31055e0a2c34787270e453aa601888b711ce27c44ff8dcf8366373a2a1c68f006220d443e883910c621a42ec86590c6616c40e78fb90a861a82453c031005a396c02c80670016075c0318007120222ec443883d0b6206cc10282fd114e08c40578fb9049e3aaa453c2fd0c6216c434787070e4f1d143e286a08e3714443be871b0a460a2c2ab82b70d05150e13885110f821efc3d287b30f1a1c9c2a1854105620d242ab851f050a229a6fac5171be9396e10a82429ca7375c76e4e498a221df429185570bd1382e7df8f2f055e3eda703c7210e071e943814dfd82c2368a6fdc209205537de1d583969beb158c33086ba9be73d7c77b815b1f2137ae2b18de78bba17a26f1c63b0d05376e1f784c909111d563d287549bb300bc01680331e1a3e8c0b38e6e9baf375472481611ea137560ad81671c7d36862d886330d1e24fc45b89cb841209cc4c8c2d311fb416c39a4781805e00c44c840b38166158c4fc8557006616a44f5806500c600bc01888fd1396177c6bf88770bda28446ea878111c218f416382a70c361a14286819c8f03174432a86910b6a144431a85230efa1dfc3c087c90f661e9439a87870e021c842a081cd04ba080c10d893904e60bbc6d04dd593f228442e886550d220194031802f0062019c03481b311c218f416382a1054e243c83082ed060a186c12e89390d0a080c812850d0e7e275c3a287d31306130435349cb8166158c4fc8059001600c403388b103b2272c4878dcf839e3ee26d0c2d904660a440b08826939702cc2b189cb13f12eee34a820905a523f6059856313f2155c01985a913d6144447e85df1afe21dc2da8a110caa17446cd88e10c6a06cc291877d0f021f243d287870e4215040e68323064a097417682b704360a2c5dd89389b370b1c1924d958516364e3c087a50e4135fe01680311af3084412148fd8166158c02c800b00ce22c40ec8d790166158c4fc802f005a00c448781cf1de2394c47e8f8a9afb1dfc3d987009af302cc2b189f91162272e2ea8557006616a44f58511005e00c46bc88e10c7a0b1c15082a7121e0bb4188830504de19740e78877127215041028695139535e6059856313f217542ab80330b5227ac288802d006206cc43b82430492080c10a82ed12721a54139890f0cba073c6b7c5411397334c16949bf8b4217b24d4c70d0e7524b678682851fdd240e0d98dc8816702cc2cd85e891fb059c41342ad855a015a453c02f00663bec78c853d1e3522963e4873505a51e2e01680310bd2168412140b38c7602ca35dc5dd0aa102ce50889830166130426989d7133a1a36331846d0d0102ce05983cb8bbe17a2059c5d70166243c32c868c816700cc2d489eb00b2002c03388770166))) (q (q (ReplayFast.packedGroup 6 0x3b4211ec23d0b5944ce095810aa26307042e48538a25f081c16b512d842a0b8a895c2770c4d44a610382d88d8f1b1c1ed5127810e02da892c21521a1448e10f822107f14486040809ea23f04dc03b511d8f861b940b750d1860a1412218d0d1086144660a19018a22f069c0e1511581a20982887c32b06a544360fd81d6a217421414b80fea20f0bfc35043438b8e0d0c81c46098d7a1822846c5c52119440e04280aea1fb039c87dc12d021543c62358680a12f11d484b476187160fbc3c4878f217642e43b0848f07aa060421a421984c2098c10c81daa1db04cc07f50d784360b8a866d08f0915432e39f876ea19309cc16a50a1810a02da84bc63b0d01424684280fea027015c38b826a9feb19cc3378ff49fe7404c7f9508fa1261a82362c1f503ce1502083c1070d8a1ad2846c63f2071422e04280b0a10f0e243605019832a4062840c5c70c8a0d1481c47b187b21ec23a8c2090ea141fe18490548ea30be4350875105ad41ee06880b4a0ef42ec24450138ce2404a83ac3ef20d30e24243506783e24222830c6370d05416e1c58486a0af039c085503f80ae1c5c136501784120b6a78dc2050efd3c3e19583569df740843c44e5b8d7a121a091c12321111c6e31a871a99c71a446714dfb807a3c3a6edc69521f9375634990969817081c78d47d5807e3bea3dac5150f691f261f38c0a8f8f0e2482b41578d2a055a12ac5d904a9101634c84048afb00b4833457b8afa15ea1bdc51506f51ece32d90cc8f63174c80b47af8d221f1a2a0c5130a811c9e34c87268f5b05a46ea47a98d2a37ea3d3c5130f511e962e182488f47170c72d47a18d22376a360c6930d811e7e01490fa8f2b0dfc83d4793826641a216bc69505ad148628885208a7f144c29f41b7805206da0dac02903690cf6015833c8133009404c4095804a025204bc025012d026e012809a820f00e408340f7804e03da056c0370159074601d81d081f3009c07c40f5804e03d2365c7c90d951e1e3e48786800b1e8c00247478f461d1a37bc7a30ded1b463d186d08ef71e8c3ca47158f461c52359c7b10d651d163d887928daf1ec436b472b8e8a1caa391c7450e451c1e3a287068ddf1d1437746e78e8a1b9a3b0c77b0ec11d3e3bd874e8ddb1dec37646e58ef61b923bfc7a521d91c7e3d9871e8ed71ecc3bf47438e861daa3bcc7430fa9083e3bc820e8f2f1de43cb47418ef21d0238bc7790e2d1be63bc86f88c131ebc30446fd8f5a1822365c7a70c11163e3d0858e8d871e7c2c7420f8dfa083a02bc6cb00ad1ad63618056800b1ad400246b78d6e0012359c6b3000940ae2ec8691028e082481f473f8e7e1d143dec7d30d4d1dbe268814b05aa181c34882d70b1a17fc2c386a70f961ef43b7848e85a71a5416942db8d2a0b6a16ac69505a90b6634a82d88d4f1a44353448b8d26122a247c693091d121e349848689131a4c244448d8d261232291c5110a45149e28885268a4b144429245298a2214a24f0c04513c125e601f89788e5b010439647818c7a1e0235dc5170d75093634b824ca037084487f43fb8d2e0fea7fcc1f721153f3e021908c9f7714548654f9f808a421a7cec04121ad141634d85049f2307dc83f4f8b805e41d27afc1fb21013cbe017907683af010c0eb41d9808607620edc04303b5077e02181de86af01141ab4355808a0d521a9c04506a50d66022835883bb010c0ee41c58062071224ec6990939029601680a4814300b405043338a320cca07fc02f01fd02de01f80b68aab145c2aa410d80820432088c0410221043e020810e816b00fc05a40af807e02ba058c03f0161028e01680a2814f00b4053410b8082042a29ac5150a69154e28b85528aa3145c2a8454f8a2e153a0e1c0310385072e01881ca838f00c40e341c9806207221a3c033068d0b8e34d82e285cb1a6c17242e98d360ba229bc5150a6d14e628a85388d471a5c3514d6f807e35ba452c68f11491c2601887088b5316f42d44d7f8b8635fa78dc2f70296416480f47c789ae1f1a78cc4750d113c3e065835f07b93bee0578087011302242d64ef7892a0552778ce311da6058478f4ea98b4a088410f862707ff0ffc20080229c9339247ce84f51f3d392627d84f91ff11ede090802b0f6d15062e885408eaf1a442eb83d10d4e406c3ab4d6f81a225e25d2c21101a2035412f90650485278619783549323183c30b868092f30224058492f807e010c12f491b8bb213640559051211e095a47ec639117715ac34048a78b6a06cc11848a58d261a4469d4869808a11423e3c5d50caa1a9a3dac51b0b4a071c12146dd870e0f641e845338c761b721bdc63906f614ca3d5c6630c761e7623586848f3317642e88ba48f1b0fd4210468b8c761ed2344c6890c161a2a393c63b07ee189a384c05f0026071a2a1ce811e220f1478744799d9a402c1e290068793003c0088152816718ec23c868080b301a40338031005e018c03280b300b20f2c2b1854307920bb4754842b858e0a821e4c06900ce018c03280590796158c2a185571afe02cc34780330b521c9c31e82c70f0209bc30d86250d0a10ac2dc83c90b721a3c384820705a618c439ac68f11f91c26034806700c601942a1893f005e00cc3da8ef088571a3c01985a910d2218c43e85130caa174431887090f821efc3dc87a50f661f243c687ab0f8e) (ReplayFast.packedGroup 6 0x16f42bb41d18a0e17b2001c3770005068602b871704d1028e1bb8358812f0b0c18e4055875a0ee42d6401583da00a401c811921f1003623f863b0cc2189a000cf9700aa3e941af8fa70002392c1ae8fa3076a03541b78fa90f2a01547d2835f1f4e0004725835d1f46035400691d7002a01048ee401580aa3e941af8fa70002392c1ae8fa3076a0354006802d06de3ea48eb835b082e3ba42f18015068e15bc03b803f0341005602a8fa506be3e9c0008e4b06ba3e8c1da80d5001a475c00a801b065a361c051809703fe088c36d8f8c836f427437e40558002392c1b78fa900aa3e9c8ea843b0886473c0d0cf291f56061c75040f38a560d1a02ac0011c9600348eb802d01aa015204bc0d51b7636f488080a1014e16b403f823f1ea6058c7cd400d86de3ea41ad8fad1f2a0db41b48fa71f4603541da910f08d20faa000c0011f1a0dbc7d4835b001a3eb47ca83691f46025c0fb910f1f3e110435d409b81b203d204bcf951f5a0da47d1836d1f4e011401891d706b601dc0688ea1221e0dbc7d4843b08863eac023c1871e5100361b78fa908260dbc7d4800d1f4a0d748f4400d86de3ea41ad800d00023e340ff91d7006241b41b78fa906b636ec6de80470df63e8c1b28fa701a23a8404b80f30c4e026c125824f03ae3e4a079c33108720d4a04dc28323c23ba40008f8d00a60a647cd816d23a603e436b8712808f00047c681ff06de3ea46dd8dbd008e3e8c20485310c4e01460d381c6808f00047c681ff23ae00c483691e11dd236ec6de83651f4e03447508079008e3d4c04b81c7038614b4111805102da3e6c11b85e30b5a023424c832f1bed014603c83651f4e0dbc7d491d700a601441ad80950d9e1b5c07a80d91e52110c283847f0ac20d6204bc0011f1a0dbc7d48dbb1b7a069c2038626808f014c028804f008e036c0b080f50db21b4404a809704460cdc0e1819f0009026629781c6801b15242208358800300048f08ee880030dbc7d491e923ce0744114836f1f52475c1ad835d06ca3e947d3850700023a841f5800d00ab4744836400d800e02bc6bf8899095a21da000c1d123ce00040068f93034208a4028804f008e015403c824f0dea1e7c0db80f306720cec35986cf013100368eb835b008607ec03b800d1bb20d747d280038a9a0d52000c2290002026c7d2835d23c9000602980510002000c37c409b83a2479c8eb804504521b6c6c38fa306de3ea4029809b0db2477a04dc05100aa1b4437b809b067606da36dc05300aa07ec1008f931f32068414280f90db606d28f4c4111f4507460e891e79f5a0da48f2c6fb1f45074611481ad06de3ea41ad86fb1f460d741b28fa51f4e034475081d123ce1bd412791e4a3cf3e8c1b28fa706ba3e940d6836f1f5201541ad81b7034247967c9854d23ca19142f2853883a31bec7d183651f4e0344750835d1f4a08a41b78fa906b6147419d91e50a7615347c981a103a11bd602880550de94796036857723c711ac1ac51e186de10547d451df81f20a0c1428f99236b19fc16746fb86de10447d446f9812a46d407a436f86ce3e8c1b58fa707620dbc7d683671f460d847d2832b06b61be20e8c05100aa093c03c81d101321b3437d51dda3a2361a8ebc35b23ae3ea41b38fa306c23e94195836b1f4e0dbc7d691df076247728efd1d71f520d9c7d1835b06c23e7c7d251dd8abe0d1a8edc07f01411be637c8346a3b3022c0a946f98abe0d5236dc6f90db5475e09d8324a3ab0d6c1af83651f4a443c7d140ad80f202b28e9c05100aa08ac13351d184020c928e7c07d019a02c2880c08101aa02826c3c033220113de01380291b0d03261b584f701920f721fcc64907f210823cbc0570f2e15728e6c3ff08a5472e30d862508a53c3e1b88f0ea39308240c5905f05ad246e0e7891aa38f024c0b951c581a6029a8e1c12b021d470606780b4a37f02140a9420f841e1ada8dec5d90d4d46ee0c08ea0a3731c7c14651b783de43e28dac6d10db146ce10d90d2a3630e241d351af8eda1b7a8d6c0ab1d911d663ac8098a357039c08651a984e20aca8d3c209203d0c3618686a2a34b06b419a8538a347192431351a18b96467e18a86a2a33b06cc31a8522a337163416d51998bfe1a9a8cbc2f30f514656183912ca327155c29151918c821a8a327c64f1bdd463e32183130d4546362c086a0a31708441305189842216b28c3c14b05b146160d9828a9d5309dc7548504a3070e2c2ed83d4a3030b74313517fa16a122a8bec1cf21a945ee055838704ae1afc2c7517982823dfa8bbc2f9028e44fa8bac46d22d145ce3328626a2e31624243515b8c6616e48ad4157828e055a8b7c305064145b6182916b858e0c828b4c6630c79441e3199106a2cf0be482c876ea2cb0fd422a51638bae41428b0c5b70d41423e2db908e8c7b18f41638684a2bf04a4085515d84ee0ba2851c65d039e272485182b0a2b70bf435051598a2619746f7515784ee0b9278dc5db1e35455687086b8a2a7086c8685151840e0bdc81242538156176c129514f82ea3d128a6c6cb0f71452e15b87aaa2930cac2105147858e0c7a36ec0ab0bb61b7281ac63d206945162d58244a2870e2c05585db07a1450613a82d4a27f416416a513d85f23db289dc12f021d44e60fc81dca26f01b4038819ca26b050416a4f4b84ee0a92768cf4b02f6)) (q (ReplayFast.packedGroup 6 0x1a6c8955259870e0e7a8a6d10704e2453292bc6110c321a1292ac5190a2e188430b844f06e60d52131c26319d2133c686426389aa132c679425b84c6168412d5253842243dc122503584ee0c1481a52518ac61a22927c2f714f94936067908aa4970bc416a524981a6491e03f809e8137045404d5245a1f21d9c23246cd8b8e1b32921c6d901ed490602a80a0a47f00ac1b290f8a47b033c90c51fb81aa47ea91dc0d1016148e614282c087f3005c0088009003a0fe291bc13907b548d613d907ca46700740eb45478a8e177c0ec452ba36a071c04c852aa46314c42bb51b5827646d2917c54d03b548b61b98352a45719140e35039838640e40e3522981a60282913c3c500f1489606780b0a447034c04f5221a1d2097290fc20100ed48762b585bd0bd1486e1ba83528de31b543788196819b01f406680a0876b0ed4050457d80fe15f290cc009002201da906c3ad2419485e1bf80d707d5485630a8789219d421607f863b21090d5e331866106ad484e14a81c681070a747c540818102020c2d6476988ce1da416052118a620d1a7adc1f71eb548060139200a41f170c2f64759819a027a22cc3f508b10f6e01680d300ed01e61b280bf073a01e43ac83da846b01ac03985c107d508be117858104694836097843f0219482e073872ca4130fd4235863b0841443e1b8910e9c4300ac1b390f88f5b1eb4710815f1c4d481e321863f038d467e2e5860f233d47fe8ff816b02be3582902c6210c1e480e19a8420a40343e436c80f4a3ff36a40ae8d66a3fb00c40168246a3a3169431185150a36183c122824123a20a940e351fb876e02828fcc00f00b602828f8c29f23e147de3bf873b05b147d6372873ca3e704a406f80fea3e3145428d8e16a3df005c05051ed818e40fa6dfc6170c42145c28c835508a91fc63f88dbea3d70b648f4c58d0919385628a851b03fe071a6e0c06300da03543da4dbf9b7e13d46e041a1849e06823f8c4f909f638523f6c7ed0fe201da8f3c3b123cb0de41a351e1840217a28e8c02f23a1477e3e5902f05a947760ed825ca3af0aac12e51d581aa0faa469c6170c1e0e044694ce189b2338270bc1fd038d384e31a851f0515341e6d98d069b3f384c70b84291b3d474e1e28dfaa3a3038403f90aea39b1ddc85582d4a3470e2c2455193899212dc63e4c7b98f612f4642474786ee1d1a364c6c908bd43de2c8859904c140e62e490388e8f07ec87b444d8e8e1d9a223c447089a189a874c1f903b53d6e0d181c29de7071c15581ff0aa1376613e821f05c5290e09880fe8aab1554886854e947f14e40ff903894733d6c72b81611de51fa606791028e23189438847178b56087c11084048a070fbc247430d9496376452084ab061a28fc524430d8a0628f41868475147212ac52486b30fd21fac84783e907ce414c6fb8a3b0d1206642ab8563064e291417685d30f661c5c3504503861a1fa43f585031492292c6ec86a91482291c2368a43211f143c0cc819b1bee15cc2f74df7a0a601dc2ba868894871fa43f583e907ce414c3d545218b3e165c2f64503949612ac6fb437b8cca1102186ca4b06f6140c5238521148629242df830c9487292c2818a3f8d52291a290c6430d522922281c503147a0dec238c46b22d10dee52586910a0628f425886b30fd21fac5198dd9148212ac26d8a49147e28ec354838b0bae291c51c866306f611b45218511146a196413891630f9e1f3480e889f0efe37bc10183ed08e2285c2e183070f56148412082cb003a071a238c1b305fa18ec38d437b8cc61a6c28a85bd0c7215ac47e85350d060dec21b847103fa09f403b81c3060e085412280d50bdd42062f781ad23253e9628b86651f4940ce1de84209f4b0fd48d14f95a11e41d26fbcdd9148117c618483fa8a071fa43f58df7095629242f88a4b0d5217445238a450ac6140a2f8cdf70956292425887e90fd6292c51d86a9148e140c2ab8563148a1ecc85287cd20a228d2281c5030bdf17c42c885ee8a070fa428183e720a61a22754c56b0b7a17c251cc4ab149216bc2d885b7148628e42b583e30be11ece28987b29bef29045258dd98d5a1aac5238a490612361e31b83fa8f3f04ac086479584e2197c365472b825a043a38bc7870f711c4624e839521d11bf61fe844e8df7172412245218c761a1434090ed0aae108419a85208d9b191481942678186099c04a86cd0e211be62af85dd0bcd1bd63bf86fc8db707fc0e546d184e21b2a359c6b314821b4452186310956292236bc37d068d1b463688a490d6612ac52046d18d6629043158a4708ea18cc519856b04911ace52586b30d5a291a359c6b3148618d451986ab149216fc36846b38d56292435985f30bee129451f84b720d21af43e885a9082223f43308a450ba21a9a368c6ab231e2922367c20705a51ace35986ab14911ace2568a388cf7081c50b45e5868a16a22a4c557210114b60d181d68a5714c42104499838217241204249858e1a220dcc249048a06e410b802288831a6c75444399392073c3c8872b056910262ba805900ed0ee607480eb076719ec33a86268213007400b8109239906d614281b4875b03ac074862686df16442cf83c0867709f410f82e8867304b40fc82ce866f14ac1d98346866317942f185ac865b19fc1c18577065a14e2079c37d0b8203ca196c67f04d3) (ReplayFast.packedGroup 6 0x4d7e108825ea6bb165c2cf85e8a6b7033412f45518cca17842a8535980da01ac16753578b8243ba1a7c665069e113a9aac5d7171d24be10892bb0b86177c87783cb048224bc0ff8c04a6a70f8c2f745538bba154a993c2750bbe4d4c5a585c30422091467891cf2132097c3e681cd264d4d4e36790ab26a31f4c9a7d09919e106de28981b71391153e2b286650bba0d3c2a746fb842a1bea9a6c0ab09b23b329a5c0ab230546a615e91a8a6934cac10380930b761cec3a68703205a06b42f6853907ae0cd41d4534784124cea8b9c51722e54d1682587a8a57f1774332855f0a9d47a613a869302964c4c95f91e8a68703a40885341853e0c9a99fc5c30bd14cf6122920f0bd20e048ea533b8e6a0b4a99cc2f7266f1cd48a850c18bba43024ecc9dd0d52276237ac5110de94cd61099216a6671c7c145532d8436177c49785c121ae42dc9965331826e0672997c0ab1d7546e68dc87bea65b1a6c86b862325c945ce1fe9172a6570bd493651e183fa499c8f05329839e1ce4993ce1905614c962ab83caa63f00740a851718f7e1ee46f7876d22e14a7e5d2931e8ebf4a7c3af5319a6323252338c653039e272433882b0a64728dc66989c8a643096c0fd82189237081448d50c18b7a430298fc38107d54c760e780ab1d5d4c6e1088498a6331aa464b51e9a3d20b6a98bc695040e3cae1c38f2a8e171c2c12b531583f60772989c27502964af2988c5b50d854c3e03f9228a61b09cc148530b856e0c92984c31320a94c1e0d9919d1b27364c14851df8bae050426c91df0d4d4c160458150a6071f448de53018b6a4bfe13982ef0d9e4bf60d99278a5f7412c3be52f987ae17ba97bc5db070e4312968c38b25a14bd62d0824487a30f5c1e852f38b86090a978c5c304894bbe2e890cea52f052c82c91a68c87084494b43178c86172c18b86a2825300c401782a881bf04a406f52ed839e433a30ac695205e1852670c4d719c14bae34c85df20e54ba685a905aa5cf4b9c26c84d119d54b9e69384cf19f14b962ef90e6a50b177c94252e38c1e1a8a8e4c1412391185696b86149c7305b471c46d18ca61b428c4c5cb233e4622970c033006214e23eac0cf0fa9068e0d18242a5bf144c2e9838b0efd193e289864ea5bb001436c44478e461f121ffc04507fe111c07752db87ae0e9296cc14709194b5e2c5860505a54b560a5814115654b4e330854ea5a3176c3bf52cf8b56090a966c5131e354b2e0b882910e3e1b82964c06b23dd4b1e28985d30efd4b161fe8626a587163416b52c182ba1eb28f5c76d209647aa95fc739091a16246f752a784224a9695392a51ff2090295ec6950ee21ddc6f790ab0b160b6a95dc031005a1e9295cc14102962ac295bc01b003e0542838c5c120e11aee33286baa56b0e1c1d352b39dfe3d940b08e609e5716ec3bf4ea59e56061c75252b1878637ea769ced31dde061c73e430b842a09dc18582e8a55f0e2424652ad81020282859c01b21654aae02283510045427e84f848ca553422c12d52a7848a033412d52a5848a03348c552a39a72340c2638d1aa54309f494090d29f773eec0ec47618ba60d343b090ce8e2f1c5c38890d2947f14e451f81c2a53f42748674da79aca4a746d3458f8712163c3bf90ab0ee61f1a94ec07f01494a6e3868728a533428405b808705d1037e06f810ca52f177c2e185e904824a562ab81ad25214a4e2ab85eea52316c43188522a51f0e3c7c7528d8b860854120528ba5020cea8fbc69523ed4a262d985110366081417d90c50dfe40b2943c55913914a1610885c30b594a0e2e68244a503006400e8152a19b0e24866527f8d221764104877f0e761dcc16d8607091948561779214a4fb024c17d8e56a4f7172c10a90bc980b0f9c602513584e60bc489a46cf84e60bbc36752798c6a1cec39c889f0e3e148c338828aa42b09cc10382d30e721c7c31a81b30516474615b831ea2f7176c8bd51938a264852295c2010a551da60938768881315cc204400d8a2e0032671c51319c5457e2c991d0819304940644761899e1d826eac3891ba9409e34a902686530d841944c7ba32631ea084c0650211432e06f915e865b080419644398cba10e27fac4d121953fce7fa8ff28f6b164c3da526d84ea1b3a88dc0412235151e0fd8546a3c3170c8f041b583da06d2918c30706451b7626186dca45f07fc918521783fe49b219bc381066d02660ff809887f303ec1fc521383fa484a8dac201236948461be9210a2c707ec91751318a1a485a6e0c5931b811ece2e987b28df316f437c40ad817602b2362c6550d89426626c91628a8319542a047a78caa1e9a51bc69521311e4e01787928eb30c3451b452d80fa1d620fbc1f70a59191e323913093c30dcc4f0424d8b2a09327fcc1a31ff13e7e1b88f9e9f2300c47c8526384f6498a8a1c4cf228511860a3848a88bb1334245444da1c20b6219ed0b50d4d0ca608d832908520cf4226846280a711740298460a4ef0354053523186fa48c2599c5dd166549d631c8534a4e7087412c8088a4e3128c25484e2a4df0344845526d8a62071a935c0d5076e476a934cd270d523492933c5910b420902045c08d011616b2932c24f142d0ed606a83b4a4c709e401152618042071292fc0d107d549762e085ac873f16dc1c4839ea23704ac88d525b84ea0ad488982d2a257)))) (q (q (q (ReplayFast.packedGroup 6 0x42a36cc27517751aee10981d68d6f0cac1a3428da05e42ec14646a58b860f2a338c5d71e55185634c85170bc241ca2bdc5b70b622a22291c03b00720ad2181c14724950a368cd848e841b1a542ec82090efd082e8d2902c81eb4dbc26692e881370aac8609064800b4d2435486ad0136194c13a80051576082c692814701ea1704106932b05b628dc5aa8203173a09141db90ee841b42ac3e9936f19ed082e25180f581361ab49a480050d522aec07a932b16aa05042e1827505b628dc10192a5173903d635693490d52001467b90ab0fa61cec35693490d52001455d809b0ca609d42eb936d1a2603d40a0820a81eb33342e18d1f254e06b439c8e190e76427444f8b9d03ee19c46a386bb2182155c07a8d408417333455d8b5505ea4c5c0498da6800b4d24354857b093e00141f185c121de292410485d90d524d24558865304ea1a546a88a9d0f9e1f343e5838b213a38643388ac90bba1be49078ac3145e14442da9020800b1aa49a4857b093e2ac454783890136194c6a88a9d0f9e1f343e584cd0e3e42ec8178615145e170c68f81ad2572001207ac62d0b66148a002d3490af61aa4517849f15622094414828d013609d416d8a37091e08341058a490bee0fcc1f886b7000a24bc3a086d902260c0c07a82bd051d18562eb93170a22144c56190c1159115ee254849f051a0bc417a93490d52026c32982750af618543e787cb21761a942e18d1f17ca051c16d858d19592f960d685c3113e1a546788bf7198a175c0e083871a5a144431685b30a461dfc2ab820907962e52352cb3716960e2c26684608c2b09d49a7814705b6161c26886a68b070b14602457b893e0a3417882f526921aa404d86530e7642ac44f87d317ca41142e18d1f035a07049a8936f196233f431685b30a46155c2ac85e90bba33fa146d3490d52194c146849f15622a742eb8ff4851b12a404d86a92692127c95e828d0ca609d435486950e7642ac2c1889f0fa611a42bd90450b86347c0d681c10c2a051c9b78cb119fa0e24288862d0b66148c93f855707962e3a30ad1df19e115ee85587d30e7a1af439d861507ae1a9425886a726c6175c2bd8cf08d4b088c28791c526c6024c2bd8e6d1aca33c4352931699d705048a0428da6921aa404d865304ea0a3453082bd0c5e127c9938a2f0b86377c1f18ceb21de1ea452453278d524d24146849f0ca649b485587d31aa1377e2e18d1f1aa206b46ef51f78b86347a146c09b0d524d243299367057a127c31791f7051a33aa8fbd1410f52051c9938b9499d71ce485587d323ee4112146c62f057a4d2432982750d2a49b439c871f1c320a3415980f1020242ac3e98ceb0b061a9c2589278a6cf09d49b34d1f8f4a499c68f5349813649a632083faa20308441204d1f84824404907409b8d5a026a29ac21121d5026e29a86a91a3e33dc17686a90a6a347c04d831116aa49b485587d30e76081c32986950bae4dbc93484a3199a3cac28885131a8243046a34d1f9a3e026a97fd0ab0fa61cf435e83ef09921a9c2c2848ea5bb3df43398f689a3f1aa429a865304ea127c68f82ed24da0c449b88a2e9a3f1aa485587d31aa21cf435e86950b06347c25886a70b0a175c2308cf0a5b30f8c9ab4d1f8d5242ac3e98311208a11a46a884a91a3d41165a5936f166d354654e936f1561347e35482ed0c2a0f5c287831b238a4d8c0498e730ce6399230ac73b0e9a18546788cb10712024c2dd83a48c2b42ac3e9873b0e9a4dbc66280930b7641122c1d0ab0fa61ce43548d510b061a9c31685d10bae4daa04dc6a90a6a0bb4329809b04ea2aec8ef8cf681371aa429a82ed0ca609d468f849f25b21f343e5871f1c3240bc8a0902504060834105820925fe0af4317828d05660ac430a802701b200e40e69349028e0fc496e809aa69343ac5ca52ff97ee051c53052d9893e1aa429a82ed0ca62f9415e862f23ee1ce495ed2b9228147de2e182750d2a1c7c70c828d05660ac414580f1020207340d6858324f212c435385cf23ee4d522c1cd510d4e160c2eb8def19e20fbc673527987ea11a422884530c1619947cf842097cb2f949b78bf6a3ef0844877825f04860f8c0664d1f8a6a4da2675c6a90ba2175c5f28cff24f2430467e464f896e41a22bdc1470712347c301848c8a6b1ab41768315062614d42fa862f094a12ac327453585da1ab418a8313094a12ac2bd86030c9e09d42df84ad0c8214d45a18a271646051c1c482d50e7a1af4656c4d1091514d615e86030d5a194c13a8695040e49b439d87390e7a42ac93c871f0d7a1f4c14581ad19d64dbc65683890b76347c3bf8ab50ba214d42af8ab69a3f051c1038695071216ec95e4ceba4da1cec5558d1f197a4d242e7931719d5193e13a8a5915e22fbc2568147040e49b45ea873d071216ec35e864f23ed4af62c7864f8d4a122a2bdc2750ca61ab418984ab26ee12b42bd8b43144e2c8c0a392bc8af7194c17682750af61ab434a926d25fe1ce439e8def0c9e1af42c493792182348496c8ab6a6f3347c96c8ab4a6ef29645f784ad028e4af45ea5375828e4aba95ed2bd255d49e60d985b524f14dce2df83caa6e34504936814716954dbe2eb84cd0d4d4db62eb84d30d4d4dae67e90c119fd4da61688318a6cf477c5f25365a41e17a42b38c04a6c7477c65853558bb24d529b0d359064d) (ReplayFast.packedGroup 6 0x94451b49d181ae067238bc49d0b56167c1c7933c8aab34448398cf486f714442d983870d850cee0298c9304a3051c55c409d8db2073c4d4825080a7014c1bd91570aaa2ff4029837b05ce2e6c6238d45039e0cec0ef809d16a61c5c7ea49cf84020b3a4e6c1ff038915562aa8d3f00a60dec19d809d16a60b9485f861b04ee16847798bfd03663f0c38bc2fb15711556029837b05ce02744e989cf05ca09dc19d82e5217e184c30d827f0b3216841108a3f0aaa0cac011437b80a602745a982ed06120c1455c8d4b17fa18cc38b87bf0e3e0dec10d90d304de177c130825d0a5a3d6c4e690c11a7e06cc7ae8e5902c20a424e6c37b00a6353410d90d304de311c38b87bf1c3219642ef825d039a0ac415b8325043e44dc0ed437b8e2e1ee480e837b1a991c5e1828bfd0612352c04e915b16a50dee6238053173617644e989cf0cb21a9c25887171a464dbc67a421f84fa087c86940c99cca05747cc4053988e35349418d231572053404e8b5313a227349c58423265a352c857911d0b72332c94e837b271a024c182810b24162ff4089812b025a39cc24a833f1c9639940298e750f82064c15c876709b21d340648e2107514cb618484ad06f737649c58c47157202745a989d319964a740498e6705f62ff48a9837b173635140ef9386a23b4a0c6918ab9027a02745a98d4b060242bc665929d0126399c24a83051cea2ff40be911d067d42be55c809d16a6352c1808d4d215e273c9968b9b19ea428499750afa506348c1c7809d16a6273c4e9814d029e42bc16f85c120e245cc2ee8cf51736246c6a2538d957202745a98ccb253a024c71a538b988e35346888f9d09ae4e2608284e51e8d4a0e9418d4ca70f073c72e5283a506133467a5283a5062ae29c2c1b31b994a0e09e9283215a352a941c09d16a616e418090bd0f721a848ad85f70be62ff424491530d7a4c0c5cd50bd8eda407424584890b0a17f4353449b8ba6126a840d0c11a89152667a845d8716117204ec09d1a7e15246a5830f20a9152655c85491a46050c623809d1a7e44945fe8d4d0cb213448608d450ba21a9c3e590bb0f76122c2bf91068a93353404e8d3f0a2a33d455c8c47224a2ff484c87cf0f9642743dd833f19964a3c97585dd173635142a489c8867f16dc883409d860e02746a5833f1f1f1294691409d988e353404e8ccb0b6644945fe8ab9270a441a19fcd4d09a2085419f8d4b0b9642f219fc215217e04f404e8ccb0b6644945fe8635219a0bfc55c409d842a0b8c6a68ab9224a2ff42568d4b05fe16c431a821513a6273c311862504fa42dc13f92831f1e02742e7802309460cfc691833306921a843e0889f0eaa33d41c584cd21020f3a9c2c7b9203a4e0e84c8cf4a58b1a649625381840e1b3c1698bfd05da0bdc32483fb1a954dfe30385fd0e7e405a9bec4d90d4d4dee3248031005e0a9a1bdc64904ee04a41bd44bb9b6612ea247c695091d42061eb9080a5a3052c8c386070911123e267814b07164b4439d8773091d062e0a5838b03161ba485d902f091f123c3039016a6f30be4350537785ee28c29b8c5dd0aa94db61bb8354a69314449a4536b82820b629b4c4c319e54d9e25e8c80a6cb32340028c3ea6c708cc0618230a6b7454c1865351a0a24d3e8de8b74a69316d478d533384124662994c5dd0b864aec9b2532785ea2c2298dd02323794bbe2b285eea5d308148105081a10246ba972c65918794b4610492d08b07170c1888582a5c30be482e521f8aee17ba8d7c5c324ce17b28ccc6910bae0e1c3bf873b0f9e466416951198e9a1b8a37bc6f70e5d1d7e3af8434a04f132c83a4ca38eda412c8134ca18bbe41c264fc30505c932462e09172867b132419e87a0991311d431d868498cb1ee480e91bc983f0f8c7544b1984e21c7c1484a7f983e324453f921e8d0f198c3434a7f94fe12946444a7f983e32446518c9f19464b846328389183e324425c863b0d5632848d083fb14fe2c641768143223246bc24552e1983e3244256921f99421aac6514c738702487a60fcca3093e12a46448a7f18ca13440a1838909161af43e88c1f213231ca95ec5bb0126375245dc6450cc611ac45d4c9f8d5a327a953c41106dd1dd61fa877487ab1d541ea52a5821e042c33183aca54304c4797527f84fe434a827c0930b76413a77dcefb139149ee3b9874d23610296052929d04420ba2304c693210e0fbc304524ba2b60bf40d993330f7d484e1f784c720b547d609e91b2a34b0d9c1b5839e9acb051c1c48d65091613c40b751a3828e12d48d1519d8bbe08449ad8244a337131c7ca518987121dfa8b9c69b25c9453610f92a0a0e31a64838410980ba04228a0c311263541ce32b936ca08b1a648b950198caa4bba7fac697231137be2da919c9bbf0c3c93d4da78b7e463a0d3c1a724253656319914c9acb0e241d24d518b6a46740d98d949a8317042f447358e6a33aa692c2f105ea2bea68fc27526521b622c1c3270bda0b0c2c14d1386fe0faa33dc2090cf5154669786f91a69074e0e9855099fb06540a084c3146e417c0c5458b8ee21ddc6f790ab0b160b62666c5b9267117162e292e0995b024c59c449986220ed632381c10932499c3d28217076a483a29bc55f0a6d2fde0a08ceb23ea40625f2c06b07d524be2ab93728e17073c38592868d7f1afc12b4741875a)) (q (ReplayFast.packedGroup 6 0x81c99d4dbba1024baa152c07d06260a922accba103662b8a152c4831bf236441528b6f0906185c2cd85a50ab2362483045598b36169428a85170ab2365e7078d899b760972152c51b233e14540e484830a2e36248f98d97055e37840ef82a51b77145c28d8db583f6076a152c593079501f66ff807d1b22188c97182a521ae36c628c8c13179e0be453145198a320bfc1788ca88a332b441798a84854b2eac5b782ff149501f66c884830c46183c1518db10c1e164c03e82a50a320be417a86a316d1146628c8ae30602369c5d545198c1e188c2c990d7163e1a8c99e42a58c460a9454290d714950a9603e93770c1e164c3518ad080fb145c30784830c460a8c83282a526f6166c2d285930a3614648cf81bd048a457c1748db504be01f407d80229b6b2eac5c282f9149536c628b90650b36169401f825f117136466c8824b1b62073c6dd4db18a2e146c6d84d919b6a145c28d824b03be36446f04dbb8a2e14546a985a50c46146c8689195181a2d8c0e493849b6b4bfc13a85171b760bb45dd873b213a27246da8dbf1ab536d62c9919f231e36d26dfc5170a2a354c10482750c6216c499d4dbb89060c7a6dac5150a2e354c5b192fb181936c60ef8de09b2329fc0e78b849af74cf4518448389064baa500c5150a32479a214c42924891fc687684a923dd120e99785730cfe145c28d820103b64b4c3f884830a2e010448a8a01117236fc0e789a31bd236442148de489074cbc28a85190ae6120c2cd90f5068e164c2f683e904021884841868a8907120c3f8c5170a3608040ed859b0b4a0972241d32f0cfe145c28d820103b6164c30782c7059a38546e887f10702120c6d88e091be213e41278dbb1b6a35ea6d8c515174222dc45c8dc100ee035c6d84db58636035c01f86a30811120e28a8517265e0b1c70a867f0a3608040ed85a50c46164c3078db51b8e0c6c35182e30482120c6ee4dd18a2e35245cf8c4b039e37826dacde909f236d23f8d32f058e385433f85a50c4614542c9860f0fe20c6c35182e3048238042418dd109ea374a700ce0309ea38026d8cdd309f236c26e0cb6f117206cc6fb8dc115c54cbe100932ea7034cf45b48a3126db0be458f533da67a32a41808a84a67b0bdc17a8ad0a65f4a6c99652fb9bde4bec3674d859b0a360e0b3815d1b054ba6100929a8907120c9748c128907120c17e82f7179d37f600b90ec9b1b35fc43e4d719b1a35c40bd8da29b0b37f46c25093a126332a92ac59b0b2617b427f92549b1337346fc82851b114cb62cd85930bd90cee1c5833aa623185c3078684a5ff155c975c59b0b2617a2481c2fd12054b8e2c992e2a5d3355c0d98b68a5b709cc179828aa5a7145c28c936ca58740cc06643d18bbe0f4294eca0b14221abc4ed529b870215522accc11180e15646065283959e2b142ac8aca888316642d085e8825319240948440a373177c854510986fe4422623cc470f9546360488170a2830bf418087eca25f20bc1808a10a25346e4350511d81a24c82857c7b10c1a1eca840c5730aea01da82fc0931c8941760828f34a083158c969501f8b724ba21e8c5c3203617b405483d09feb07dc3d24fd5939229fa7c7c0a1014e170c0404e218972131469c4c9f84ee327a6a6d0d52536095a15fc1f1057d352e82f81889a8b09cc1814d3f85ea44ba691c7cb205e1f3438f87cf0e06227c2da820704e60bbc31a81b31bde4094118828b26c60a44294836903e6368268fd2c320b902762ea809c9a23195c97f4cf5840e0bd434993750b76180c2c74ccb8b720c043504c93840a40b2623d0bb08b92ff69ac8324973705dc7664b53a3860c9216dc6ab00a50a3626483ef25fe0a3416d87cb04a3161c353405380a6352c1288f8e95730fdc24e49cb84e618cc99d4053988e353455c805319260be44e58cea93a7195c26b86a6939742ac3e993829353041492d449b8cb6126a38bc6550d4d190e32e8d1e8a931b3c81890728677133c24542538412094c4d4901e84a3353412886bd067615221d4c20905ad0e861d4857f0741155628b85150aed0eae96d90ee870b1f041bdc89f1bdd094639e87c300a6324c2aa837b1a460e1469f83ab1a96190c5a9914117fa09cc1798633231a1cf40298c9304a20b62321c73d06f6348c1c28d3f0756352c0298c9315720bdc2dc82070e7a1f0c0a386a10bf20b621d5c0531926369c82a8bfd05da0c541398ab916a6051c89443858aaa1e0c4e585970b5643bc1e58381070a352c4e98b5320820eac8ea43858aaa1f0c3c185b10c620e145a9864305da1a821c2c9cb070a014c64986150e2e33d24e9d3731b4e155c6f78bfc93970dec69185550bbe1f0c0298c9319ea0e2c38b861516a63fd46a58ab90b6218c49bc46158a221a54103931086f715543e1878300a6324c30a8b5306f6332c2e083cb0aae274c69f85b51bde2ff46d38d4b05ee272a4e9ccf50e2e1f448608d451a9a19549be437b99ea1c5c0298c930c2a2d4c10386950b760e1c1bd86c31a7e144c84047178bae353230ac5550bbe483c35283810422170c3e1871725d6185428a857703fe07ec12191cf04bd1c5e66591d5048a41041888d4b17fa0cfc55c45559a9a014c6498b9b188e1cf413a938116a628dc09e86d905da1f442ec86590d4e12c44e98d230aaa170c1fe871693a7014c6498c470e7a) (ReplayFast.packedGroup 6 0x18ec31686ab097a209c25684a520ae0fec70289931002203418487e51036421c1c487fb0ba21af430a489391262382897d12f12c1473648786ab11f544be4ce8e5513ae26dc28886350c1110ae01780310855415e31784a5095a1714019802f24120194031806700d2265c4aa89ad12d60fbc2ef85bf102e17b41eb92bc93c70bb495d89e31085395601985a913d525ae31780330b5225aa495c62f006616a44954d8d8cc2158c34049a78b7e43ba4c9c56326e5263e4d38993096e263a4d3c4bd0992269a495c8d122a624aa4b5cd7f10c518be8f3862f23fa385432291cd13d606cc324896b104e024c032802d0062019c16790571ca91b461308fcf04b518be8fa8d8d23de127c8f391cd0c5a44bc34891fd136e26741f7920111c218bc4d089eb0a2237bc3be86d1121d480631691531272001448751fda25e1aa431651f58aae36348f7849f23ce4734897896b0c5a1aa44db899d09920fbc2f783d7257a209a8f7c02f00660fd42348420a3cf4734316912f1afe1aa443b51cd89563632897cd8d095625ac6c6862d140a35fc4d0886f104247348978998a39b279c31891ab093e26ca8d5c4c91f2920861808820a25f25ac4d089e71afe21bc6c6802f005a00c401983f508d21084324882111b6024c823c1b31cb125ae6c6896b1ddb12a44ae496b9b1a12a4776463f8c7e25aa776c62d0d5212ac4b04e3b8072041a70ac6490c822382709ce132051363670a8d8d0c5a1b3432084a51c76014c4ae89b3104216cc1fd91a105da0c2443789330126081c81e4e3b8c5a00b4004800700621ab44a889a7102235fc1fd8da710ba0c244668093124e05640d981471c75385631686cd0b8a270c35689e69b1b18b44c4c4ad0d9b1b3435486ad13ad1b3602986ab140918b6366862d12ca12b43e3c4a9253918b66c686cd14160194033862d1422244c6d388e7059e0af470a462d934227c44c489bd1dda239c6c685b50d9a282c3169153127e0bdc6ce82070f721db482587c7105d3bb63668a0b134227c43168d8d122609c415e924a934300c401986450a7316f429c4989894a284424f89db0d9a1abc50546cd805e00cc36683f70d16276c25284a3142220bc4b285b71b1a16a4049912f13e218c435087c10e9a411c4c446cd937a244c8d5896500621b344f88511006600bc90489a10cbe3bb44ed84b307de1a4c2568a110c6216c44178d9511ce1e048a9826f127e45c49bc51ab937a00cc017920913423bb44ed90870d7a1f0c3b883991226197c1f78693006220bc8d588e7095e10ae189842aa37718943c051ab84e20cfc50885c513e2418e28890629ddb00cc017920913420fbc34584a9095618944178965142216dc7769375255e47d449f4eed8d7a1f0c883878111cd393e7768e4f02c23d5a729c02f005a394a8cfc6b90b1a4b42866c5b72199466e0c281811e593a1e75381831d0d463e3128420a2bf184c210513f9ea646ec79449458912122c1f78389128944568e68488a15f389c773815d1db9420e49585c51271415e48788e1057a28126dfc5b91b7d385601680310b8a27c441781b31c23024c72a4e0fa1ee43ba704c983099a26da4b8c951096e252a4b5c98f09a625c231fc63f0992131c4c4463f934213344b545c58c7e1712702c3150422172c8fe4e01808600fc12d496d89ae13644b646b786e21ada0e9cf9f03a6443a1b6c36d2025106605f923e8817102c20c86269bff001453841b78cba06da6fcd20514011bc632c8275051903e637880f894032804702451b81b6480228bc67300a507662cd85a50a2e146c0fc81d9222a41e26f8c635260d37a610090829bcb13d40294de18d5a2a8a6e9c823000a1fda683c4c11a0d37463548a9a9b3f12542714d9d85ee1a82084c139021136662868dc696c32d846834a0194024cb2212cd9f1b3a10942138d989b3b38442168d9c9b9b04ac8d54dc781ae365e09c819c9b2304ac82b4d8f8c2e18846c4c041008a11526bac0d3033935b635686a91575314e09889d0987704c40ce4ba1876e49da04ac0d3266101ee03d80c30129240e1148a188907145428d89cd06223852204c6350c662d6a152c2a502ea05dc6b642418b3616946c4407d8a2a01f462684830c2e183c12086830aae240c204919f06260c245858bbd25f6308a204c07d0482120c30b860f0d0624542cd85930bda2e8461783e50a6610225d0c6170c1e120c34185750d0a244c48a859b0b2617b43e48c4b0aae145c62987ab187642bc61949038c2e183c24186830d0a24542c986a3064e04e42cd85930bda035c20442418a2a01f462684830b36169431185930c1e2e843518c590bd217b494d81ff04820a8c585890317792e86176851500fa313462b862d0b36164c2f68d75174231643578c4b07c630bc6199255093e30ec8cd8c409aeb166c2c9807d1742316435781d118952e8628a807d189a467c189830916162ef49808c22854b363c0c08d7480fb01f4152859b0b4a365a152c2a500f915660a584b9227d0a962c9932480fb364403e855906222dbc5258307170a0a945d58515174216c431882ed0d421ee482591349b83412c38d45599b8e364428a8dc116de15646e64dc19b222b8c1528bab0a2a2e842d8863100fa0bb46e04dc79b222b8c1528bab0a2a2e842d8863100fa0bb428d81c91b830c1499b8b849b7f))) (q (q (ReplayFast.packedGroup 6 0x12b44b2882f0b8a00bc4f881b30b6a001c45b82050956276c016803101260bec93e823306121bfc38284a5127e1db4372874f1aca26f21f6c1cf09350566349858e805f05641f689a113d61b2c36680590b8621dc01789390c5a238400388b10be225842ec8691104e1f94944402f82b20fb436589d7006600bc3669209133a12f432b80590b8621dc00388b10bb21a9c3e5902f0efe243a365c3ed02b2001c458802f005a00c401986cb133a48243f68a05093e21dc3268827136e38243d287a305da40ac49c46cb82b20fb44c185f112c226844f585b30d96001c458802d0062134c3fa88770f4a1e8c176933312711fd60ac83ed130617c44b086cb000e22c42ec8691040a3cac3e790728fdb0fb40ac85f112c21f944d089eb000e22c42ec869123de385494488268fcb0e1c4c1477fa656209a365c5110a2627ac29b89f88be305642e0805909521b320acc6cb0be21fd43c087e502b221bc35684ab10b905661f6878102b216cc28885d90d22361c1768309108608242c784a510ad17c63fa82050b8a0fb432084a50d9616ec2f88817135612ac1fd809313860bb4184903d21051b2e25684a50c821fd42ec894b1002369c25583fb118625c41768309123209cc0a3937f222917c62da8511094a19043fa82050bb21a44032806300ce01a42f8880d1b4e0fec1c487ed05da0c243bf87fb0e761ea22f8c5b50a22129432087f5040a176434886cb100e0e243bf877319ea369c2f888be900f369c46446cb895a129410285d90d2206cc94482fb205a0e2437f93450d951fd62e28007005e00cc4518da70a22220c31a84ab113a1ab44558d870612222c1398807094a4824256889b112e18244474781862a4aea143c287050a398a317c2851cc91856324903a885718dc8d043ed8c2a0fb44d086490d521a7431786cd13ce10ac8f7849f0c6220844cc91ab136518be4d086ab0b6e1a74032806300ce01a402c85c30c5e22648e689c50c5a18c499c89268c5f00cc01791bb0d150fb635586a90c2a001c01780330fea268431783ed110620d4455889d05fa482424f87808c5f1aa42db869d0b86016431788da87db1aac354806500c600bc019806700d20fb441c88db119a482424f88c5228246ac46443ed8d561aa42db8691005e00cc408886310de217428892090d1621443f283ed0cae365441e48118bb21aac354869100ca018c017803300ce01a410282fd0736279c4e19209093e265c8d589ac87370bf42db851103662044814915b0f821c0c1cd877e90231dac3df915a87370e6c11947f58c6218cc3fa4807800e00bc019864d0cae22ac90488968f03225c8d5889a8c7f177482046158c7e1a74354861500b2201a31fc63f0d3a1aa4355880700b21e0416385c10c3632244a8463f8c7e019c003800b03ae1a740188033102237d42d480590b82223c46189551b9e2562408c6a9100f257425489888c7f1a7431f86a91dda1b323fac9a111a118fe34e80590b8223b2317c02d00621e943d1824305da24cc10189ca8a6f16f429b462d805e00c43248305207514de01880330a6d18562e085c3109510ae016803110de0c443d243038c920b1c341415990ee1714431410da2b61e6c8144007806618bc316802d006218540038d7f021a226434e86ab0b720c048e685a900b2270c2e0863112a2024c35087b9209645444939153208e224a086c0070c2a00cc317802f241218b40ac810d060612b4252842b1186263c46488c507de4af41eb89a6860704340ac80070c2a18bc3168691239a238402c91531caa170449c851112c24cac103873b0ce2260a086c159000e18540328009006618bc0179209021a18b40168031060612948e6899d0946258472a809303660414719430382b2001c019862f005e48243168303239a016432c82710b8244ba181c62d006618bc0179209000e263c30a802d006212b482b85110c6a06cc18188f111da23ec47b865724fa1824184827311d10c0e003862d006618bc0179209131e415c0d984ad0c2a18fc3fa876b06051fd639c877126561b2c4a283ef027a247c18482e68d9700b4018894b12460c2493e463f84e218b432c8007006618bc0179209131e415c31a85110d221b2c3be8303925e37ba0acc0071afe00cc317802f241218b443b885d107a21442e284ad094a10ac32c88631096215c41c85110c6a09c430440078c2a18bc31d8033005e482431684750d1612ac24f84a907da189430c87810d02155c003890f133a23844db896104e20e2426484870ee61ddc44f90ab02b221dc95d8307060624e20acc62f0f0223846f78e54800f18bc23a863b006600bc34586190d02155c312878107da12a424f8615241218b400382d10436435c86982ed027a18fc0ac87f5118a230c49588c90c623e523fac5b90066441c3e087b9113e1db46f784890b5226aa0accd7f0c5a1a4441e896b1072196428885b11b29001e30a862f006600bc34586250f0235fc24f84ab0012001c0ac87f5063218bc019802f093e1854904862d100e140431f8ff6900f00bc0168e531bae3b9c017802d25811fd618089e28c2b18bc31d8033005e4824316869100ca018c03380690fea201c30a881108ea1a2c255849f09520fb43128619104e203440087810d020e2426487ed090e09c431985630ee2456440d4615806618bc0179209100e) (ReplayFast.packedGroup 6 0x45d43d588c7056e0a3a371c5b311921e0c3a7877d0f0e0924012802b0dc60e1c3d983a30aae4be2371c5b311921e0c3a78529093e25ba36fc4d720a114a6012802b2361149e2d984ab005200ac48685270c6a237c163917508ea1a244cd85570a4a1df43c387b31301149e23a85b3005600a429487850e46149c3be87870d12155c50787ab0f4e266c1a689808a4f00a401382b7058e0a3c46f449b849212ac36f86e312be4b641f188af0946126c5078655096246f43e7889f005200ac273917511be18d42f785570a4d126e50787df0936266c23683e31135126e457890d039e126c4c046e389521b8a147c271051d1b8e371888d0b6223243be8787203a092447589c90aae163c4b187af12851b8e12492d912c617442d888c90efa407437184d912811b8e82888ea8dbf256c12484ab140616c4464877d0f0e4b6445489091392155c9a943178052009c179930c85cb081c102893122a622a2124c2e5135e092425289f685cb0b9440c430f805200ac31a852885cb09244fb82e5061e219c17d8da711a90c3e12489f705ca0c3c6ef8a7e861f09244fb82f505e2219c18b88d485cb009401382e50b0215fc1878a7f028e05c436f876d209612342d7c60705b10c3e172830f10ce09244fb85b520fe277a187c2e50b5e09244fb830f232112d62fc85f7004a009c0a3817123d61b7a172c2e50bee09244fb802500561b8c4ab8389074e1d243b684870956271c25a897a8dc7092425689f685cb09244fb80250056009c17281710dc61d348d884ad12ad0b9609e814714fe09244fb80250052009c18482e5193e410c85f826f11aa219c10182911c0e08ca156c79b1191092612489c70d5627f2124c2ad04911f26012802b256909264668248837f018c2b581bf0bde1f2445582cd0d1123362d885b713be255c4688c1f13e9092612487b9203a2332468c6a913f923364bd89fd21322412124c6a10f1618ac31989df13ea23542b5847504910ab61568818919300a401588c58c6214a2156c30105fe0be443388d5224a29fa03dc0c303ca0ab403d41d980420d52003c00703b1230e0038dba917f001c88448b7800e42022c1c0070b050ffe00383fe9163001c95548ab800e3012451c0072235227600392629137001c8474899800e37da0dcc0070371225e00391228e23001c38847b5800e1ed23e4c0070f91101600384049127001c83c488f800e41b2011c007004501de00380769117186c3424397839e126a046c08d072d126e24d90b120e5221e0ee913903f61a2219ec14b0679220e0a392e08e17175438547ed8fda07da365c1390d950e6e347839a80b309cc02c412984ee04a243ec68f203d0a3632b828c897713a425d433d8cae0cf243bc633249521be2e1919c90c716d46f84419806e106242ec63325b5215e2dc8d9c90a304ac0ce484b8bb24dfa421c5d726f920f63248f4a9073192489542a38c920a8a154c649055120061fa88008133192404c4835860e4a32417c69322e1209e17a8bf68ce31a4433848218c6a354240dc30105fa298a40bc2f919d50ea60a083a8834307940d048118c16184422a480d820a0d347a448079ba61ff2400c045008211ac3fdc66308a91fd62c8859904b91fb62ef90650ac61a9490e8f90854f192415347e5887e44ea3e3c12d0216043c22583ac8f4717046f547818ace379a3bfc00720a51cde6b780b501620fac04385df24b91b360038c728d97437c23f46b5804a02ec35a462d80fe12540a9460d87ea198c47945f18d3609dc7d243cf8a7e18341e745e7800e186434092570402447a2e5c64d0caa34c22c7c6630c7643c228dd18b04b63fe4933423185de081c13981b30c6a16d43e087bf0f72227c381871f209640a4118936304664b6c14882d906d207c40b0811f0a3514de003861f216e439a1cec271057a1712034c029236d01962e587a5048a06940e340638b7a15ac93a402f800e010439b40098aca179a003c02f0012001c49f82751225001e03280630efe18c42d8802f000e22dc104933b05f220ba033c9c919a61b62032c009005e24fa004c62d0011018e2c7802f1421016631982f3268d00ce1ce9002806316ac1e0402d9d72093c7e9400b8d9e06cc6e040098012163c02c85c30b8200cc2d48537005e001c03280630016019c03481d71bea22dc508887d13e625942f889fe801314dc004806500ce1b2c18382cf134200bc0328063005a00c403380691416244c43e882f13e61b3415e81b31c222592365c6cb0eff00bc032806300ce01a44d089f28d9b163c01787c68d9700bc00388b70a6e0024176858f005e284449f85b10412272a29bc02f11cd0026017800911ce163c01680310f4a00bc29b8a11005e0bf443e45378b1e01642e080330b5200b401887a5000e002c03381d71bea14dc4878887107a240447689070be31a3c10285d5073514de01680310f4a00bc43e8067006616a4017806500c601a44f98067000e002c0eb8df5005e00c40d98fb7116e073c4ff4009805a00c43d2858f000e0194004800b00ce14dc46d886f140a0bf40eb82cf121626844f381b30216382a29bc02f11ce00b401887a5005e21f42c7802f14220bf400388b700ca018c005803100ce01a40eb8913059e0af47df8fd10366073c4f9853713fd0276104809c8b8b18d48c2458f805e369c473878110fa)) (q (ReplayFast.packedGroup 6 0x51c16b43d3974629fc3d48c0885cb0fec18482ed2342369c2df828904960f2c2ab82e521820f4c53f830f0c0e0b52172c3fb0612369c8d083a105da0f7c1728607028e0b521efcda707f64684176830905ca0e840a3825087a716fc5d18641095a43bc8d08cd7158e0f5c95e8b5e874f1aac68043a38fa21ab41d186ab18aa19649b78d0087470e8c1d383d30d56158c2c78c3887a70e8c25b87d10cae0fbc353858507a50e9e1d184b70fa21964353936f0b0a0e9c1f783d38d821dc43ae863b0cc218fc2b183490d02116c21743a78d56158c2c78ce6874712dc3e88289074619649b786ab19fd0e8e35584b70fa20a2462843a1945a297c3678a80861f29fc0a38a5d0d9e28aa172cc99179637bc58d428f97962c6c2ab8def19310a262e8871684a3445416b85ff04a1082e049874d0e06082c1d04249a10e051c22641738b761c0c3a680932099013e349918880930e3419940298492012402782ed0052009c1448307060a0a3c4ea882511be21d4172890d04e205cc4f4830f0c6a364a0b9c875004a00a4013856b0b7a283c82483cb0ba222bc10282330dfe1c1480e86e50d4e13cc0b942e58b6a16ec4f485e512bd0a3e14782e50b720e9a172c0290056009c17283a31196216c407894f0c66413c58c88f8874700a401384330c660e8c35087bf0e3e1fcc138829087470094013910707a61f0a172c5e5004a00a40138861102a233c8ad86330f821efc3e187030e3e1b94119829102e20814137813d23662282144c249009e0a241d1831108620f7c3fc88bd08ae441c3e0889f05ca111a22bc5b1088f179449443df8492013c14483a3062210c41ef880f0d5620b21efc249009e0a241d1831108620bb4223814708ae0c5c390889f05ca0f7c35584a31375115e25188c6888f009401381710dc21c7c18b88cb08671aac472443185da00940148027104a24dc46f8273028205c4370871f052212d425189b48747013c17683190c920b1c1d1893710ea081c2e08a0f08621a0c4c0890d0cc6266c1e58397115d10c601280290056155c2b589e90b6a14946be823287470e9c1d18207124a1aac49e43a38b72009401482330e021dac17283a30d560f7e2f289c0874717944f742898492013c17680250052009c14483110746253c4af88490ffe245c2dc820704661c141e9c6e5032a05ca1d1c025005200ac01383d313aa209449b8875040e16ec11987050dca1d3c1d143d3804a00a42db83a707a6249410382330e0a1d3c3e4897287a716dc01280290d560f4c119820712790f4e35580250056009c38286e50e9e0e8427d91c710590e9e42d86ab10f50a26124804f05da009401583a707a60f7c49b88df04e60a241d083d913010a2601480270e961d2438f845705120adc3d5899b0f6226021efc5b707be1a84355863311c90f7e012802b0f82227c3a6843107420f7c1eb8ea8862f18cc18b43d393aa232c49283d3101d0f7e40a83df125110c617285b3061e237a1efc9e9119e0f4e319833f088e0c5a1d3c94f12be1aac4b1404f88560c4c18484ad0c6e1a5c176802b140200940148027094a013c49089170ff222f442089250712413c2dd871f23621d243b686c1123a198c1fa87ab0c4e0adc1378288809f00940158027074e013c46388c1106e051c2dd8171223246c21d3c025005200ac40587ff0fc60e242dd82070466430c1d3404f84e60094014802707a6013c42a43d3804a00a4015802707a61b848278171028e25221e9c20704e600a4013871f05220a2425a82b7134a25243d5902d131a1bfc22b87b112dd0e8e0b984fb07410b96014802b0b622312156c07f02a10a3e2d882ad0f15013e0a384b5259501262558049141e0b9423a804e837f135c08284310dbd013e12484ab00920b9424d89e90a52266c2e886550ad61a2448682b7058e237c1388105218e1b7a024c2e50936012412485130d1e009401589ef0fc215ac2de81bf0796307c43d8987116a258c2dc8205070e4bdc3a492f907450126172849b009225dc027847509ae149c4b4404f8492126c172804912ee174432a804f183e2502027c7db004a00a42db856b0b7a06fc1e5884d1122081435387cf0e0608cc1808802809b1dfc3d5404985ca126c1248049009a23fc2e8865521321f3c3e6909d0a7e155c23a804f0d1218cc16388ce809f174432a8029004e1c7c852853f0aae1a2415b82c7051e233a026c02b14020d241a6899508da198c8ba863b0f560fd42c782cd08aa042c95290cb003a14ac27b404984920b9437180490ad616f41e587d9072e1f5a024c2e50ad60b9412486e3093613a40df85bd07960122025c3ef0caa03d2024c4d30caa01248de909911090126269834d0ba219542898049009e01343e787cd0eaa42743ae853f0aba1d143bd875b0ece012c082883b110a0814055867107be0f4a025c04b009e119c21946e38a521f740df856b0b7a23bc42783cb12362252294c46d0a4f198c47e42e5893609242558a0313ca282432a82e5136225f429384a912b5149e2938749203a4dba172ca090ba212ac501868f0a2612844ad85b712fa0e1c29387490e9a43143e0881f067e2364172849910d9149e2db87c88937126c29385b30956280c46487830e9e1f244be4527893616cc12485270c6223243c187850e9e1c8c29486e3093e00a4013898d11ea) (ReplayFast.packedGroup 6 0x1b3c13a8a4c84cb09442b585bf0796083c3348d8705ca00a41768da70e761ce484e8e1907e2121c5268a3314ba1fbc13a8659039e190c04e89c920320ad4362826506c604643cb44878cd20b946d38d8705da00a410782510b7e15ac1e5873b213a0fc485587d30e721c7c03181ad04e6149c24388bb14d6152453445278d6612ac522828b14820a2415b84bd20c2198c51e44878e72386433482e51b4e361c1768029041e09442df856b07961cec84e83f10cb209cc291874d211a0f7c19a8ea907ae0ec45458a990b7649621efc1cf0c8602744e490190d8a0aec13283de87e329cc56588311496298c32e85d5039e190c04e82651392433c15c82bb07bf0d8c3cb425184a22b14215828f041e12941ef830f0e7a1b9435e873b0e9a09446c382ed07e212ac6a143f187e212b466a43f1812616ec6b243df9a5e0946215828f041e0b9412883df07e212b42528cbe87e30b94107842b051e09441ef8da7094a34a45f885130ba21b3c39d931719d90f7e187873d0d7a0f7c25584ad1a7a334425b852687bf0c3c85587d31b0e0bb428985d1051212dc0ac84ad095633220acc2070b760562128c2071b4e2afc52d85130ba2129425686cf155a2a2439d85bb009d090668985ee83df3ee47c98fdf1fae3be475781ef0a3e0da408e80370f2d083e120820f0ad610ac6d380631eb642346c3830905ca29fc25584a50b1e31ec78784dd201e3f7429e90068483083c2b585bf0796361c18482e514fe144c2158b85163e12ac25284ad0b1e17541028c97191e31ac64185bb009e1dcc843420f9b0e0c241728a7f0a26369c107824104a2308c64e8bcf09561294256858f0cba18d464b8c8f18d618246414251841e09046c3830905ca29fc2e886550d2216fc1e582ed1b4e10ac25584a5095a163c63d82890f9e1f343e58703217609445e28a7b16f62c4c6438c5f0366324a128c25118c62efc1ef8c5c84a30e2424383ef162231fc5e18a7925122de2120cd870612369c30384ab094a12b42c7855d04820e241d58c7b1cb60942120cc1504e22efa107cd8706120b9453f8da70b7e10ac2ab820f0c0e09042ef90ef075612ac25684a507e20a243e787cb113e42ec29f855d090e0e246318def177d15765e28271183114fe586906916250fc62588c7b0c1a0e8c99043ab984609c45e74241841e361c1848da708560904573827115f9090610786010aae361c18482e514fe144c6d3824104e22dac5e485d51392081425284ad0b6a1e248108bc507122efa120cd8706120b9453f8da70b7e2eb45328b71094a12b42ea8c19182a0e241d5420f8aae361c18482e514fe0bb46d3842b0c6e0fc4120820f0d0a0adc29f855d21462eb44108c1c8abb2dac4108b7e8a7f2bf48518ad6841f0b9412085571b0e0c2453f82ed1b4e10ac33184ab094a12b42ae820e848316fc87785df0ae60b9434b9321007e03443bf83250a1a090492f43f18ad216fc2ef81d11b0e0c242ab82e514fe369c21584a508d614fc63d82890f9e227c84e83f10f662c4463f8def178515a66c3830908d61294255855705ca29fc6d3842b0a7e157663d82890f9e227c84e83f10f66305c4e48b788a7f361c18482e514fe0bb46d3842b09561294256820f8a26308c58f8bcf192e323c635865d041d0fc65878bc11bde31c2120c5730bbe43bc99083e504821cda1d5c5bb0126155c2b58c1d1bde4a243c18b710e9e0eaa107c5570ad632744108635056e18243d58c82835f16fc2ef937321de15cc92f8260828b12dc3e590bb0f9e427480e828f0a22369c29f86371b0e0b941768029061212b42ae8461108a2c3453f8ae70c9e0e2484385d10c0e0fc41f9848b1622013c0a2858f0cc6155c38d8afd035e27241074461a05e42ec0a38461091216342d7455d8f9642ec3e68e19143228ac50e8a1f04e6421c51183d3143514fe25b87cb217628b42568b29071211848568b1a881309e40e2428f96ba0a3c5ac86a90d5a14fc5ad428f96ba0a3c5ad86ab08122d3a286c19b033215a445b850d0bdd1026147855d162e2d6c43284750ad228a420482ed05fe0c841638af28ad3066c0cc8899116e0f9c2f7440988ea2d6c43285850a1e127c25484b1168a2c942b482c715e6102435dc143219915a65ae87ab06422cfc1828569235516161f483e70efe0c922aecb05051e2d6c5ae865904ea15745148b5d23be2cc2147cd8706122c5c51484ab169e0a3c2528b44851f2d7425b828e8ad318cc579455d85f228a2147c147095a2c941c4848b0d7a0a3c29fc4ab169d149e1c484608a4b42b42158c9716ae081c13982ef0b6a06cc6f788630efa1e14825870705b208cc0b08abc812f025c0e244f78baa4bb225ac1d703f207ec341449b8d26427a22dc6af19b5115e3578d1a889b11ac2348052888f084435d443383fa1e92218c081248110be01280c321f10ebe2cb859f075e020491443fb89a21222094c30502510db60f9836c87bf0fbc83143d38cb2198c23587ab07ea163c15b85570566040467143a7840a1b0a1d1c37324bd0e8635683a6861f051c69f40b38cc215a4059428f851e12dc1d1825188561f44144873d1b0e369c176830905ca29fc18782d50c0e0942172c5bf1bd50a3e1d184b70fa21ab4144873d0f0616fc6d3864107f64684176830907420b941e983df21820a3c6f343dfa02a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369c2e881b10512013c5da84bd1761013e2e882070b6614441768da724da1cec027807905da49b439d85d10a224c5c0d882891b4e12f45ee41e7840e369c5de8c0114c62fb413a8249094a2fe206dc157028a02742558511041e361c6d382e501b6079c1768bb5180249b42e8873b262e2f7a06dc2070d2a0bb45db926d17c2036c39d41e79b0e0c6c0ab81450052027410782ed1b4e079c5de882714c5079e2e881b1051213cc2768fa88363081c2d985111b4e1f3c3e5804f205e12940fa4157828a12ac1078d8705da369c172842b15ea2b94578865d02ae0adc3218aeb15a62bec1c383d90982177c9b9932101521d5a0abc42b028a369c0148ae505ca2bd432e84ab15e2361c50c820f05da18dc342866315f62bb42e884bd0d4e1f2c23084a515dd05166c382ed041e027401481070b6612ac28e82e5085619a40ab8a271456286c32e84a5144a2884518814526dd055e6c382ed041e027401481070c6a09cc25585110b7e0b9421584a503ce055c2c787ab0ae60adc3bf81b103d60a2c2ef911d21dd07ae1c48d45028e1cf435e848b23460ae459c41b184e62d0c5a88b0316ae351488983d282af12946c382ed041e02740148107095614746d3842b0cd21a740ab82cb0636072c26e81731f563fa47e5900d03d6031c13684f90e321de435841578052129431b86890d0a155c3258d8705da083c04e8029020e18d42558511085606c40ab81ef04e618245808141226a065425f81051a9507be59d838922aa35120f3c85f10d6216441f88010cba182442941579686055c59e41b19b0e0bb4107809d0052041c31a8273095614442158b4d0a4a18245a0410784e64bec36785570e761ce4344889f0e3e0adc70940db8b6a14441c38671258e303203cc4a517dd00a60f785bf095a1a5c21691310bda166c01483b908d61e7a014c6970c6e10ac1728d870b7e369c184820f013a12b40f7842d0a1204e48e29131033a02e4067810721de147436d85730aea155c0d88411082a19a40ee80db23c600a403c842307e23f2c7f88f152006106480540db894a0552014c411082a19a401491e301b5041e2f6859b21de19d428e86db0aea155c0d88411082a19a401484e5241a3bdc211843b03ba036e03c810701b612ec77a40db81b60364791410783ce12ec1ae8fe720023fbc7eb8fff1e7e07ac08f803b06be041a1aec48703da106408f8fd9200a3d0c01d835d020d12ee2a18e291dfe08a4575441986ca07b408f82c10e5e48fc20c8015007a3a3a0f3cfb91f823bd47e28fc91e6200ec0f3811f06ca041e157810680f34bec03c8fc51f9239647e392271d5501e649680790c5e38a203cc487050a150c78880791d01121e79c8f6903023ae2216c42b05ca361c2df8da7013a12b40d8832487e307bc2ab809d1b4e09041ef852518010f7e26184bf19d109062628ce083df10ac1728d870b7e369c04e84ad036217bc898832482e736cc0b941b18a3a104420a866900520b2c8da831b03960f2c2f7913924ee141c12080b901a207bc1ef842d090e06c41f8851f1fce39bc0b3890287e339dc7f5822907e1121e7d6851f1f4510b678b851f1e1906c60d981b1007604741f8851f1fce39bc8f681670ab628aa1f8ce771fd63b3c0b3926487bf00ec7e68f8d1dea3ef47e28eab06d207cc08e824f20250d8e3178e58861f3e647c682851dd10aee15d84f909f6402215dcfa909ea3e9a140cfdb09f23e4a00fc01f00420a0215cc4b7099a2cba145cb4715b6190c5804265823e049c78e42519e4a05ec74d41f5840e1b3c8128bb282e72d8425d8d26813b361c2df8da704a215ac846820f02e609d404e826505ca19a401483cb094a07d418790ab0fa61cf435e87390e3e051c03181ad05da18dc25588bb082217a46d986810d12173c244864b056e17dc1f786a705162fb20b9c09d041e09941728da70cd2361c01482510b7e15ac1e584a503ea0c3c176908d066a018c0d6873b02e6051c2568c2f1176344461241f58ad6423419a8063035a361c17681f517661b3c39d8173095a309a0fac2070ad6423419a8063035a361c176866904ea0b4c39d909d02e607d45e983b11d5107d60fa84ad170d07d62568cc7129a0f7c660409d894a083c6c382ed1b4e10ac0fa82b915de2c0404e87a88573083c0fa820904ca09442b58d8705da10ac0a382d70e7a027435e8b0b0f42163c57f41f584a2129413285bf0ad60f2c1078da708562b4c56a8adb1a8a027610782510ad616fc1e5842b21561f4c04e858704122b8c32c83f10d4d027639d909d0e1a09442b585bf0796083c3348d8705ca00a41768da7085607d457d8b6310fe2b8c32e85d5039e190c04e89c904ae433c15c82bb06c507d685587d30b7e09442b583cb05ca10ac0fa8adf05120fc625584a515ba12dc56d41f58e72386410782750cb2148c85587d30e7609443348d8705ca00a4176842b237a07d443583f105960b34754921d1156129445d8d0716650fc62b5908d08221a220fac5d90cb2427438681cf0c8602744e4925b04ae40640fa811906c702f41b1903e84cb09442b585bf0796083c6c382ed05ca10ac33d82651436285c5188a2b0cb21b642ec81cf0c861cec855925b056e1c3484e87d320c2095c80c82890cc60f342168b2c84cb10ac2df82510ad60f2c6c3820f0cf60bb46d3826505a6) (ReplayFast.packedGroup 6 0xbe417f8bc6905b2e7c3548b9c903f318466780051851206655d924f144d015606a927722420152219c6ab0d5a3462109c5c30f4a09142198213038d20565418a6105de28ba407cad1103628c228cc519179e0be4609480b8a32298a147c5b9051d201e1808ae690070bdc17e8a4e900331a466c800518591f6e54187db15991ffe01091e48ffb166412f47f98d52014a3f9c8b70d011fbe1f283e100ed1f9e0398be48fc7084c011461f8c3e32523f0c0d11a251f767bf8f1502c239d2155c2ab257e41923bdc6ad0ef51f6e6ff8ad08fb34c64354861e8ef3325c6008c4b1a921de45cf461f8c3e353a3bdc6af0ef51f5e667809316ad1f2633293708f4f1e9c7778e5102c23d623deca6d000a29f22e6c7bd0b9a387a3dec7ad02c21ebe74c824f1ec11eb677c824f1d011e9e3d38ee302ba38b23d3c16702b639123d0c5dd0f351e7e3cf86af0d5a2b423cfcacd0d562b3a361c0ef043e1b0c869479b8f06487a39bc0d10e6d1e5e35b86f91f3d1e1e2ef93210bd11e1669b93651a751e0e1c1837f0bdd1dee6548c13175631646ad8779857a190a30fc00518910dbe2e0836e8c13187c7cb43958b3e0e5430491fb0bd90dbe1b785ec80b316dc02c4775a06246f23b8cdbf051e4cea1bdc6ab10250a3e2d8828e8033006498f400b8b6a002a118c7c104620dea367c5d70b76081c3679199215617ec3de45b3830a3a82292cf7b1ce2058478844f389e63aca1e9ca9f153629dc0028a68872307fc11d839084a30f4c292825102fa16ca3b5c7611b8a36940c28d768ec31d6c6d7817f1ae51d6e0bb81791b011d3e3a78abd09a22aaa3a7c4b9098a2aca205c40b026b184c09a4719a2721c621e9c13d07a5157634992de87bf047c2ae43ab898a0f7a15cc2b907551d2e267934a8ba7196c3b0418b899e062a2d3c1311ae90fc60ff83f0875f169c1d743ff803a0ffa0d0c03b03410f3e2e983ce8e9312e48cf436d81960db23a2c633225115a6390815489a74b9c2628568810302042694723a6b2491a390c69b2301187e72582291f1914f67a48f4d0a7a3cd22e6c24f1cb9134e2e6809e826b187c3118134898f201c4194159898e056454a84d31541131e5548ab3098e2a7a264d2a30e4213342648ce48e4333bc2698d088e37410c89090d28e3307dc0ef8279054510260138da0839710240e54717a086448485f47078282050c6464705839e464a369cc9505e22ffa05dc0c30175148e2918a688d671acc0ae815b1c4919c63388ee10da63d52338c6710da6057471546718ce23baa380c27d00451bfe1c784de8b9b173411c85ac854b0a946b846f188220f02223c44703ee090a372c2c705451b8e7bd8ec903023d0a050c0a1047e0202370c6331f290e4614c911680631664018408f8722023a052c27701491b6e4bc849c85cb419417282a68da7056c0b38e428813102483e46c38442008a204c4090541145628a87e68d6b227483e403d807200f22adc279054d14fe31282a68a6f156c29b853f1c723b62359ce3d02ce3b6a358cd851ac6360c6af815b1ac104d6205829b02691a5e52c8abb05e629f2123c5930b4a091a33dc59722890dd62c892f486b30dd41ac423d846e08f2338c1611c9904d609a90908c9f06940e44637805a3f82317c019010e4772304c597259d18067bd900b030a3b222e8d22b207116be7d98ea3079a3eba01ec03d0b5d17267b281751e6d16ce0bf8e848a6305d40be8f7e815b1ad436980ac8a4f0fbc8f444f39eca060479b415789e6055a08ec5270a6102ee05d80c51d6903e608e80f88ac30a2c353437d86fa0cac35b856106a9022610e808904bd0dc6022837100ed0aa61729065055116be01b8e8e888705fc0bd8ed6825f0dd4221812f08fd1636176831e8b0f16742ca85ec8ad312e49b4455d83da48e20dfc657037d156e29b816b0f59152633284548a873a7c7a881811e4d14fe0b181651c4514de6eb90ae8a633c8c7a9817b1d31149e89f817702ea3a321e9c52507a605d40bc8e928a4b14941e98e868a4b3a5478f81871eb1148e54c89c914750f560e784d5069a0f5228fc6af159d147653886ab14e514563fe82f710550a5e14b8f8a8983052c37844bb826e035c366448987de132c2444461842214542e485ac885b188c29b43d58156176c86a8d4d0e5216341ea442b807e22fa20cc1a503850fc6298926124210f4e0bb919a8773195c26b903686bb3b7c7a981671c810b960d581da85a72c0c0828b3c857309cc13a8bbc8563495c210428b8cb2195432b8c34849305840ae8ee8841f0dac2334203840629f40a18c84840705040a58aaa83eb14c436d41ef808607ec03b41eb898606548e441e7a2fe4142005c27305de002a0d8c16d02d63bba0d7c4d109b22a520acc4c9099a2a4a0abc4fb09f240420a2c65f0c11041e7368f0b02ce3e8206dc6630ee9027617a815880f33d6c12e404f8cb20ac2014c42b05ca361c6d382ed041e027425680290956013c03c8107164e2c8c59580db0512130459040db85ca013c256842b1b0e0bb4107809d0052369c2558079020e09cc3e5902f0f520b4c56c8203035d01e61768ae917ae2ebc5ea8bdb24da40c414484c117a1013e1078157040e05142558029013a361c1768da705ca18dc06d86850cc6079c0278a5d17f62edc5f48275049212945f9404f85da)) (q (ReplayFast.packedGroup 6 0x17ac48e82ce894f367c12442698bde09a42f641bba466042a016c32509c6367c01681bb063d124675d8f3b03023db20ddc1bb01a61a6442891cf1b2e1484996890d014216440ef826d062a129c8e2426d90c620b431b823d0dc506ee86f81a3876e4752016c4e3094a00b204cc1811c3d00b66cf802d034602640dd423d8ce637920ddc2fb116902660d18375241e0c940d1802d09c6274409c84910f4a4bc41ba85c3267e24f404c84208347367c19290df226e00b427186990632170c3da8493092209b43bd823d0bba13948e081a30bde15dc91781bb0a5e3eec210843f09e6173449341a3a1be44dc45189d10272068c28b477b8b86090c48c89d10946170c12187e71231145e40392b30b9a218c22385168ef31f9c4e8474190023372389c5ed0bde17742bb446388961d02136c5c30bbe14d44898d78805b248c2728423064a04c407f80e3003a30ec06780b913a2138c25290df226e24e48f985ef082a107420f904503b615dc2de90ef0bda28fc111837505da1de427984470ef600b40f8826d0e261d9443186e312160dac231460b81c20ab2302c60b0c0924f63d29335048924e62d38324922711847ad48af922622ba49bc0db0b1e18341bb802e926746d42f74931a4120df4306492f966a2d9457b8b4916ce2ca426688d0925b3c540b38faa905b111c41680529257093c7504065a0aa0192403cf031cca05847b4445187ea201c8a48450925311a42874927888e2e745cf86a90899248e950832489f719c427a84fb1c9d077e87781de92430fac2f7491f98b2315c3578c4a923b17bc03a83ea923316644df491793b2014a223c917088e2e9a48bc6ad0d5e2eaa223c6ab1751077e0ef85ec8347170c0d141df8bde177498a41a38346111c3c081de8fb32b8c58581cf16c51de602987d90ef123e61fa88f89227244c0b2816d1db5244e71281631c7906a60d4816b02be38ba0d4ce3102ca3c7a0d1c1a90345237e5d588df170510c606a8430921f47cc06d490da036448487f46558c9a196432a490b824e046c79c4619817a032c75f45eb8266273a278c1f10c31114e27884eb1c9d0d5622884530cca0d521e0c5c10bd60f0244dc1671da9168e2d1889a88034d848ed40ef880209fc07748078c16184422946558caa313a30cc1e51be50bee30c82fb100d242603980fe920f3e6c7b6815b1e0924167b98e6b02c23c22481c03b006e3ab2480d1ff1b6d23fe7b88f0702c239a2143c287045228e20d3c1a705d123ee0ff81c291f347cc20a84528d930dac36448f79cfe056c74b41a1817a068247ac5570f663022479cf751e160584736482f9dfa397c0b08f62896704c48424233836616d4119445787de12cc41744338866115c68e48ef91de1aac3568c0e91e3303c1808af68d8f0d7c363480785f2201a477cc130d5e3042476c307106a37640e3461985f618645e642fb85f60bc417f8b1c91cf4a4c6f746038c062d322b8c8e710360bfc57d43438c7215c41a146038126331a2c5c6570b1517f6102838b0d2623b42fe860320464dba476c38b0d26416c07a87730bf63c6a24dc5f5093523ae2dc8f1a91d30c14191458b8cb2162a473cc1305f62da2246c62b182218cc6ae409d8712027417a848c91cb0e2c1c48c5a891b17d4246461985e20bd457c46058c3210822c5c64d186d026e2ef83190b86084429a918b019a026c121448d8c0617ec302858b091923862b18661212d237e5ba8005174d236e1218318919b1aa4633432f8f0201da046c32f0119171e2e388cc912f434444b883891b30c148a348cf8b8608548218307119e091246ad0b50511234631990cc919b0d1446648cfa61e0c8a466c645147d0f3e1a683ce851b09cc146458b8d2a162a465c5df24391ace078817083631acc0d847a18f4217b2464c5df241d1ea6188916a8eeb1dd43d448c785da0c8a462d1bd2062405a460c67906490d766e18d8b02ce35a2124c35d0492392c0ad8e2883633b9472381611e9d041e0d88106896b19840ed40518aea01420d5c1ab096906c60d88e5102d238b245fc6611bc522f67f888bd1e8d2236312888c8de3170437840ad806e02b245ec2af1fb922ee30d8de2916b3db478281611ccd22be7318f0102c23d9a050c8af0142029a457c3bf010122a6869831891431734959489d8cea17ba44dc6990b2e167c1c792ac91333d440c18f2690b7216c7d5489590c23d4a448ce9f030a3d4204cc1a50131223644b90d2910b009c0128e2690ff07f40e142879c4e0a1c72b485f90be3e9a42ac8551f51218e7be8f4503023b2a0abc15710fd1186230821123ad099e0f8826682af055c431487f82ae3ed42778fb0839707fc0e5456f8ade2da43578b668adf1ab43558b648adb15bc2b6807690a7214c7d445eb8b2e167c2f5487b9d9a3dfc0c08f4684270dd490e821290eb030c05e8e1e90db046c0908ed490d748ec00d922c90cf2e6c7bf485b90b621962988f228cfb19f433b862690c713d42768fb290c3060c794485f9ef605d47a1485b82ea3d1a42cc17702ea3a2a42ad14f1ef9214e7be81771d95213e2218e82909b085497848499d9a3d1c0bd8faa908b1a6c86b831d0f4a19ec1ba8461034d210641a92110bdd20ee2ee8837a45e17ba40cc2411a2a135467c46d390321b4c18082f916291b4e5aa82f519291a5e34b86d30d2e) (ReplayFast.packedGroup 6 0x16dc1c386a10f821ee444f876d209614545a68551172e43bc2f785bd0aae34bc6f78bf922a616ca2a8c20526924b1c2a84621998e2cac84985148c2f33cc35d8cb28c1f136c2588d3916ce357466d8515028617a686680930eee18a437386b30f19179e18883228b9b001c06688f702390fe626b8cde8117001c94085bd0c8a28fc04583f885eb329417a8b648b671454647915118811696180936c8b371a843c5862b1aa9164e2f78585911a0c9486985eb22bd156e12685550cc6425c644863b07ea132490442ad855a04721fcc3f902a5069e41a8307042a069c19345558a1e14fe24f84e68a63086c2f7825d229a36d224dc5f7093514b60828f9d1e5912260a184890676122c1c48caa8a2b12c40a1833b09160e2465944dd87f20c141848c9e8993001c099910b0cf9129e5688a9115522acc40586e114c5124e4278ed289072b445488ab314c62a1440592d511a110062008ea502fe05f474844019da23ed2120d153060e1004120446386a21e9a21dc89902f205f4790424390b6090c4328894886f216c44a8531094d10967928e3702ba3cb21e2c64d0cae2a921bfc37f078a16cc7a943c582f205fc74c437f90ce3eaa1aec30b01490d4606682ad04a10cb626c84d715250ba64968e748563184c44542ad821e4b2408842a5926e1eaa13cc13d10f5091e2868584848705e44304241860e211211ac3071099086616e8154839318bc10c40798c9e01e204bc0970391035632d875e80fb18442f3407b8c760ac201dc7bd00a500ae35484c8800f00ec015800704f100ee00382348057001c996850b0469001e003802b0a1200ea015c02b1b1e01140208007048220242128501007700ac1208813005200ec415402b80f600ac18f407b800e4cb406b807b06fe1dfa03dc007026e4cb406b86cd132100ee355807c805700ac99680070272035c461402b8c2e183c342831b000f0c94003867f25d5001e9888df90266001c1638f2e800f37e4099932d11a6001c8f8860f0482035401d802b0b261a8c12385a50c460ba428a82c7118647cc152403b81aa47c42d28593048600a414e85a50c4622a2015ca010056380c6d482ad1ace37246f68ddd06ce08a401d807a854b034415240d5932204cc06a42ad9b6e04947014241865a0ab4120813913a24cb2120c241082a0ab2120c351078a0d7403e82ad065a11ac12043c586a21ac4156832d08d60ede24a84dc86a30ab4196932d06fe068a156c3510c2e183c3428df9055a0b1c7c542ad8c2e183c3428df923e216943118593076e0ab414e802921a6236a1dbcdf90266185c3078681265a03561db80d523f21b321a8c35101ae4cb21a8c32d0c2e183c9988684865b11d4996832d0c2e183c340868511a6080409983e9243218f407f432d94020cd4310868a855b47fc4808d6302ca368a14ac0e7055902fe05f83c480eb192403a878d052a0cb2189c0d5076e3e3a184c15523b2141214cc91705321abc3558a0c853328543568a0684db0c8c02ac0550b2600b413682990262166c4e885ec8533166c311859306360a9c24185e884f3166c2c990df226e1552136c055046b166c2c985e9064a4ba42f6405580aa077e34c84e283ab2d9c0498cda80ab14b4391802d0636139402a80cf21be44dc4288d9718761cdc0ea91c10fea43ba0eac5ef046a077c172854d03aa16f42a481c50a7d08d60fb855b03ad0156272852d005a192402a812b08c5015601687230a5a0c4c18d84e300aa44dc36381dd046a09e424a826c84f3035c61d84951742173211ac4e5005a14b402a86c70c9210dc13c82990611015627287230a5a00b4189830509c60ff432486650bba4b1413c827b053644cc21d854911620d4402a89190925015689990df01ae27441f5823500aa41c46a09305043a000c2e6c5cd105910ee6cb843b01ae383c3e446c7a1ee1e1a1e2c3c50d8d14b601687150e46244c016830506260c9429685ad8946138a296c52d1dee00b432484af0d321f1c08e4493892616b44868420922700b41828ef7049124362de85c101e647942f7490b923e1aac3568c5491ef1f1c1924715853a0c92135c72f0e2a09aa403c6af194d1c8e188802c80eb10dc3c6402d900e1c8c03a802d11ee1c5a403d27100ea00b4183880691ef034c9b04807a38a2ff405341358c3604d2391c02d00ea1c8c924862d04fe4652391c075005a48c4391832480eb01d43118d9f005a1694869479b894e0abc72e8f9302ba3d820e3c3750f4a19ec85381c68a732464174451786d640fa184d1371b2e10ec06b84130f92104429c879a80eb0c2428b83091b3e14dc403807526b217ac9388920900f0c2419344a79e5238d40ae8f22819303247b443099b3e00b42538309026203fc4e8827f10010c260168d9f094e437c89b88f70612138c27283fd100d23de451812b123249fc0854807a26e437c10f869b100e033c8e092250e6e365c2ef821b04ba18bc2f791630a91201e10f91b9105a075c2e6c5cd09e5129e25383249003246486947b58436449a2aac5550bd1145e89b90f3063d00b628b802d012a145c016807526b2367c0d185ef0402473c017811c80eb01cc03a82ce8f5b23dc74f47978f2e1f1c22a477b8f5e056c3d646379e4205ec74b452f9f363cec0ba8f6c8a2f00b428b913721e5145e01684a789c6129c251813326b2))) (q (q (ReplayFast.packedGroup 6 0x3e541178c9f101d0c861ae850e81e703cc28741018c9a196453740f38202127c85984b100ea106c20680a506ba14fc190822f08960db47cf84550c9617bc859844b06da04f40794321800e1a6c19040f3914a155c07986d70bda173c1f886a70f9e1f2c84e90bb0a46117455886a90be50fc65688a91153e28c42d285f0820301d420e912502010ab61a8837f086e0444087801700d602c2066c0cd055902760a3809c85cf0be41808b1a84830c1c12082e68673093419c43498b7617f219cc49f081a106c19c4101860a18541f885ee814b0294287401b803600841c98404814b01d40528ef7083a106c2c385cd0491029603a849f081a106c052835d0a7e0404258849b06da0d2441b883486db153c37c8665068e1adc0109370869319542c281d516962e5461f891b1a6507560a193550b0a07549a8410189620cd469d8d0506da050c28a88c90ee61ddc5d587550dde02ac8c1818d0692040441a8549106d0db666e85550b762da21aec0750836103424f869b0673172c27340a580ea029429f41d5a16a0cea052c40d08361a6c2e5841d093e029424d81d5045f483c41d883483ab12c419c836d06ba08bc0a181d48937001c34d85df0a6219943cb832486bb0c141ae853686db12c409e90b3089623a40ea822f8d524b942f941d58d5217dc49785b90bea0db465740a5866a08bc26d88a5014a154469c8cdb03aa14542db927a845f04f4859844b1082229425880a50aa208bc69c8cdb17522d9c1c385b7219a176c102849a8bef2e4c5b688d1171117ce5a48bf5172631948ad444b921a43ba190c7c708961c84190455599ba34ec5b48515071215522e5c0070cc61eac2c787c706fa11522aac093212913761f882a684bb0c1441e40d58c0e03520b8ceb91d5e0abc7464075893e01d20b7d0990e1e456a03ac50f02de155427384dd15a22a3c5588acd153a193404580751505022e95c8c47108501d655884b10d3601d451785bb0bea29242ef8171043646e404591bf0bde097407080e70e8e20443c644dd8962229426e85f3091f172c90788c90bba1aa45468aaf15362a045238ac70b6e144c24745f38906164c324920f06221e349a0926689bb12c403a85a509ba17cc3548a8c8be71aa45578a9b145a17cc56086310bea291c0b89153027a0bf486645f58bae17f22f9c5bd0df243bc5638a6f12360c3226eca9109ba2a7a03ac69b241e177403a85ee89bb16dc567862b156628c42f884dd149605c48a9813d1036433226ecac51462176c102839b09ba298a2f8c5bd0df243bc5658a73061a144c0e7820522f5172e3548aaf1502302c51645a58b7216dc50f4593959e2a445598a851462052c31582f721990bf651682fd14bd156e5468aaf20ea2a922aac63b049a139c1fa866324121eac264858e8a57200c50e82f3143108be681862b0c2d05be2aa855b02dd01d61fa8835060e0c9c03a822e89b70c2c41a83070bde08bc1934171a2a6086c2c9416f8a1e136c452816f118e05c219cc6a9000e0bfc17c830116922cd458d88f102860cec8a988390d7a2b84325930282e312c40b885c3241e43bc2ee85ef0aae0ce4295864d0b0a16945ca8d33237a1f3c84e89c9187d16960a1833b0d7a1f4484c934e8b0b33c46588b8f02860e248bf91bc8a5734dc680852b1ab10ce63548339198632bc66b852b8286235419d43398672166c2e58d31172646f43e7909d139230f219cccef0b4a050c468864717c505c629585e90c9a05c46628cb102860cec35e87d1213230b20b8c4b10be6175c1c38171169616ec81b8c8d0be22e5487787f522a6086c2f783250b7a1d1c19c858510223e2c3c645f1840a46f43e79349258e34b437c8d3282e312c40a1833b0eee1af437387d1213246f45ba90ef0fea17bc19285bd0e8e2c24049817101e21e3432485f08be733c459b81430712024c24587770d7a1b9c85587d102e21dbc8de80f118ee2e3c3c685df22a6086c12e86450bde0c943a385f1867220422f4cd371a02050c19d86bd0fa2426462a452b89621aa42958cc3195e050c2d9c33b0d7a1f4484c8c2a8a5714ac87785ef0b7a155c2d285d70b362d2469585110f161f0444f93171bde322c8a98bf48b4b33bc67d81430c624332295c5b706da175c1c3852b0b362d2410285a5199617cc2fa931a8b4b1f043dc8f1b203a17ec8de459b828643342fb85f301e914ae5c98ae1028617a419d436d8b6e2cd46778b8d02860e242ec8205093643320b7c3f50a1e136c0b782ed014a483c8fb859d0bba17bc19380750a3208be94585eb0a5501d6003829f00e9029626d88a50ae202946828cdd1a762da41c385bb0a2a4cf43b991530be22eac9668d5a814b0bb418085a5167202948a985f104ee2b8c38c87d9253202ac74e816b1c3505be26d816f0b86483c87785dd0bde155c117836d0b3634ec5d58d5b0a2a1dcc84e89c918b1166e26d84b10c561a843c585b719aa331c5c586450a2a050c82c91a70f1a1ddc63580f10dce463411a436d8f821ee484e876d0a2a2e5c69a89c9188108be2588d391aba336c28a814311a216dc35e8c110f8612642cd416f89b6229430785511a0a337469d8b69141e284c1c385bb0a2a050c04987730eee227c3a687030dce0e940b8816f01e206443c686490c8a304c6ab81b31bde4d241b6822e8aa312c431586170c42) (ReplayFast.packedGroup 6 0x12ac015c02b005e013424f8ab0809b01d41f1808b009a00ac017807507ae127c6628cf1070e136469b864d0f0a1d5c05480ab23722e52045c075011613fc254835c811701d4017802b093e372c68584ff187e041408084a9011504060828f9d1e8d037e32d83ce809b00ac017849f1a7500ae03a802b005e0fa406f84ff093e013404640df805601d401783e909fe127c0268101024a1aa41f4804d19de136406f91791915037e67783e319860d0461e80df17e904961f18d39198e18ac2db8125191e0be435087b92096205c620412599e60f8c66383870b6e0f5c1a08bf9067e1f043a683a5012208d4301410182aa0c941a090fd1f1649e2015c49f06da01d4017802a81f30e9c3ad8dc481eb13641fc402b805602361908ab280570c9439583e307d213fc046833900560d4412880f51bfa02c2015c08d24d63e2c01582e881eb00ac3d3408d84c60232073caa914e62a7c1f68aca81bf0cfc3879098811b34346208105011649ac0aa8f9d0a5a38dc301816b060e3cf2045c35108c6037c212404d8b1e1eac10082a4805f02340178ad100ea0f5c2548a8f07120fa41f38a9d01ea0134566864d099a12040458a830eae02a405580e681eb2a7455383ef0cae03d2073d1b9061900be254802e814b45a405240c18a26082477d402f805e023403a84ff0182039c1f483e7009a12040d783d302020e2c2eb86a70f9642ec245814b0d522a02073c48102aa2a140a583e907ce013454f8acf099e0fec24140c189d203043548247154a2a6c54085d706790306240815902aa0f5c54884a715522a142db828302960fbc8138f591f0e37543b98125018203e43a681971dc6469437980df0eca094423380d107f502962c7890f126100be046807509fe0f5c1f483e7014a0fd4096834101ce051c1838835046a0c9c3f881fd005d051e6e886a914de297c0b78a2c81cf2a445678a7314c60af413892310b6e298c518822f101e21dc3e08745158a1d34078864524060e7a052c48107ae056405282470d52156c35e87d1040a233c17e40a5890205645488a9f155216dc1f790271baa1dcc35e80910eaa1f0c11a914326b608ba046c4a9014a023403a84ff028612040aa84d11efd0296052808d1952051c240807509fe055468284cf06763e1c3bb90ab01ce357433686730cde19ac7b58f89070208042188d1d07d237a40174431828e0cec1f7931318b1001e00384308967001c3ea449b800e12ca247c0072121028600380a0891b001c44b4489800e19f222ec0071941113e00393048817001c2054081800e0202225c0070ad102260038088875f001c1d74437800e1f1a20dc007192110360038736880b001c96243ff800e4a921f8c00722e50ece00383fe875b001c9424349800e4a3a198c00724e50c4e0038838855b001c8424241800e0eb20eac007076506a60038726820f001c31340e786ba31641a884631a3a041467580df035102360528241000e01d41f484ff0902091c34d84d1055a0fd41a081d50cca177487288f9089e0c4c08387a7011a039c16f83310bd243ec7f941d589a2120432a81d50436177c8a6922106490ab626884810b1607548dc908b055909060528cdd00ea13fc1eb814307d20f9c1a48d05099e0cec3b9875522862eac12091b917422da4845905e869312040268dcb1a3a0fbc95e923116d1029625480a48653050c19d412d800e1a6c31d87ab01b604b495240a5890201d427f83d7069205541b6832902861aa42688f59014a319c4728c750b6e122c3b9874d074a05ac2cd432989020ca41a4814306da055403a84ff07d20f9c1f8862b080a133c7c383fb0cde19cc7c48f6b040217ac017c02f24f110166198cb318f216dc17c873487f73e1c33786731f123dac16286cc87e3329c62b8d0305f2205c2679058865301d427f8481069205540a182631f0e0ca423183e907ce19bc3398f891bd23daa1d3c7611b490db61238074865312040aa814306510d7606d858f219624c2194c48104c60d4424484631f0e3d6472286bd083a037c0b587c31f063c94128878b065221ac7c2434980ea091c1a483d702861aa4268834106ba16cc657435d8b6e0e2424587730d7a1d343e183a5067e0244049823515ed0d261eb8143068212341a48cb306761dcc35e87550f86450c6658b8b04822caa1a4c5b707120d242678be7220e1f043a683a50122024c11a8b3886930e242468143091643343b982ff0ae21d545f3824122862dba1a0d16f06730b0c16288aa840b13448a9858b040a4dbc6184075895201d2190c6a9155d08be518915b14c5081632c9099237a2e32079c14307f502960a1916680eb029407980750a1e127c2588205091e2ac45668a83153a1934045420589622b4424185e70b2501d603a83390a1d03ce03a80a501e60c84287841b081a127c2588341040a0d7454e8a8f0bae2ac4258822f093628bc1a4830c86bb106c206849f09620d0410284b1045e126c2d2830d0bb21aa45578a2d0bfa2a6a102c41b081a127c4528acf153e29cc24d822f07e20c341b68a31158a02ac102870b15950d06452835d080a2a3c5588aa707120fbc83487730d7a227c19a822f193e28bc53085bb20522b0c1a086f908962b2418687990a260e9a202c35d045e327c35482fd955e2a345528a5f05fa1b821aecaa915a22a445598acf0c56)) (q (ReplayFast.packedGroup 6 0x1b0a079c00f0d6902de0078246813f003c286407d801e01f203bc00f08590196007923680c3003c366405f801e22da02ec00f0b05016e00788aa808b003c1ed4043801e06e2020c00f0e21008e0078022807f003c03b4013801e1dfa008c1a9095d003e02d80430022016c280801300b6003c1e2896d131613544d14013807e010443d400f80b60044280805d1c02004c00786a91159003e00780b70089017602f8e01007e010445c89a300ba262c05584d51d26041448a405f80b60044280835f00b50176008850100b7017402d819d00230f441e4805f0022127c1bd84c509b225d202fc49507a10116354897e80230f441e4849500be2774175805b00c206540088967008a00fc4c583eb07b100464c582eb00be27741e88011001e00fc0a883c9071e0654261841b117202ac24a8ea680bf0f44021c49f079100d60be8ea08027019485680650026244401f91b91166285432c8235130a47e441a82230fbe017402d8043006a010405584d921321f3c84e805f13f6118c27b89c904aa3a241a5855703e6040c8f69353033a3a7202fc011001e11b42ee87090692054c1854013942a00fc03291b9116606c4503864d0bb221e417580450086004c02f8911013e154c23687c926e2155c4f681c5133e186c08289d30f9e1f343e5889f1c3242ec6f788e3060a0a8c14c82b70566181c24f80f31371027e48888791166027c4fd41b190f200fc03291b91166011431f89fb142a244404fc91b13090196032802912760bac0a08e0100ca00a44598011001e0544021803f008210c2032c06508ee2852032c0651c02027c23740659b4e003c009805f23420c5490391af23f6019204fcda700ba0bac008800f02a203fc02d8043007e088c04f81b1114222220d8cda700b6003c111809f00be0174167801102a203fc0d884ab033906c6175804300821e6c0d8446f910221e441f802908dd11de488893b000a281a237c847000a21ca236c0450086157c2a94463916627ec0e7891086f700fc020884882e302ac0b842eb86f60bac4158029098d0f661ec85ae86f70bac856882a85d720cc175837a86bf11a41af42eb8fee011423188051066136402082eb0c7e0f1440e880d10110bae175883288c720cc1bd850107a212541e443d1807e010408e42eb8d52208a076c0ed0e02054205bc0b7269908361068c0f094a083460782eb0956014a175c2eb02aa2f2c52f814109d200b42318c10841b2f8c86d846d17ea12845ec83870b6e30442eb84d905d62f2c34a8bb9041a0f2c5b682091bce302428990230511083686d846d17ea0f442508bd90b6e2f8c6088699177223742ab820d1812153c2ee856706760f3c237802e841b0e1c2eb84d905d62f2c28982890f9e427498b820d0a822bdc5b681cd075a177c4648d6f26bd0f465f18c1121b62fac83987cf213a0f445ec83e321ea17bc2ee88f487a316dc1758bcb20e61f2c81783d10a22144c96b8c0318120bdc2ee855f267e2bda1e8c38705d62f2c83987cf0eaa175c26c9317041a2bdc1e88b6c88db1a7486e8c1108ee2f6496c8b6d0bb20bac5e5814b09a2212c24185ff08d9120e268814b0d4e41dc3e5447797c630442db838905d62f2c266888314bd0e9e0a583ef04ea0e9c34f911488db45dc52f41978a02065a233c1831e75118e2628f7e88c31294271444b819e30ea222cf971d6605dc7b2403b80522af4856803a82f309448658178884b3d647ba816902d63b8c72290cb084910c63d784f2884b473c128439f873e111489d43fb860a09dc37240c18baa03020b9c4b1025a05ca1fcd0ed03fa00742e8405786d6049c02b41af835e2acc2678a9e87e7005c4844351a4ae0d42051c54501450d4631d835087e31e941ba867b08c107be1c081ee81b30384042849f02a5005606c8015050a490a1f6c19d0942054c0aa80ed22590fa6082827108710f3e0cd819900ed0f162368663078a1a343088d890d1217bc1f383e90efd0f16294866308da12a4126863b19120fd41e286b70b9618321e2c3f50c76198c23684c90f190bee2f08f9e84c70bec13143a78cbe149a1d2c6af14590e7e120872c86db1a3c475435f808221a21a8c4950896198c2704341a20e42f43dc42578d3204920b7c6630809045e08b816f095632e20b7ccbb022e251c354816f196d062e8dc90ef1ade0fc208bccb50316045c65c425384e6081c9b5418d822203a40a3418b996a00a465b86ad1975045e3558cba818f133c1c585db0156469c104814b04a6062c39d873d1bb6031c38687550dda0fcc12b874b228606340f2835f022e38ea19ec6630c760fd4083433b915617b2189c2090cb6073c4d4430d94960c3452086ab0d5a29240148a46861b1d643f58a4b146a0014523816f8a1a05ba17acca50d5a32a2173c2e705e90bf624485ee854b0f145548651159d085e10b87e284c714ac40a417982f23bbc73e81851db105e60bc8e8302ee3b8a0bcc17f02f239ea105c02f08d2025a102d2d5150a050c647419789fa00ba0acc1f92551025e01784fd032e127c283816f08ee105420385ef02b24a0419291b5060a185418986670df24ca404b4197893e00bc27e815502b344ec12140f584c6056407a416f88ea00ba0acc4d104c5051e865872b20f9049646483ad1ade406a080c2ef0d9d022e32991a8809b17b41eb820a805f) (ReplayFast.packedGroup 6 0x1a4064809901020d6c206841510be0dac42a409983e21722040c03921120414922841510a901a679180390cd2107c0998415053a103c20e81a310aa12247bb83f91f020d9c23e8f5d00d21d9a039c08f0cd202cc00f808101320924865815f0a5e05947948e4b007200940398001026a03147cc841f0266105414e840f083a123c42a90ed09120fe4330811b222200747d690e903d1031604c801f010209248658165011e19a479481191c96009400f8249082a21540ba80c5026b030c7cb40c5800200e488840739c9600947948039023a007c12480b30c26068c039811302661034064813510be21541b5820f0ece031487c817583e23e5a0b2c17502ba38d20afc16502be392a0d1c61b0536123a04cc081011e02cc04c81a1825618ec1ff4099a1be19a4059801f0132033c61d819d2662365c089840d0a4a051c01c81a11c523994739802706d639840f880cb031a10220d0c039004a05840628f131e060dac77f906703e206360829244828f3b540b08e34813302cc00f8121013205940b08491063606340a38ed4831b0c6c09080b303023a040a3c40f082a18ec15881070147198c2724099813238d2040c01f0282473c0a38081226e437c06980450256048403c80a30e2e124463e8c1b02c6041476a40a38102034c04780b3239e44dc86f8045025604840a3807909be168c04a848702260194158868909e61c6c0f88c7d124a306c0d180a1020a1b8c0518e8d23a63d02040c0b3239e051c00f837f023a05a403c93430e56043c0888907019a01c4035801d002e41ac37f83bf0102111415385a11f9e434c12d8349178e1dec1874147a196169c08e408f803e051c0168055011e455c0c681a1028231f460d81051e7605940b1815f1c6a3b542d38f288343007c0a380551eda06848e78e4102d605b47a9844b1dbd068600f814700aa00b4047818d00a6047436588630342025433984868343007c0a38055005a023c0c68f23023a1b2c431811b1d323db4720802502da3b7c07e841d13a23d947bb86e304560d940d082d31ec2494c7fa414780a6007c09f814703be0dfc89b90df0256228c02286010fba4acc0f68edf1d323904013816d1eda0c6c7b4867303e2047c8e98f7d025e3de20f6c1851d02058470f40b38d361a6405941df827e007c8e78249038344dc86f812b247a44ca0a3c2430242033c9988d9725ba051c8e787dc828f060c76a8161239e38d209fd0cb048630ec067812190f603de07b818503063a3207bce99030e3c8a047c053003e00b402a846101ee09b486591570c3e007c61d80cf011e124207bc01f00aa00b48ab864908c20fd403c826d019e4cc44288d9720fa4b0c210861b04f622d422a86d30656085c9784079803e01e41368669028e047421f8853084605a448381c11dd200047a98dbd0242119409f87630daa18ec19e80f7086e1a1c1c8830e8383007c0e0815b02ee3a020e0c01f0322064c03c8169120e09b43348147023a10fc429844908463b7c74c8f79004e00dc1b092451b5a10fc31d833d086e1a1c1c88f6903da3d720dfc63b086e1eaa0b4c33902be05a476f4147803e092403cc0790c7648240a3812b03be0ffa0a3c46b0cc645942c7927106f901e689b801f00a600b402a846100f2186c332907d0552025412d88a1105901e664f864907ea01e420281070167080c6d64079993e187c00f827b226601e445a808f85f24c6203cc64907ea437c89b809500ca0a8481983d522ca47140e086b6807700c4047400f829e003a00fc03b157a35b4029801f1546014c331824d0c760fd422687ab0b1e36341668557156e0ffc671401f957a135c211807914fa29b413a84c107f62aac18681470cc202cc31f83f103520b1c00f8352828f0f3c55b82570512289c3e5902f22a101e655e81f700f212c426b812d154501e65368659049a19a403c830d0bb210048de83fb0f9e1f34303826f04e242743ae833d035229645518661058e0c1408281bf086a2adc38c81471e660d84362876880f30f3c2ef91532372062c4658a59239e17042e18ab5150e289c03c81b31f7a3964112839b0bae2a5a0fbcabd14da00ec3a781f714b209c41fd830d0316170425743fb8cb210048de87cd1c324354027914b154507de3a78a6d058e0fec81a91530f5607dc865830d1546138482e8401839a073c6fa8ab687e319842b18de287d7136426a8aa887ab10841fb84ae81ab0f5408284d5069a03521edc66308d61a1c1ecc3fd0dfa10dc22a43cf80762aea03acaa9079e2a9c3548aa50d562a8c04f8475016e01d21e8c47500e90f3e0148aa5095637821e4c50b005d0e1610892f286f7340c3578d0486bf0e148ad4349970a0d241af86ad16f90d7e1af84ab17050d7e1a486a917090d265c0834906970f1404f809686932e040148b83170a1aac5be433b82c63e8219ccf5302c63ba214cc4f9080108d699f8381241d002600485dd046a01b414c40098bba0f9c004432f816e17ba18ac91904aa1102076d1530a36473c1f8400f801e03b20cbc00f032d01d6007807485d7003c1e74129801e04a2105c00f0415085e00782168547003c19c4299801e0cea017c00f005d025e00780968057003c015401b801e006a12ac00f0975091e007848c846b003c19741f3801e22320e2c00f0ad906e600787f28363003c3f74103801e)))) (q (q (q (ReplayFast.packedGroup 6 0x29480584ed2011029627a84ef2019013e1258145009e325c61180a50b8231e46f580ab14fe221c0e7828123823aba052c145009e039c0148ca9192e06546118c6b014a1394331847111fa36c464e878b0f821d5436e8c78814b051c64b900d1f5613d489b90df2016029445190d91905051e64b84c318f1013e0a280e7009e1aac60d81470363426463741478f9e1f2c84e87bb035617bc34482c705960b345e381b1067e3182027c5d9028a092c0738029192a30840ca820f0f9e1f3484e8e19035617bc34482b7058e0b345e689d104e23e5c027907b1255051607380290f0611ac89d8145028e32546108c81098a4e220a3c0e70f0611ac0a2913b0d56306c0348c7d09ae041477b8f46828b44ec64b8c231906065425f81051e8e3ca477b8415226e01940a38f2281cf051400f80e7005207b40fb81e3152107de89b824b0b8247046f581dd03ee29cc54f931d159507de89b824b0b8237ac0ee91c10052007c0af86ab15924c7454e41ed828a007c07381ed150a299453a85d9041e0c943e782cb059a42740d881ab0bdd07b68b681ed14e6298c54882710b8207dc6f5855715964c2c85141ed803e00a40f681e3003e131414487cf213a00a40fb85571392057a0fbc5ef07c20f94009832483db07dc01481ec83ef00a42b185dd1a82078e3558a8e828b039c04f83c50952045c5488a7509ae195c2ec916d0d4e299c52887cd020a09c470c82b522fa07346fa8a8a81cf07dc2f780b703ee17bc1eb824b0052007c0738145098a17643558a711592083c6fa87cf039a1c343aa81e3153905160148acb15a229cc33090c11bea0c0c56281a314c61444318858f035209c455481451565039e2ea801f03ee17bc1eb80290a3a073c07384c5041e1f3c386875503c61aac54e40e78a7607dc10990a50b1e039a109c01f0ea61b7454f41f78052155c2b1834b003e14740fb85d513921e3c85290b90f9a1b7454f820f898a41420fbcacb03db1aac56441e994e2078456441e38156426a0f0c275041217540e789c9264610e43c881810d7d077e201833283b3310c6878b99062634f20d5c5570ac63f52099c0130a6504a60948132834b1a641ec41a38c2606aa00ac119002906862b8880e82d30f940b44193858e084a0c8d105089d0636177825282eb141c1e4416b8b2e0e520b4c0d30de1059600b83b282bf29cc53686ab14e1054e3cf801e82a30e841bd413f85ea1aac4034135921631243fc8c4a8267299453882f7143504a609482f9264d04a657e83011841048e355851e82373c0c77c82af1da9015e02b807302da045673a8e1f030e38d2088d0cb246a44ca083c1430282322a07fcff708ce3db2070c613231d03366b785208193198c3ce40af819e04c464f80ff002e09fc8d980ae818b04ac0858017244902e686f840c8167142c4e840a3845e2b42050c1a5046e2732047c5091b2d01ce78a8ed5030e3a0202bcff71e76061c75d400180d203848658057000201c4039862d1c9501ce03490cb00ae0004039817b011e01c407080a10cc604a407f806b211618b470f40a1876e01c2047c0e10c1605440428e1e80e701c4070862d1c6901c6038807302fa05fc71a91cf1d1901ce42491cf1ce901c67d58f291c96061c8e78ea08003015c865806901c219a4882801f00e200e40398415011e3eac0008fa9030e046c2138ea108be02143b3815302a2125c050842f1f2d02860f081751f32107c04182970f2612240838dd9096a078a047c025032606440b5817d1fee212480680831fe2028404781f11fd102861b5926f2015023e01c818d024501ce03480e1092a476477b841500e60c241718f8b056101ce20a808306a101c600f8f2902d63cec041841506a2007c0b58f3b01c23d1c0bf8e8d010a0544845806b060a3cba02bd0cb0cd201a495085a718760a0c16380b901ae033c039802500e2036c02b88191e8d015e03c8119011e07c402b900b030e3b22047ceb3030e3fa203ccff1030e3ae202bc03905821cbc398923f00ae01e420b9003030e3b1203ccecb030e4032039ce351cc239947388039023207c4160872f0e6648fc3a18e6f041e105c739407180d2028c95082471ded01a6059808f0cd201cc03480711e4600e403c813f0b4e30ec72080b901ae033c7b280250dc60204431811b06d602842118663248a126c0f882c71ed1028603c84e5027d020623584e480f301c404091cf024201e4272408180e601c47918edf022a009c01c806921be023c334801f1c8205b47b6831b1ed23d940f880c30102033c6cb8f7d0d1202647bc80a11ec20abc844836b06ce3dec7bb83b1074502868b1854d03b1026608a802700720282040c0731c8201a400f8edf02da3db47b280c306363da40f880711e4604540138039011e19a409080790102026409c88630d123d7c7bc80a186c210a204cc01f00e601c479180691dbe39040b68f6d06363da4040812100f23a647b281f1022a009c86f9137011e274429291d31ef23d7c45f906e8103096c4508f61055e2dca038c08f00d202cc0d0406980e6023c33480b3003e3d4c0c9819100d2432c76f824902d2009c8e789071d320dfc01b80790fca0334395810f0222214c37f83bd00e201ac00e8f7701420d9c7e78f6509e24442034c01f1ea606440c986690166047479191cf1c820924012816b1eda) (ReplayFast.packedGroup 6 0x7ae1d5881883c309ac1604087843e021c86941a381620c7a02cc6ab05a21a7412b8db105a21aac12b82b900b2068c104855918822fe431981e11a6a17742b190c1267e1dc20f0c64303c20c4c15b85571a1a11ac34441a38d5e1aac2ac8d3880b307ac25181a30d32092c27480590c7215ac03185a91d521fb47cf907b07b613941d580aa80b30b44355825705722eec85587c50f16301c02c8cd48347092c0f58df50cc2068c0d441eb83d6095e35786ab0d3a13a402781350f3e33f468141eb8d5e1aac34e88ef05e6340c0f5879e83674bec0d985b50c6a081c17782730e761ce444f87030e3e40a445393630b8a0a441b481f10811019e255806683a317b40e883c884ab0cf427041fb84aa2a6a001c5ef06ee15340fd800304d200842a34255953e1aa4026c04d153900a60148ad084a7052c146421d860e085c01741f989960e9a0f1c0cf249a1b6a0bec17d113507166c8920b005d04061c080d7007d03ae02584ae813b015c18f4067a15a019c252815500d1019e01486ad01d5013607581c50053369c0148101215a190425592692342129400f8a8501ce28c41768ab304e6081c1c481e2805312ac0148101073242b464b8641094a349c6d385bf234230046928b570fae019c0c68207013a350c39d85cf009900a68568da7005213a42528155040a00b42698f7e820312ac08084ad19aa4c242568ccf152200a401681f9094a331a0fcc4ad152207e40a090ad090212e40aa8f7e83f342b40fc4101a15a04040fcc4ad18d504062568a911b4e2f6c13982f101d619048d08b2b0b6a4bf40c640eb8052040425580eb00a5040625290ad005212ac0298da7005a05540838e211efd03ae25280291b4e083427490ad095a190454d8a81159e03ac54691a1020228b209bc13716ad072618a831e826f014c5818005162903ae710805281cb0c7c19183150a0902c616282c3007d0186282831f19360b140308440810f0884011405b80b6039412d819b0162021c87540e5832e066c09b81f91126039487d810f003a03ac234834f03b5039609b819b112607e402d80e504b208740e49224843b05d497740e583f2016c1298197026e43dc09080190012076a02dc09f061a094c0cb819b026e039402d85ef111e47041e98479043a46b2072c13701c9094e18d8137062a027c28282cf040205d42f740e18cc6163c31d833d08d60df426480e0849f017c2f74057826e015a123c36b248a13541ee421d878e0f0c7634089843a02241988260846f32b465941fd8b221ff202bc31b01c6015c92480d3261e01fc1f6405781c6015c0fe809f1b3d07f602b81970059015e0fe80e325420c6c6c88056838f37640e341fda49a038a0acc7af1ec9038e0718095063605642f7935300b647140fe91f682b3038c04a809f139d038e18d823701c6056418a90bf04c602cc2f788ff040246d41678905013e08ce27a806881c7038c072c2010465038e87680e501c60b3c04f824d13a20bf211bc029059e12ac89b4233816617ba0acc31b06ea4cfc12a920e80db01b40ac422583ae3f3c8544217909a085410b90bf01a615f49878dd9224a0c7c70b83430025085e10a90bf109a034c10a857d063e04dc0fe9125059d084e76984431cf205f4249415b884a05e40ad833a841f065c136417b86ae1a12086c155060e492203cc0791e71028e70f8e3502f6392a03bc6a91459012e251807700962aca03bc077014604340fbd153009e0c32086c4a9003e12b43cf40a383ee039c3198693009612a400f84ad01461ee43b6810d15520fbc36085890f2a29ca086c04b0952007c03b81f701ce28c440d84ad01461abc56787bf0e3e18cc34d833d04de09f42e38ac5021a06cc19a829101e248220fbc4ad00962b4203bc04b095a01dc56841e38d7243848c3407783ee12a400f81e3041e12a403b420f841e11ac33181f7009612b49c08a3110621794562878b046218f4073420f809612b403a9381153e484c35e87c30bca1e2c56241f780962a120f1c20705ee12e40a590590e920b6435e85f90f86215a03bc3a5003d012e254801f0d56078c2568a83145e12b4254801f0b821e7c6f58ac9153a179456185b509462ac425b869b0bea012c1868aa70bbe01dc19e41e38952007c25184ad03c628bc55882070f3e17042f28ac30b6a057c6f58659153a2b249b7855d0f9d078e254814681cf07dc53080e714a6078c52b8a630d5208341e288e114aa012c52e41f78956039e073801e83d3027c1e840e794c61aac35680e714c1078e0f18a6101ce298c0f481ed8d5a007a0f4c1e3095629820f1ca6303b3127c0a341c58d5a12ac00f41ab8d5e007a0a3c6ab003d05160cc819b038a17ba073c0290419019e103818d11ae08ca027c2c7063e0b1c02785ef0d120c9405b8dc6809f0c1417682c70052155c2b58563064a027c03380e7009e051485587c5028e07846a9878b1ab5051e62c878b1899039e18282c7064a027c02785d905da0c1418885570ad6158c23882c7064a027c033802901ce06ac0a38c3907722c220d5cc4903c2351a073c06704960a3c35581d9028218c43a840678052039c033801f0d5607a2033ca8514e6019c56541478ac60a2c2ec8557028e27240d58d170db212f439f41478bb21e24852902f0f9a1b649b38560828b0ea402740ab9fba3fa41278ecc814b)) (q (ReplayFast.packedGroup 6 0x434409a807d05e2014c09b80931ccd01f609f8cfd02a101d6163805680cb0c1c10b405d863e07a419140518a86216431b404f8f4a0dd437d8ef2809712fc86c404380ea0026027802900862b3c3158423054a09fc0328a9f00120c340258ab307de0e2c5398a9f0bb60824014869504ea01442ee90c121ea2b142bd86f480a32a7c2ed8acb04961c12025c49f00c90026027804b00ca2a7c2e18043159e00a421185df25b21a944648a910aae0f5c1c3826101be2b2c8608009158a0664539805d020a0144073808b0d321ca444f82b880cb013c0218acf035600a2021c34b009e00a413f8043156607e40af4043809e29cc34c810500ca010c19240658cbe09fc13a804f0052012c15b82c70566039c392902f0e3a0a0442e81ad0559010e082804f0846470c02182c706360ccc79d404380860d2c89b90df084601fc06985a300ca01f4272849c80ff108c8e1810504fe007c02780290096088c79c8f371e4638d402c814904cd010e0c7810504fe197c13a834b003e013c025813d256e00640c486eb0dd2386481790d505660b5451b81cd056e0bb4199830d01e6005c042807f03fa010a028c04f005209fc0fc8ab2809f012c2e1865704fe026c00f815f06861aac2608051009e0b2446482110bbe0f2c22e929e8137135c13f865701f6039c05b82ed0eea0c3496c809a81f7012c18880b681e7008c07d80f2816f0c7c02d83228097012c0148a3104fe29cc05b8acf0c56333205bc27f009629cc05b802903f2127c55940b784fe012c53982751462081c19d8029003e016418688cb158a18c43b8404b84fe012c00f81ed0d5612f41a182d305420b1400581930cc2057c46582af04d60a2469187cb01ce40bc163858d24d9012e02580b70265012e13f804b07c607ec2eb83350d5216945168a8d04621cec8a88a6e84630e1c13f8a2d040e1a5479592c70a222b1c8608ac0809709fc02581fb066a175c32b86950d5216945168a8d040e08c43e7884284630e1c79592c70a222b1c37c8ac0826717bc005809f0cea00ba028c66100170d2c126827f0266064c005807508e201442e188c9075a0ab46f589e1055614d2028c34b0266064c13f800b00ea11c407388cb04d60b141459214801700a400f84bd0016039c18185570ac60abc14487cf213a1ecc026400b919609ac014824d0506094c16481a90c76002c16286a500a20ab20c9c02905861964027c30d009e039c00f827f098a1dd4176826306460c7c04a819282670d2c00f827f026601641864133826601d41a584711196177c00f824d0b1e155c2b98563046223241d682ad13c20aac206935e846309fc07382730d560d3c56241338696007c13f82ff10620c0456285b10c62016418685df069a039c1998133267e28c411886a0826709fc1a582ff06022b14318801f00b20c341a685df14e609d42ab85730ac60d3c2e188c9174a04cc02f434f8666039c518828b23a220821a6c63d06060d341a7885714610d3e3d48d9911910d362b18acb0aae1f0484e87b3153d0c06539827f0c72232c2b590c1061a1a0c1818acb056e0ccc32142ff8696051a15cc2ad252a1a9213fc27f003e0d2c54082b90d522a1213fca850d560ae20c4c105097e0622024c62504fe012401142ad8bbe170c10888c9000e0e12140c30d0052465c5424117982a29d41568281022e0bb418082ff161a2efc635828123ee41944378349009e233208bcc6b18b6175c140834d18c21aa41a78c670f720f1480e86df022d0d3e1568a7f18b631ac14086a918ce0f1408b878b072e318c4658348869b0a043558c6a855b31ac14082ad0d563182156c2ad11c2319a156cc6b0d520a0206ac1cf0baa0352037c34d00de04c4156819b08fd0ab6156824d069e102c33f831e855b0d3c1a6830301ae04c42c382ac869f0d3406b889c869b142461d429d88e602c2115c29d00ad07a602b805a806b061c01a41d79bb2075c7fb8fe9117a045411581e8846f130c262823682770e0c09d803e85373004354829a81d719c422987a680cf019c075415380ce054a008c06700210d0e033879e8677019c6bd433980ce4e02094c067025104fe033813e82bf019c0af415180ce054219ac0670fb50b9e03382e684c7019c13141a180ce0682199c0671b610cc60338740865b019c416413580ce04d218cc06711bd0c4e0338446861f019c28c430980ce23ba17ec0670865026e033809a85ef019c2b742f580ce187a178c0670da50bbe033931885c7019c34b42d980ce4ae2169c06710490b460338acc859f019c65242c980ce2ac2162c067145d0b0e0338a708583019c55342b980ce2a0a157c06715910aa60338a8e8543019c414429b80ce2ffa14bc0671a9d0a4e0338b748523019c64a428f80ce33da146c0671a090a2e03383188503019c634427b80ce2d52137c067163909ae0338ac284d3019c25741b981a210ac0dc402b80ce00ac257426187d60cb454f410780ce081438386a9020d00ae03384690055039618280e4845b07c436441e980ce2c2c1168b0316121aa458380b700ce2c2458586a9160e08b40f48b02845b019c58486ab1615089e130822d1cc2089c72c422d845a08ac7de42619f863f8c1148e668127024c40f4259859211ec07e82570d12137403d40a181420a9a12bc2930561092e54f8acb069a2aa2023c0471d41) (ReplayFast.packedGroup 6 0xde001809b006d00ee001809b23e614ba01bd1cf00a1000e04d80b701be002402b8003006e06140c38f671ec63c840f880bd23e604ac76e80b3004e047c7b883c709de37ec1ee8f6f06d63dcc28480c7025d000e04d80b701be00ec00480571d6e3ac474b81f103063a2c8f9812b1cfe02cc013811f02c2186475f8e1d0bde13bc069805f2562023c75e8ec1000619cc4818246816f037c01d80b70012015c01080f723e604ac05980eb1d923b2c7598eb9024e07c407b91f30012032c2758e990282006c740834b0ce6009c49a824681d700dc0c28f691eca3df40528edf0c0207c405e8673024e009c12340df816e3dfc01d80b70012015c04d814101be3b0c7f6803703023cf48f9812b11e63c2c05980d3004e047c7f286191ff6023c0ce81f11ffa17bc1a581450ce60dac2ab8c99041a0b3c1af903e81bf00ec05b800900ae0a2c111802104f247cc09580b31d9a3fc47f4900d1e2a180401b826503e202f40138516807702dc00480eb01e2037c34c803a81bf03c405b809b0012473c06f800511e503c607885950b3a1a640e884d281e303ac067808f016e002402b809b239e037c0028885120a22bc41784ed0ce6049c0f88053041a142c48c85ef028a23fc97880cb048e072c143887081d7033c04780b70012015c04d824d0d12017c09580ff01bf033c14581250169031e00480570f56003205bc197001200b402b87ab09c9026e004809b118d02760cb84e28137015c2c6401b80360a4202cc32300b2024e8e7837e80b30164045d1f304850166176849f00121e9c02c8093051e136414b40598116002402c84c3098a026c0a08c7880b312c426184c505160164146408b896200240ca809d0516022c0788179157235bc20a8156811712c40ca84e9011609448e78ef109de13b40c18f551eae128c3f0408b8962022c11d816b1571022e258837f09621a6455c8d6f011603aa04ec009087622448f991cf0a6d026e0ca8f510962128c55c85970b560ebc12282371c7d01661fb8ab918f2078c2cf918b00b22e42046c09d0011006e04982e30036002404d808d190a080c69390c9215600c43e287d3067e0a2465e87a31a41023600482e30136023464b8c1b0946045c19f87b9203a06c2046c69900120b8c049809b016e023485587c5067e128c66740b7828218cc01886a9219242ac3e287d3067e0a2405b8659018e16f42e085c31992254c0d98b22818f37ac62240b78d4e15e4350409b978e30045da865904ea477c5ef409385c600240f5809b0126300426c8bde8127134c258869909460d7401880928137325c26c8c6e8127333c19f87b9209602361d4818d173e04945ab401b80361aac004801b013613440a18bc71836024c1a0401b811a006c0468bcf00120c3c0a18c970972234408b85e5193a1e2c3dc876d065231e2046c009061e120426980de8013002c07d80b7011a0024091801e801309fc07380b705e618cc00582730012052c082830d202e1ce4855871f0f8a1f4c18b91610232134487186a9018e2a6a08cc4a91521041613f814b01ce02dc17986330016432485587c522c2040c35492d91519040e96c8a90816f03ec0aa800b04fe039c13982d905920b4401484d10c9a23141868dad0206007c05b81250515040e356802881f7127c00f83430017010c331800a81e70adc1f840ed88323d6c87540e387be1bdc0da40df8296037a060c695018101fe34d807e81bf416416b85811a3d03660c78298819313342fa40bf845e00a204dc14309a2459a049c4d10af215fc0f3408b88260e7a03fc30701d901be16081050585013e17b8b56800b0014115844b009202bc037844b0a16033c047804e80df027c083404f9ef63d947be804f1ed1001600290cb01fd001646382ed089603648e7831f02620bb4071829f058e455c3d2812905ce0ce400282270d5209ba027c36b089613a40f88673244a005c52182830ed1012624f844a808337146d7815d1ad500f630983250562032400640339dee0472018c6a905b500968068ff1047a402a010c00d0a1201fc09c846b13a2067489b80cf0062383c0a9832d00aa00cc0558135004205c401240338bde0774001854b08b100c609c800d0a1227440ce80cf1c1e44dc235843f065a00c401980aa8077041c6d74033827206ea018c509001a04e44e8843f0a42134c6c88ab8804b054467c4021898a136402986a9051d006e09f8c96801b1424272800c801f2ddc3558292801b101c01285090d9644ec09c819d019e44dc006806f13a2034c0f5800f2436006c940822500fe09742088269254e00c412f80210432071c0eb40218d3607541e0401b8a121044134803b020609f4024400f801a142409c819d04d20e340b4400d8a121b2c01281eb0d3644ec03f806f04ba04e40ce80d3019e44dc86f83f7001e00841c9801b0822077c1ac800d0cc20b74170804f0da2075a007c50907ee1b2c012813913a200cc007804080671a6c0ea85ee804b14240f5808b1b9a04e4284819d019e4adc4e8921b01a63fa473a807f00f2009408c8f46804b009401e80792016401c76681f1082200cc05f408b8a1204e44e8808b0a422ae2045c509027227440ce80d308220dbc1344085863e01fe03f819b053a07a203fcdc70bde080409d81390cfe0e0c2908169008a0c540678e0f065a0c6c978815300ae))) (q (q (ReplayFast.packedGroup 6 0x2acc081915304fe0ce496a81af2199004e0128a310a26003455985bd0026000c05f87c1153e0e2c1b6818b0619004e0728025146216e402d8acf0c560034559827f040e004c42b40258076014400183b500b6014413f80030a762b3c315800d15661a3c56292830b6201940de804502a617bc1f382eb0049019601d85c322020c3453980c1264609d424281b6808b014413f85c3035a07fc94885770efa054c1c090ef008a328c186405b801607dc07380651596016c2ab856b0aea2b141af88ed14610196539800b03ee039c1388deb2182170c5628a3101e621da02dd35d001a2acc539800b03ee039c1388633049a197402d830d075a0cbc05f801f0b1e115c554405b94e6073c0068ab3153e174c2c78aa880271f042ae8a9e801b013c024804f001607dc0738a73155200342ab85630ad62b2c562835f146201fc1f4830c801b2aa424f805b035217bc5548a73001607dc00f80130d1200341924013897e0b34395867913a2019400983790c0a13947c5800480cb12fc06884e501b214b4002405b801617bc53986130c3609f445d82cb059a06e48dc8225061a37d454f80d51595013e24f815280930ff434c86630c761eac23584a301c20692022c49f035d00fe2b38565007d00d601a8848808307c40f0403980420212013c3730819007686985990b42086c2594017803a0484020849f008a010400e8509000a005c00187b501ea472c8694017808a001400b91c122a606bc102814302821364636401d8122007464f80412196011404f819b002e00140c28e81004e041c0b081630942387c75d803b014d00760208045000601940274005807200740208045000a04ac86580170fba034c0ba808b049e041a01cc01d000a432c00b8045009e3c54110821502c2488c73a401d8082001400b8045004e023c00e402784fe052c24f82c915661aa404f8aae803b0014022812b009e086c18680ab1232110406b81ee800b001400b80810242473c73a8041003a01142748f471fd20374061819900b63fc40f88673004e3c5402480af04fe002c0a58aae804f033c3db80992006401c1b8832b004e243404640278656470491d81d3066e0bec0444005802e04848e78e75008a05840028f14803b010402285092019005e7bf801d002e04840458045000a06ba00ec08b1efe06bc7bf80170242473c02280410a1213a49598f7d1e463b7c720886d0072109c013816d01863db418d81751ed208b42924017808a005c0018041226603a40354017808a02048658c9f0c92024402081990a12470c89983ff002e03a412081650cca007418d803b054e488c83281591efa3dfc7b28f611ed23de474c8e41024e07941e6836101590076899801d0222016c874825b02b20c6489e834881230314022408fa382086c027408b893e0102040ce0d01021a6c0018699008236b407a9175020d020634c81af1c1901160228175008101160228929008101161218041227600ba020c0450076010404390cb0102019c26980930f4d01161918041810e44dc86f812b11460104022810b01d214e2022c041010e44dc86f88a30102008418d8b53025a01143098800808b07cc86f91371146432c210826907760d1438940418102021c020812b038244dc86f800309a60114865810f021600740748fa503b6096c05587dd06190106040869b0c3a000c2c3808f0ed61a6c04091cf09a601046d7801f04fe081435582d8810f020404380030486022c30e8587011f19244e88d9901fa10841d882688117090c0408121019e022c04685c104d1023687780b48117090c05c8120810f022c1218121019e112c6cb80ef08a2472c043408b848601641218121010209a44bc841b2381020655c85211ade0e3c3f389d106fd01ae86980658b4216640e84035806a3a340bf8f2880b301ac08780cf001a218c06b82330dc501460329230809f364493f9132808f3e2c491403b86220c1c001403780060c4401b8095063d00de001831121be00dc06b81a2806f000c1888375241d00962e1831109320c7c8f082a30f4200ba004c04f05ee00c413d40038006055424f8008803702ac45e8fe9201a19cc15f40098036437c0018155006e0084950800900ae4adc00c84a3004a1a2403d8347242e018a012c0090036015c0018155256e00dc0108495092e437c251803b1b2200941aa81ea80771de400d4037811a006e1918003003600ce87e832480370a2c00d800302aa441400483251f1604948508495042600cc0b380a28067011c174401b8006473c14a8091006601c2001c0030036024c01b401b832e00dc258801b051608e411f800900aa00ec003c24d09ca001c2f1858e807712c400d800900aa000c272806908d60aea01bc03b006e000c1bf4037800600dc25880590416134a01dc4b1032e000c01b811d0012000c00d8055007618ec21b8324807700dc0018699013a03e201bc003001200dc34c809d008100de0018009006e022c3d340378036065c03481970516000c0048037007641ec6b783ac8077015404084fa806f065c001841500be0aea00dc0030136002401b8f511b723e840a08197003600ec29b91f3082a0144724805f881a0fcc91d403b8012000c04d80371f42065c0168db9239e017c02840378006026c004803b0a6e00dc8e7815b0f5a065c0bb802d1b56017e18f81bf0e55) (ReplayFast.packedGroup 5 0x473c007800d00a243f4041935900e20ba4881800902fa01b4076860880270034005800f0036001402a801280370c8c006c039001e3644005800d060a0c6c95090df249a00140168079026a009415e805300960bf422883f506a900360058065063d002e0078197093e07140ba914d003a14240cd821d248e002c08a80bb001a46e42f7830506364434023807900e6047c00d927901e9002e007801d0336066424f914d02ea1fa400592a8803b003c0cb81c5093e00d404b802b25b24282007c045000a327c00b802d0cd201a410f90430d3600a402b913721be0c7c0e18021007a1a2492890d3003a20040808db504362e8445181130262228424384f3001e21d408d804106c60a140b08f5c8053327c03490430d3600a41928933057500a60028ba10492432c02f811c804b0834184829a803f125412a4013806600d2006c0e500b9002e2f7803f1b690016002804f002500160028029003e09ac01282c109ae195c005800d058a07dc07382c300de09c402690730f9e1f3444f8e191bde0ad41598557039a0adc6fa86891e321394157913b06b214f2012c0490025007e009800b001a018c2b58639003e05bc13b827d10fe22ea00fc00500520b04012801f0b52004c026910f20e618fc3e782af0eaa1ec425182a8804b15ac1974013800a0b2400982d1004a12a4154802909a20f1416083ef20d21af43e8828911c20aba012c00d00cd004e3348153000a0b24026838b00521934348800d058a4dbc3e787cb0eaa42ec0098025061a450c9a483d704d611a40a2802e804b001401482c9009a19349b787cf113e0e2c268802480270014164804d071600a426882c109ce004c281402580160014014800d058a454c8dc818b01ce02a42de875704d60f5c473400b800a002a006c00500a2002e0058334800b00340028146802704f400b4005800a003402d80430416027c28480130b721aa40128aae80cb0c5499890d126b1016e0ec800c80270014021800d00a201da002c00d000a002c0188005002612040aa8045832e005a002c00d0d56007c1e280510d5228b42dc8469000a004a012c051145a001654d84d1005e065c064819b000a0c3484591b880270034009801f093e0f1419040138d56003602d815300262b2c02d8acf21822b140128a31001a039407381a1017e1efc38f839d14e500360098acb004a0034559800304fe0ce402281af252e0c32012c5dd0b8600ec028920f046a1e0400182a305d60c9a009c05b02a600945188013158a016c29d928306be039c022830d153e17540128a3100262b1402d8513159e0034559838b10fa1e249438a72808b016c567862b001a)) (q (ReplayFast.packedGroup 4 0x762d0859903a209b400b401b808a005c00d820f081e432c1268069082a047442a84f510be139401387fa803730ec0058003003610548b480588037002c0044015858e0022009c471001100460308008801f002c001400d801e000a004c1350012014c17a82ef00d20be440b862b02aa42ac3e291610946207a004c135000600242e0815100fa130c18985df26ae0f941f080b1064a0c7c89b89d11876228c02a88bd0096021c17282fd032219940844009827e04d40068827001200ec01b8322801b0cc4018845a80171a6c007800b001a00446c8800500ea005401c88d9063e011c344803b2492004c0cf801b03ea01ea00dc2b10cd2007c06d81eb1fe23c5473a8fcb1fd208a4071401391b2001403a80390d120c7c01d88fb029a053c0119249008e1eac03d849503d60cac0094015a29a003c859800d0022001403a800b21be364434d803911b20c7c0238689056200ec08688fb067a18ec0b984df02f6004e7f48f471fe23c548068e751f96401c061836100290046005800d11d2003c19290fd1f160c8c16f82dd0026033485088cb21d6106c00888c10cc219dc30290e90ffe17ba009c2dd0d36007c01a400d8016003c0068013060a0c7487e801d003600d200ed1532141006e136800480270034191800d064a002c00280550026) (ReplayFast.packedGroup 3 0xa002c00680030002451c003800902a9000600381550002002624f8008800300ec010831b000e006400182570d12027c2b589cd054e314c0008ef701490036001820b002a0c92003c017032e003c0088007061600da003c01704da00442e1800d0f5200ec00192f1034e001c754401180260d2c00b85ad002600440058003058e11c4192805904b20672009c011002e011402a4011801e005c0cb8017001a457400984e4801b003400d8d9b0021006e008801b0b42003c0e482c70882487401e80a08023007400b8055005a004448c401d803a16842cc843d002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28600 : (runProg 6 (evenMask 217) (s28600,get4 s28600 0) p28600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h64 h78 h79 h88 h91 h95 h96 h103 h106 h110 h120 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28600 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4002 u78 78),(R (R Z7770 u31 31) u95 95),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R Z4708 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2125 121),(R Z5402 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2925 57),Z6546,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4188 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1282 u91 91),(R Z4823 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2295,Z5557,Z2295,Z2295⟩,⟨(R Z3099 u128 128),(R (R Z6892 u31 31) u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z493,(R Z4346 u91 91),Z493,Z493⟩,⟨Z1520,(R Z5094 u91 91),Z1520,Z1520⟩,⟨(R u110 Z2484 110),(R Z5750 u103 103),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3530,Z7118,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z716 15),(R Z4545 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1863 68),Z5232,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),Z6092,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3780,(R (R Z7368 u31 31) u95 95),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4038 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R Z4757 u78 78) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2186 106),(R Z5429 u91 91),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2942 121),Z6732,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4229,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1335,(R Z4868 u78 78),Z1335,Z1335⟩,⟨(R u110 Z2376 110),Z5579,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3183 u46 46),(R (R Z6937 u31 31) u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z561 4),Z4389,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5127 u103 103),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2581,Z5818,Z2581,Z2581⟩,⟨Z3568,Z7178,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),(R Z4618 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1946 u46 46),(R Z5302 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2745 117),Z6224,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3809,Z7450,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4133,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1124 u88 88),(R Z4777 u78 78),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2223,(R (R Z5487 u91 91) u127 127),Z2223,Z2223⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6770 u31 31) u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4265,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1420 u32 32),(R Z4891 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2409,Z5682,Z2409,Z2409⟩,⟨Z3341,Z6996,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z602 15),(R Z4469 u103 103),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u106 Z1746 106),(R Z5164 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,Z5841,Z2635,Z2635⟩,⟨Z3603,(R (R Z7258 u31 31) u95 95),Z3603,Z3603⟩⟩,⟨⟨Z908,Z4649,Z908,Z908⟩,⟨Z1973,(R Z5329 u103 103),Z1973,Z1973⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6330,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3877,(R (R Z7513 u31 31) u95 95),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4165,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4797 u78 78),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2265 u42 42),Z5525,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z3027 121),(R (R (R Z6820 u31 31) u88 88) u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,Z5070,Z1490,Z1490⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5718 u103 103),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3454,Z7062,Z3454,Z3454⟩⟩,⟨⟨Z657,Z4506,Z657,Z657⟩,⟨(R u4 Z1827 4),Z5185,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,Z5966,Z2694,Z2694⟩,⟨Z3722,(R (R Z7323 u31 31) u95 95),Z3722,Z3722⟩⟩,⟨⟨Z970,Z4674,Z970,Z970⟩,⟨(R u120 Z2068 120),(R Z5368 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2845 117),(R (R Z6414 u31 31) u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z3970 u127 127),(R (R (R Z7634 u31 31) u88 88) u95 95),(R Z3970 u127 127),(R Z3970 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u78 78),(R (R Z7782 u31 31) u95 95),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R Z4725 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2164 106),Z5409,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2929 57),(R (R Z6582 u31 31) u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4196 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1309,(R Z4843 u78 78),Z1309,Z1309⟩,⟨(R Z2318 u46 46),Z5561,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3103 u128 128),Z6904,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z523,(R Z4357 u91 91),Z523,Z523⟩,⟨(R u96 Z1530 96),(R Z5100 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u110 Z2493 110),Z5793,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3538,Z7132,Z3538,Z3538⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R (R Z4550 u103 103) u127 127),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u53 Z1879 53),Z5255,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),(R (R Z6134 u31 31) u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3786,Z7395,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4043 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R Z4762 u78 78),Z1088,Z1088⟩,⟨Z2198,(R Z5447 u91 91),Z2198,Z2198⟩,⟨Z2946,(R (R Z6739 u31 31) u95 95),Z2946,Z2946⟩⟩,⟨⟨Z281,Z4241,Z281,Z281⟩,⟨Z1339,(R (R Z4875 u78 78) u127 127),Z1339,Z1339⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z5586 u127 127),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u64 Z3265 64),Z6946,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4397,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),Z5135,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z5823,Z2585,Z2585⟩,⟨Z3577,(R (R Z7193 u31 31) u95 95),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z849 65),Z4624,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1950 u46 46),(R Z5311 u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2750 117),Z6254,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3835,(R (R Z7456 u31 31) u95 95),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4141,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1128 u88 88),(R Z4782 u78 78),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2233,(R Z5492 u91 91),Z2233,Z2233⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6783,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4282,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1436,(R Z4896 u78 78),Z1436,Z1436⟩,⟨Z2413,Z5687,Z2413,Z2413⟩,⟨Z3355,(R (R Z7003 u31 31) u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z613 15),Z4481,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1765,Z5169,Z1765,Z1765⟩,⟨Z2647,(R Z5846 u127 127),Z2647,Z2647⟩,⟨Z3671,Z7275,Z3671,Z3671⟩⟩,⟨⟨Z915,Z4654,Z915,Z915⟩,⟨Z1988,Z5334,Z1988,Z1988⟩,⟨(R u117 Z2786 117),Z6362,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3881,(R (R Z7533 u31 31) u95 95),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4170,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1205 u56 56),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2269 106),Z5530,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3052,Z6842,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z427 65),(R Z4314 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1498,Z5076,Z1498,Z1498⟩,⟨Z2454,(R (R Z5724 u103 103) u127 127),Z2454,Z2454⟩,⟨Z3462,(R (R Z7073 u31 31) u95 95),Z3462,Z3462⟩⟩,⟨⟨Z664,(R Z4517 u103 103),Z664,Z664⟩,⟨(R u4 Z1834 4),(R Z5192 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,Z6018,Z2700,Z2700⟩,⟨Z3730,(R (R Z7344 u31 31) u95 95),Z3730,Z3730⟩⟩,⟨⟨(R u4 Z980 4),Z4685,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u120 Z2076 120),Z5385,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6430,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨(R Z3982 u78 78),(R (R (R Z7657 u31 31) u88 88) u95 95),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4022 u78 78),Z7834,(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z4730 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5416 u127 127),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z2933 121),Z6634,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z228,(R Z4209 u103 103),Z228,Z228⟩,⟨Z1313,(R (R Z4848 u78 78) u127 127),Z1313,Z1313⟩,⟨(R u110 Z2322 110),Z5567,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6912,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4364 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1537 96),Z5106,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5799,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3546,(R (R Z7139 u31 31) u95 95),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z759 15),Z4592,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u117 Z1907 117),(R (R Z5267 u103 103) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z6182,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3792,Z7412,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4047 u78 78) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,(R (R Z4767 u78 78) u127 127),Z1098,Z1098⟩,⟨Z2212,(R (R Z5461 u91 91) u103 103),Z2212,Z2212⟩,⟨(R u57 Z2951 57),Z6749,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4246,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1363 u31 31),(R Z4881 u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2401,(R Z5661 u103 103),Z2401,Z2401⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z6972 u88 88),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4409,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),(R Z5142 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z5829,Z2602,Z2602⟩,⟨Z3586,(R (R Z7206 u31 31) u95 95),Z3586,Z3586⟩⟩,⟨⟨Z879,Z4637,Z879,Z879⟩,⟨(R u110 Z1961 110),(R Z5318 u91 91),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2758 53),Z6294,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3854,Z7474,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4154,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1151 u31 31),(R Z4787 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2237,(R Z5501 u91 91),Z2237,Z2237⟩,⟨(R u57 Z3002 57),Z6790,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4290,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,(R (R Z4903 u78 78) u127 127),Z1447,Z1447⟩,⟨(R u15 Z2417 15),Z5693,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3376,Z7028,Z3376,Z3376⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4486,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1805,Z5173,Z1805,Z1805⟩,⟨Z2661,Z5855,Z2661,Z2661⟩,⟨Z3680,Z7297,Z3680,Z3680⟩⟩,⟨⟨Z940,Z4663,Z940,Z940⟩,⟨Z2001,(R Z5352 u103 103),Z2001,Z2001⟩,⟨(R u53 Z2817 53),Z6378,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3885,Z7578,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4179,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R (R Z4811 u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2278,(R Z5536 u103 103),Z2278,Z2278⟩,⟨(R u64 Z3070 64),(R (R Z6850 u31 31) u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z440,(R Z4334 u91 91),Z440,Z440⟩,⟨Z1506,Z5081,Z1506,Z1506⟩,⟨Z2463,(R Z5730 u103 103),Z2463,Z2463⟩,⟨Z3470,Z7082,Z3470,Z3470⟩⟩,⟨⟨(R Z677 u46 46),(R Z4522 u103 103),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1848 68),(R Z5208 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2706,Z6038,Z2706,Z2706⟩,⟨Z3737,Z7356,Z3737,Z3737⟩⟩,⟨⟨(R u4 Z987 4),(R Z4690 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2100 57),Z5391,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R (R Z6458 u31 31) u88 88) u95 95),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨(R Z3988 u78 78),(R (R Z7702 u31 31) u95 95),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4029 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R Z4752 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2178 106),(R Z5423 u91 91),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2937 121),Z6680,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z251,Z4220,Z251,Z251⟩,⟨Z1319,(R (R Z4854 u78 78) u103 103),Z1319,Z1319⟩,⟨(R u110 Z2330 110),Z5574,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6923 u31 31) u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4374,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1551 u78 78),Z5110,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5814,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3551,Z7145,Z3551,Z3551⟩⟩,⟨⟨(R u96 Z803 96),Z4610,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1924,Z5292,Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z6206,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3801,(R (R Z7435 u31 31) u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4126,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1110,(R Z4772 u78 78),Z1110,Z1110⟩,⟨Z2217,(R Z5479 u91 91),Z2217,Z2217⟩,⟨(R u121 Z2974 121),Z6764,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z334,(R Z4252 u127 127),Z334,Z334⟩,⟨Z1396,(R Z4886 u78 78),Z1396,Z1396⟩,⟨(R u15 Z2405 15),Z5678,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3331,(R (R Z6983 u31 31) u95 95),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z590 68),Z4414,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1715,(R (R Z5147 u103 103) u127 127),Z1715,Z1715⟩,⟨Z2611,(R Z5836 u127 127),Z2611,Z2611⟩,⟨Z3593,(R (R Z7239 u31 31) u95 95),Z3593,Z3593⟩⟩,⟨⟨Z895,Z4644,Z895,Z895⟩,⟨Z1966,(R Z5324 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2762 53),Z6312,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3873,(R (R Z7492 u31 31) u95 95),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4160,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1174,(R Z4792 u78 78),Z1174,Z1174⟩,⟨Z2241,(R (R Z5508 u91 91) u127 127),Z2241,Z2241⟩,⟨(R u57 Z3012 57),(R (R Z6797 u31 31) u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4301,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1472,Z5061,Z1472,Z1472⟩,⟨(R u15 Z2421 15),Z5705,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3417,Z7053,Z3417,Z3417⟩⟩,⟨⟨(R Z650 u78 78),Z4494,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1816 u103 103),Z5180,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2668,Z5866,Z2668,Z2668⟩,⟨Z3690,Z7304,Z3690,Z3690⟩⟩,⟨⟨Z966,Z4668,Z966,Z966⟩,⟨Z2032,Z5360,Z2032,Z2032⟩,⟨(R u53 Z2821 53),(R Z6404 u88 88),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z3914 u91 91),(R (R Z7599 u31 31) u95 95),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4184,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R Z4817 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2282 106),(R (R Z5541 u103 103) u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3088,Z6884,Z3088,Z3088⟩⟩,⟨⟨(R Z466 u42 42),(R Z4341 u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1510,Z5086,Z1510,Z1510⟩,⟨(R u64 Z2473 64),(R (R Z5737 u103 103) u127 127),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3495,(R (R Z7098 u31 31) u95 95),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z709 15),(R Z4530 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1857 68),Z5226,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),Z6052,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3756,(R (R Z7363 u31 31) u95 95),Z3756,Z3756⟩⟩,⟨⟨(R u68 Z1004 68),Z4702,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5396 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2918 57),(R (R Z6498 u31 31) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z3993 u78 78),Z7754,(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4005 u78 78) u103 103),(R (R Z7773 u31 31) u95 95),(R u1 Z15 1)⟩,⟨Z1023,Z4721,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z5405,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z6550,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4190,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,(R Z4824 u78 78),Z1288,Z1288⟩,⟨Z2306,(R Z5558 u127 127),Z2306,Z2306⟩,⟨(R Z3100 u128 128),Z6898,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4348 u91 91),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1526 u32 32),(R Z5095 u91 91),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2485,(R (R Z5751 u103 103) u127 127),Z2485,Z2485⟩,⟨Z3531,(R (R Z7119 u31 31) u95 95),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z718 15),(R Z4546 u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1864 68),Z5233,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),Z6106,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3782,Z7374,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4040 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z4759 u78 78),Z1076,Z1076⟩,⟨Z2189,(R (R Z5430 u91 91) u127 127),Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z6733,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z277,Z4230,Z277,Z277⟩,⟨Z1336,(R Z4869 u78 78),Z1336,Z1336⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5580 u127 127),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R Z3206 u128 128),Z6940,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4390,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z5131,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2582,Z5820,Z2582,Z2582⟩,⟨Z3570,(R (R Z7179 u31 31) u95 95),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R Z4620 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1947,Z5304,Z1947,Z1947⟩,⟨(R u117 Z2747 117),Z6234,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3823,(R (R Z7453 u31 31) u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4134,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1125 u88 88),(R Z4778 u78 78),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2224,(R Z5488 u91 91),Z2224,Z2224⟩,⟨(R u121 Z2979 121),Z6773,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4266,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1431 96),(R Z4892 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2410 15),Z5684,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3351,Z6998,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z603 15),Z4477,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1750,Z5165,Z1750,Z1750⟩,⟨Z2639,(R Z5842 u127 127),Z2639,Z2639⟩,⟨Z3613,(R (R Z7259 u31 31) u95 95),Z3613,Z3613⟩⟩,⟨⟨Z911,Z4650,Z911,Z911⟩,⟨Z1982,Z5331,Z1982,Z1982⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6338,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3878,(R (R Z7522 u31 31) u95 95),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4166,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4798 u78 78) u127 127),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2266 u42 42),Z5526,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3028 121),Z6829,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u95 95),(R Z5072 u127 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z5719 u103 103),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3455,Z7065,Z3455,Z3455⟩⟩,⟨⟨Z658,(R Z4509 u127 127),Z658,Z658⟩,⟨(R u4 Z1828 4),(R Z5186 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2697 120),Z5970,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3726,(R Z7333 u88 88),Z3726,Z3726⟩⟩,⟨⟨(R u4 Z973 4),Z4676,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u120 Z2070 120),(R Z5370 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2891 120),(R (R Z6416 u31 31) u95 95),(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨(R Z3977 u78 78),(R (R (R Z7643 u31 31) u88 88) u95 95),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4017 u78 78),(R (R Z7784 u31 31) u95 95),(R u65 Z22 65)⟩,⟨(R u53 Z1041 53),(R Z4726 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z2166 106),Z5410,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2930 121),(R (R Z6584 u31 31) u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4198,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1310,(R Z4844 u78 78),Z1310,Z1310⟩,⟨(R Z2319 u46 46),Z5563,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3104 u128 128),Z6907,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4358 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1531,(R (R Z5101 u91 91) u127 127),Z1531,Z1531⟩,⟨(R u110 Z2495 110),Z5794,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3539,Z7134,Z3539,Z3539⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R (R Z4552 u103 103) u127 127),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u53 Z1885 53),(R Z5257 u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z6158,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3787,Z7398,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4044 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R Z4763 u78 78),Z1090,Z1090⟩,⟨Z2200,(R Z5451 u91 91),Z2200,Z2200⟩,⟨(R u57 Z2947 57),Z6742,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4242,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1340,(R Z4876 u78 78),Z1340,Z1340⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z5654 u103 103),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u64 Z3267 64),(R (R Z6950 u31 31) u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4398,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),(R Z5137 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z5825,Z2598,Z2598⟩,⟨Z3579,Z7197,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),Z4626,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u110 Z1952 110),(R Z5312 u127 127),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2751 117),Z6256,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3837,(R (R Z7458 u31 31) u95 95),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4142,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1129,(R (R Z4783 u78 78) u127 127),Z1129,Z1129⟩,⟨Z2234,(R (R Z5493 u91 91) u127 127),Z2234,Z2234⟩,⟨Z2999,(R (R Z6784 u31 31) u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z353 4),Z4285,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1438 96),(R (R Z4897 u78 78) u127 127),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2414 15),Z5690,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3357,(R (R Z7004 u31 31) u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z615 15),Z4482,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1771,Z5170,Z1771,Z1771⟩,⟨Z2648,Z5850,Z2648,Z2648⟩,⟨Z3674,Z7284,Z3674,Z3674⟩⟩,⟨⟨Z916,Z4656,Z916,Z916⟩,⟨Z1990,Z5337,Z1990,Z1990⟩,⟨(R u117 Z2788 117),Z6364,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3882,(R (R Z7536 u31 31) u95 95),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4172,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4804 u78 78) u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2271 106),(R Z5531 u127 127),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 Z3058 64),Z6843,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4321 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u95 95),(R Z5077 u103 103),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2459,(R Z5725 u103 103),Z2459,Z2459⟩,⟨Z3463,Z7076,Z3463,Z3463⟩⟩,⟨⟨Z666,(R Z4518 u103 103),Z666,Z666⟩,⟨(R u4 Z1836 4),Z5194,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2703 120),Z6020,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3732,Z7350,Z3732,Z3732⟩⟩,⟨⟨(R u4 Z982 4),Z4686,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2078 u103 103),Z5387,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6440,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩,⟨(R Z3984 u78 78),(R (R (R Z7658 u31 31) u88 88) u95 95),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u78 78),Z7846,(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R Z4731 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z5417 u127 127),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u121 Z2934 121),Z6642,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z248,(R Z4212 u103 103),Z248,Z248⟩,⟨Z1315,(R (R Z4850 u78 78) u103 103),Z1315,Z1315⟩,⟨(R u110 Z2323 110),Z5569,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6914,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z546,(R (R Z4366 u91 91) u127 127),Z546,Z546⟩,⟨(R u96 Z1539 96),Z5107,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5800,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3547,(R (R Z7140 u31 31) u95 95),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z760 15),Z4594,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u117 Z1914 117),Z5289,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z6184,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3795,(R (R Z7414 u31 31) u95 95),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4048 u78 78) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,(R Z4768 u78 78),Z1101,Z1101⟩,⟨Z2214,(R (R (R Z5463 u91 91) u103 103) u127 127),Z2214,Z2214⟩,⟨(R u57 Z2953 57),Z6750,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4248,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1364 u31 31),(R (R Z4882 u78 78) u127 127),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2402,(R (R Z5662 u103 103) u127 127),Z2402,Z2402⟩,⟨Z3321,(R (R (R Z6973 u31 31) u88 88) u95 95),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z586 68),Z4410,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,(R Z5143 u103 103),Z1706,Z1706⟩,⟨Z2607,Z5830,Z2607,Z2607⟩,⟨Z3587,Z7216,Z3587,Z3587⟩⟩,⟨⟨Z882,Z4638,Z882,Z882⟩,⟨Z1962,(R Z5319 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2759 53),Z6296,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3861,Z7476,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4156,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1153 u31 31),(R (R Z4788 u78 78) u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2238,(R (R Z5502 u91 91) u127 127),Z2238,Z2238⟩,⟨(R u57 Z3003 57),Z6793,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4292,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1469 u31 31),Z5057,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2418,Z5696,Z2418,Z2418⟩,⟨Z3382,Z7038,Z3382,Z3382⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4487,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1813 u103 103),Z5175,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,(R Z5856 u127 127),Z2662,Z2662⟩,⟨Z3683,(R (R Z7298 u31 31) u95 95),Z3683,Z3683⟩⟩,⟨⟨Z950,Z4664,Z950,Z950⟩,⟨Z2002,Z5355,Z2002,Z2002⟩,⟨(R u53 Z2818 53),Z6382,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3886,(R (R Z7579 u31 31) u95 95),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4180,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2279 106),(R Z5537 u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u64 Z3071 64),(R (R Z6851 u31 31) u95 95),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z446,(R Z4336 u91 91),Z446,Z446⟩,⟨Z1507,Z5082,Z1507,Z1507⟩,⟨(R u64 Z2464 64),(R (R Z5731 u103 103) u127 127),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3471,Z7085,Z3471,Z3471⟩⟩,⟨⟨(R Z678 u46 46),(R Z4525 u103 103),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u68 Z1851 68),(R Z5215 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2709 120),Z6040,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3738,Z7357,Z3738,Z3738⟩⟩,⟨⟨(R u4 Z989 4),(R Z4692 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2102 57),Z5392,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2914 57),(R (R (R Z6460 u31 31) u88 88) u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R (R Z3989 u78 78) u91 91),Z7724,(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4030 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R Z4753 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5424 u91 91),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u121 Z2938 121),Z6718,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z254,Z4222,Z254,Z254⟩,⟨Z1320,(R (R Z4856 u78 78) u103 103),Z1320,Z1320⟩,⟨Z2336,Z5575,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6929,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4378 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1644 96),Z5112,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5815 u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,Z7150,Z3563,Z3563⟩⟩,⟨⟨(R u96 Z804 96),Z4613,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1931,Z5295,Z1931,Z1931⟩,⟨(R u117 Z2742 117),Z6208,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3803,(R (R Z7444 u31 31) u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4129 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1119,(R (R Z4773 u78 78) u103 103),Z1119,Z1119⟩,⟨Z2220,(R (R Z5480 u91 91) u127 127),Z2220,Z2220⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6765,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4254 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1397,(R Z4887 u78 78),Z1397,Z1397⟩,⟨Z2406,(R Z5679 u127 127),Z2406,Z2406⟩,⟨Z3335,(R (R Z6992 u31 31) u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z592 68),Z4416,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1724,Z5157,Z1724,Z1724⟩,⟨Z2613,(R Z5837 u127 127),Z2613,Z2613⟩,⟨Z3594,(R (R Z7248 u31 31) u95 95),Z3594,Z3594⟩⟩,⟨⟨Z897,(R Z4645 u127 127),Z897,Z897⟩,⟨(R u110 Z1967 110),(R Z5325 u91 91),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u53 Z2763 53),(R (R Z6314 u31 31) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3874,Z7494,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4161,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4793 u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2242,(R Z5521 u103 103),Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z6808,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4302,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1473 u31 31),Z5065,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2428,(R Z5706 u127 127),Z2428,Z2428⟩,⟨Z3418,Z7057,Z3418,Z3418⟩⟩,⟨⟨Z653,Z4501,Z653,Z653⟩,⟨Z1818,Z5181,Z1818,Z1818⟩,⟨Z2669,(R Z5868 u127 127),Z2669,Z2669⟩,⟨Z3691,Z7310,Z3691,Z3691⟩⟩,⟨⟨(R Z967 u91 91),(R Z4670 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2053 u56 56),(R Z5362 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 Z2822 53),Z6408,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z3930 u103 103),(R (R Z7600 u31 31) u95 95),(R Z3930 u103 103),(R Z3930 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4185 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R Z4818 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2284 106),Z5551,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3092,Z6885,Z3092,Z3092⟩⟩,⟨⟨(R u106 Z476 106),(R Z4342 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1517,(R Z5087 u127 127),Z1517,Z1517⟩,⟨(R u64 Z2474 64),(R Z5740 u103 103),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3500,Z7099,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z710 15),(R Z4533 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1859 68),Z5227,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R (R Z6066 u31 31) u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3763,(R (R Z7364 u31 31) u95 95),Z3763,Z3763⟩⟩,⟨⟨(R u68 Z1006 68),Z4704,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5398,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2920 57),Z6508,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z3994 u78 78),Z7756,(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4008 u78 78) u103 103),(R (R Z7776 u31 31) u95 95),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),Z4722,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2128 121),Z5406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),(R (R Z6570 u31 31) u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4193 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,(R (R Z4825 u78 78) u127 127),Z1302,Z1302⟩,⟨Z2313,Z5559,Z2313,Z2313⟩,⟨(R Z3101 u128 128),Z6901,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4349 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1527 96),(R Z5096 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2489,(R (R Z5752 u103 103) u127 127),Z2489,Z2489⟩,⟨Z3533,(R (R Z7128 u31 31) u95 95),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z720 15),(R Z4548 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1871,(R Z5234 u127 127),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z6110,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3783,Z7380,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4041 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1079,(R Z4760 u78 78),Z1079,Z1079⟩,⟨Z2194,(R Z5445 u91 91),Z2194,Z2194⟩,⟨(R u121 Z2944 121),Z6737,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4232,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1337,(R Z4873 u78 78),Z1337,Z1337⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5584,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u64 Z3219 64),Z6941,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4393,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5132,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2583,Z5821,Z2583,Z2583⟩,⟨Z3574,Z7185,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),Z4621,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1948 u46 46),Z5305,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),Z6236,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3830,(R (R Z7454 u31 31) u95 95),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4135,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1126 u88 88),(R Z4779 u78 78),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2225,(R Z5489 u91 91),Z2225,Z2225⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6776,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4278,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1432 96),(R (R Z4893 u78 78) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2411 15),Z5685,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3352,(R (R Z7001 u31 31) u95 95),Z3352,Z3352⟩⟩,⟨⟨Z608,Z4478,Z608,Z608⟩,⟨(R u106 Z1755 106),Z5166,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2645,Z5844,Z2645,Z2645⟩,⟨Z3620,(R (R Z7260 u31 31) u95 95),Z3620,Z3620⟩⟩,⟨⟨Z913,Z4652,Z913,Z913⟩,⟨Z1984,Z5332,Z1984,Z1984⟩,⟨(R u117 Z2784 117),Z6340,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3879,(R (R Z7531 u31 31) u95 95),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4168,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1185,(R (R Z4799 u78 78) u91 91),Z1185,Z1185⟩,⟨Z2267,Z5527,Z2267,Z2267⟩,⟨(R u121 Z3039 121),(R (R Z6830 u31 31) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4309 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u95 95),(R Z5073 u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5722 u103 103),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3456,Z7071,Z3456,Z3456⟩⟩,⟨⟨Z660,(R Z4510 u127 127),Z660,Z660⟩,⟨(R u4 Z1831 4),Z5190,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2698 120),Z5989,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3727,(R (R (R Z7334 u31 31) u88 88) u95 95),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z976 4),Z4681,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u120 Z2072 120),(R Z5371 u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2897 120),Z6422,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨(R Z3978 u78 78),(R Z7649 u88 88),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u78 78),(R (R Z7788 u31 31) u95 95),(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),(R Z4728 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5411 u127 127),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 Z2931 121),(R (R Z6592 u31 31) u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4205,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1311,(R Z4846 u78 78),Z1311,Z1311⟩,⟨(R Z2320 u46 46),Z5564,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3105,(R (R Z6908 u31 31) u95 95),Z3105,Z3105⟩⟩,⟨⟨(R Z543 u91 91),(R Z4361 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1533,Z5103,Z1533,Z1533⟩,⟨Z2498,(R Z5795 u127 127),Z2498,Z2498⟩,⟨Z3540,(R (R Z7137 u31 31) u95 95),Z3540,Z3540⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4589,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u117 Z1903 117),(R Z5265 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z6170,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3789,(R (R Z7402 u31 31) u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4045 u78 78) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,(R Z4765 u78 78),Z1093,Z1093⟩,⟨Z2207,(R Z5452 u91 91),Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z6745,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z304,Z4244,Z304,Z304⟩,⟨Z1344,(R Z4877 u78 78),Z1344,Z1344⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5656 u103 103),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u64 Z3270 64),Z6961,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4400,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),(R Z5139 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z5826,Z2599,Z2599⟩,⟨Z3583,Z7199,Z3583,Z3583⟩⟩,⟨⟨Z864,Z4628,Z864,Z864⟩,⟨Z1954,(R Z5313 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2752 117),(R (R Z6260 u31 31) u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3839,(R (R Z7459 u31 31) u95 95),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4145 u103 103),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1132,(R (R Z4784 u78 78) u91 91),Z1132,Z1132⟩,⟨Z2235,(R (R Z5498 u91 91) u127 127),Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z6787,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4286,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1439 96),(R Z4901 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2415,Z5691,Z2415,Z2415⟩,⟨Z3373,(R (R Z7006 u31 31) u95 95),Z3373,Z3373⟩⟩,⟨⟨Z644,Z4483,Z644,Z644⟩,⟨Z1782,(R Z5171 u127 127),Z1782,Z1782⟩,⟨Z2649,(R Z5851 u127 127),Z2649,Z2649⟩,⟨Z3675,Z7290,Z3675,Z3675⟩⟩,⟨⟨Z917,Z4661,Z917,Z917⟩,⟨Z1995,Z5338,Z1995,Z1995⟩,⟨(R u117 Z2789 117),(R (R Z6366 u31 31) u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3883,(R (R Z7537 u31 31) u95 95),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4177,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4806 u78 78) u91 91),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2274,(R Z5534 u103 103),Z2274,Z2274⟩,⟨(R u64 Z3064 64),Z6845,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4322 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1500,Z5079,Z1500,Z1500⟩,⟨(R u64 Z2460 64),(R Z5726 u103 103),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3465,Z7077,Z3465,Z3465⟩⟩,⟨⟨Z669,(R Z4520 u103 103),Z669,Z669⟩,⟨(R u4 Z1837 4),Z5205,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2704 120),Z6034,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3733,(R (R Z7353 u31 31) u95 95),Z3733,Z3733⟩⟩,⟨⟨(R u4 Z984 4),Z4688,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2083,(R Z5389 u127 127),Z2083,Z2083⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z6454 u88 88),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨(R Z3986 u78 78),Z7694,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4025 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z4732 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5419 u91 91),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u121 Z2935 121),Z6654,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z249,Z4217,Z249,Z249⟩,⟨Z1316,(R (R Z4851 u78 78) u103 103),Z1316,Z1316⟩,⟨(R u110 Z2325 110),Z5570,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6917,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4368 u91 91) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1541 96),Z5108,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5801 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3548,(R (R Z7142 u31 31) u95 95),Z3548,Z3548⟩⟩,⟨⟨(R u15 Z762 15),Z4597,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u117 Z1917 117),Z5290,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),(R Z6188 u88 88),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3797,Z7421,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,⟨Z1102,(R (R Z4769 u78 78) u91 91),Z1102,Z1102⟩,⟨Z2215,(R Z5476 u91 91),Z2215,Z2215⟩,⟨(R u57 Z2955 57),(R (R Z6755 u31 31) u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4249 u127 127),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1367 u31 31),(R Z4883 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2403,Z5673,Z2403,Z2403⟩,⟨Z3323,(R Z6976 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z587 68),Z4411,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,(R Z5145 u103 103),Z1712,Z1712⟩,⟨Z2608,(R Z5831 u127 127),Z2608,Z2608⟩,⟨Z3589,Z7224,Z3589,Z3589⟩⟩,⟨⟨Z885,Z4641,Z885,Z885⟩,⟨Z1963,(R Z5320 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2760 53),Z6298,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3866,Z7480,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4157,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1154 u31 31),(R Z4790 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2239,(R Z5506 u91 91),Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6795,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4293,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1470 u31 31),(R Z5058 u91 91),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u15 Z2419 15),(R Z5697 u127 127),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3413,(R (R Z7044 u31 31) u95 95),Z3413,Z3413⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4490,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1814 u103 103),Z5176,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2665,(R Z5861 u127 127),Z2665,Z2665⟩,⟨Z3684,Z7301,Z3684,Z3684⟩⟩,⟨⟨Z956,Z4665,Z956,Z956⟩,⟨Z2003,Z5356,Z2003,Z2003⟩,⟨(R u53 Z2819 53),Z6384,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3892,(R (R Z7588 u31 31) u95 95),Z3892,Z3892⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4181,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R Z4814 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2280 106),(R Z5539 u103 103),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3086,(R (R Z6853 u31 31) u95 95),Z3086,Z3086⟩⟩,⟨⟨(R Z462 u42 42),(R Z4337 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1508,Z5083,Z1508,Z1508⟩,⟨(R u64 Z2471 64),(R Z5735 u103 103),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3489,(R (R Z7086 u31 31) u95 95),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z706 15),(R Z4528 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1853 68),(R Z5220 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2710 120),Z6042,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3739,Z7359,Z3739,Z3739⟩⟩,⟨⟨(R u4 Z990 4),Z4697,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5394,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2916 57),(R Z6468 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R (R Z3990 u78 78) u91 91),Z7730,(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4032 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R Z4754 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5425 u91 91),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u121 Z2940 121),Z6721,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z264,Z4226,Z264,Z264⟩,⟨Z1326,(R (R Z4857 u78 78) u103 103),Z1326,Z1326⟩,⟨Z2347,(R Z5576 u127 127),Z2347,Z2347⟩,⟨Z3158,Z6933,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z557 4),Z4385,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5113,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2560,(R Z5816 u127 127),Z2560,Z2560⟩,⟨Z3564,Z7164,Z3564,Z3564⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4614,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1937,Z5296,Z1937,Z1937⟩,⟨(R u117 Z2743 117),Z6214,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3806,Z7447,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4130 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1120,(R Z4775 u78 78),Z1120,Z1120⟩,⟨Z2221,(R Z5485 u91 91),Z2221,Z2221⟩,⟨(R u121 Z2976 121),Z6768,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4257,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1398,(R (R Z4888 u78 78) u127 127),Z1398,Z1398⟩,⟨Z2407,Z5680,Z2407,Z2407⟩,⟨Z3337,Z6994,Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4417 u127 127),Z599,Z599⟩,⟨(R Z1736 u42 42),Z5158,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,Z5838,Z2623,Z2623⟩,⟨Z3595,Z7254,Z3595,Z3595⟩⟩,⟨⟨Z901,(R Z4646 u127 127),Z901,Z901⟩,⟨(R u110 Z1968 110),(R (R Z5326 u91 91) u127 127),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z6316 u31 31) u95 95),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3875,(R (R (R Z7503 u31 31) u88 88) u95 95),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4162,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4794 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2263 u42 42),Z5523,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3014 57),(R (R Z6809 u31 31) u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4304,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1479,Z5066,Z1479,Z1479⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z5707 u127 127),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3422,Z7058,Z3422,Z3422⟩⟩,⟨⟨Z654,Z4502,Z654,Z654⟩,⟨(R u4 Z1822 4),(R Z5182 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2692 u56 56),(R Z5872 u127 127),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3719,(R (R Z7311 u31 31) u95 95),Z3719,Z3719⟩⟩,⟨⟨(R Z968 u91 91),(R Z4672 u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2055 u56 56),(R Z5364 u103 103),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6410,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3938,(R (R Z7602 u31 31) u95 95),Z3938,Z3938⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4186 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R Z4819 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2287,Z5552,Z2287,Z2287⟩,⟨Z3093,Z6886,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z482 106),(R Z4344 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1518,(R Z5088 u91 91),Z1518,Z1518⟩,⟨(R u110 Z2481 110),(R Z5741 u103 103),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3524,(R Z7108 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z712 15),(R Z4541 u103 103),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1860 68),Z5228,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2723 53),(R (R Z6068 u31 31) u95 95),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3775,(R (R Z7365 u31 31) u95 95),Z3775,Z3775⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4705 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2121 121),Z5400,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z6524,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z3996 u78 78),Z7760,(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4014 u78 78),(R (R Z7779 u31 31) u95 95),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z4724,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z5407 u127 127),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z2928 57),(R (R Z6576 u31 31) u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4194 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,(R Z4842 u78 78),Z1305,Z1305⟩,⟨(R Z2316 u46 46),Z5560,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3102,Z6902,Z3102,Z3102⟩⟩,⟨⟨Z517,(R Z4350 u91 91),Z517,Z517⟩,⟨(R u96 Z1528 96),(R Z5099 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u110 Z2491 110),Z5789,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3534,Z7131,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4549 u103 103) u127 127),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u53 Z1874 53),Z5250,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z6116,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3784,Z7389,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R Z4761 u78 78),Z1087,Z1087⟩,⟨Z2196,(R Z5446 u91 91),Z2196,Z2196⟩,⟨(R u121 Z2945 121),Z6738,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4236,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1338,(R Z4874 u78 78),Z1338,Z1338⟩,⟨(R u110 Z2382 110),(R Z5585 u127 127),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R Z3237 u31 31),Z6943,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u4 Z566 4),Z4394,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5133,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2584,(R Z5822 u127 127),Z2584,Z2584⟩,⟨Z3575,Z7192,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),Z4622,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u46 46),Z5310,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),Z6253,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3833,(R (R Z7455 u31 31) u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4136,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1127,(R Z4781 u78 78),Z1127,Z1127⟩,⟨Z2230,(R Z5491 u91 91),Z2230,Z2230⟩,⟨(R u121 Z2981 121),Z6782,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4281,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1433 96),(R Z4895 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2412,(R Z5686 u127 127),Z2412,Z2412⟩,⟨Z3353,(R (R Z7002 u31 31) u95 95),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4480,Z609,Z609⟩,⟨Z1761,Z5167,Z1761,Z1761⟩,⟨Z2646,Z5845,Z2646,Z2646⟩,⟨Z3637,(R (R Z7262 u31 31) u95 95),Z3637,Z3637⟩⟩,⟨⟨Z914,Z4653,Z914,Z914⟩,⟨Z1986,Z5333,Z1986,Z1986⟩,⟨(R u117 Z2785 117),Z6350,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3880,(R (R Z7532 u31 31) u95 95),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4169,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1203 u32 32),(R (R Z4801 u78 78) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2268 u42 42),Z5529,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R Z6839 u31 31) u95 95),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4310 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u95 95),Z5074,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z5723 u103 103),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3458,Z7072,Z3458,Z3458⟩⟩,⟨⟨Z663,(R Z4512 u127 127),Z663,Z663⟩,⟨(R u4 Z1833 4),(R Z5191 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2699 120),Z5990,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3729,Z7343,Z3729,Z3729⟩⟩,⟨⟨(R u4 Z978 4),Z4682,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u120 Z2073 120),(R (R Z5372 u103 103) u127 127),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u120 Z2906 120) u128 128),Z6424,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z3980 u78 78),(R (R (R Z7652 u31 31) u88 88) u95 95),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4021 u78 78),(R (R Z7794 u31 31) u95 95),(R u65 Z24 65)⟩,⟨Z1044,(R Z4729 u127 127),Z1044,Z1044⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5415,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u121 Z2932 121),(R (R Z6594 u31 31) u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z225,Z4206,Z225,Z225⟩,⟨Z1312,(R Z4847 u78 78),Z1312,Z1312⟩,⟨Z2321,(R Z5565 u127 127),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6910,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4362 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1535,(R Z5104 u103 103),Z1535,Z1535⟩,⟨(R Z2505 u128 128),Z5796,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3543,(R (R Z7138 u31 31) u95 95),Z3543,Z3543⟩⟩,⟨⟨Z758,Z4590,Z758,Z758⟩,⟨(R u117 Z1905 117),(R Z5266 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z6174,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3791,Z7409,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4046 u78 78) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1097,(R Z4766 u78 78),Z1097,Z1097⟩,⟨Z2210,(R (R Z5453 u91 91) u127 127),Z2210,Z2210⟩,⟨(R u57 Z2950 57),Z6748,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4245,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1349,(R Z4880 u78 78),Z1349,Z1349⟩,⟨(R u110 (R Z2398 u78 78) 110),(R Z5660 u103 103),(R u110 (R Z2398 u78 78) 110),(R u110 (R Z2398 u78 78) 110)⟩,⟨(R u64 Z3276 64),(R (R Z6962 u31 31) u95 95),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4402,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),(R Z5141 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,(R Z5827 u127 127),Z2601,Z2601⟩,⟨Z3585,Z7205,Z3585,Z3585⟩⟩,⟨⟨Z873,Z4629,Z873,Z873⟩,⟨(R u110 Z1959 110),(R Z5315 u91 91),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2753,Z6284,Z2753,Z2753⟩,⟨Z3840,Z7468,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4153,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1135,(R Z4785 u78 78),Z1135,Z1135⟩,⟨Z2236,(R Z5500 u91 91),Z2236,Z2236⟩,⟨(R u57 Z3001 57),Z6788,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4289,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1444 u91 91),(R (R Z4902 u78 78) u127 127),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u15 Z2416 15),(R Z5692 u127 127),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3375,(R (R Z7007 u31 31) u95 95),Z3375,Z3375⟩⟩,⟨⟨Z645,Z4485,Z645,Z645⟩,⟨Z1799,Z5172,Z1799,Z1799⟩,⟨Z2660,(R Z5852 u127 127),Z2660,Z2660⟩,⟨Z3677,Z7296,Z3677,Z3677⟩⟩,⟨⟨Z935,Z4662,Z935,Z935⟩,⟨Z1998,(R Z5339 u127 127),Z1998,Z1998⟩,⟨Z2806,(R (R Z6368 u31 31) u95 95),Z2806,Z2806⟩,⟨Z3884,(R (R (R Z7569 u31 31) u88 88) u95 95),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4178,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,(R (R Z4810 u78 78) u91 91),Z1235,Z1235⟩,⟨Z2275,(R Z5535 u103 103),Z2275,Z2275⟩,⟨(R u64 Z3069 64),(R (R Z6848 u31 31) u95 95),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z436,(R Z4333 u91 91),Z436,Z436⟩,⟨Z1505,Z5080,Z1505,Z1505⟩,⟨(R u64 Z2462 64),(R Z5729 u103 103),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3467,Z7079,Z3467,Z3467⟩⟩,⟨⟨(R Z676 u46 46),(R Z4521 u103 103),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u4 Z1838 4),(R Z5207 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2705 120),Z6036,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3735,Z7355,Z3735,Z3735⟩⟩,⟨⟨(R u4 Z986 4),(R Z4689 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2095 57),Z5390,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z6456 u88 88),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨(R Z3987 u78 78),(R (R Z7697 u31 31) u95 95),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4026 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z4751 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2177 106),(R Z5422 u91 91),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2936 121),Z6678,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z250,Z4218,Z250,Z250⟩,⟨Z1317,(R (R Z4852 u78 78) u103 103),Z1317,Z1317⟩,⟨(R u110 Z2328 110),(R Z5571 u127 127),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6922,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4373,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1544,Z5109,Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5809,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,(R (R Z7143 u31 31) u95 95),Z3550,Z3550⟩⟩,⟨⟨(R Z784 u32 32),Z4598,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1919 u103 103),(R Z5291 u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2740 117),(R (R Z6198 u31 31) u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3799,(R (R (R Z7425 u31 31) u88 88) u95 95),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4125,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1107,(R Z4770 u78 78),Z1107,Z1107⟩,⟨Z2216,(R Z5478 u91 91),Z2216,Z2216⟩,⟨(R u121 Z2973 121),Z6761,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4250 u127 127),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1394,(R Z4884 u78 78),Z1394,Z1394⟩,⟨Z2404,Z5677,Z2404,Z2404⟩,⟨Z3325,Z6982,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z589 68),Z4413,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1713,(R Z5146 u103 103),Z1713,Z1713⟩,⟨Z2609,Z5835,Z2609,Z2609⟩,⟨Z3591,(R (R (R Z7229 u31 31) u88 88) u95 95),Z3591,Z3591⟩⟩,⟨⟨Z887,Z4642,Z887,Z887⟩,⟨(R u110 Z1965 110),(R Z5322 u91 91),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2761 53),Z6310,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3868,Z7491,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4158,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1155 u31 31),(R Z4791 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2240,(R (R Z5507 u91 91) u127 127),Z2240,Z2240⟩,⟨(R u57 Z3011 57),Z6796,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4294,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1471 u31 31),Z5059,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u15 Z2420 15),Z5699,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3415,Z7050,Z3415,Z3415⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4493,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1815,(R Z5177 u127 127),Z1815,Z1815⟩,⟨Z2666,(R Z5862 u127 127),Z2666,Z2666⟩,⟨Z3686,Z7302,Z3686,Z3686⟩⟩,⟨⟨(R Z964 u91 91),Z4666,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2030,Z5358,Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6392,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3906,(R (R Z7597 u31 31) u95 95),Z3906,Z3906⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4182,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),(R (R Z4815 u78 78) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2281 106),(R Z5540 u103 103),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3087,(R (R Z6854 u31 31) u95 95),Z3087,Z3087⟩⟩,⟨⟨(R Z464 u42 42),(R Z4338 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1509,Z5085,Z1509,Z1509⟩,⟨Z2472,(R Z5736 u103 103),Z2472,Z2472⟩,⟨Z3493,Z7096,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z707 15),(R Z4529 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1854 68),(R (R Z5221 u91 91) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2716,Z6044,Z2716,Z2716⟩,⟨Z3741,(R (R Z7362 u31 31) u95 95),Z3741,Z3741⟩⟩,⟨⟨(R u68 Z999 68),Z4701,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5395,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2917 57),(R Z6484 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7738 u31 31) u95 95),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4037 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z4756 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5426 u91 91),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u121 Z2941 121),(R (R Z6722 u31 31) u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4228,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1328,(R (R (R Z4858 u78 78) u103 103) u127 127),Z1328,Z1328⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5578,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u64 Z3171 64),Z6936,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4386,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z5114 u127 127),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2576,Z5817,Z2576,Z2576⟩,⟨Z3566,Z7173,Z3566,Z3566⟩⟩,⟨⟨Z811,Z4616,Z811,Z811⟩,⟨(R Z1945 u46 46),(R Z5297 u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),Z6222,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3808,Z7448,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4132 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1122,(R Z4776 u78 78),Z1122,Z1122⟩,⟨Z2222,(R Z5486 u91 91),Z2222,Z2222⟩,⟨(R u121 Z2977 121),Z6769,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1419 u32 32),(R Z4889 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2408 15),Z5681,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3339,Z6995,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z600 15),(R Z4418 u127 127),(R u15 Z600 15),(R u15 Z600 15)⟩,⟨(R u106 Z1743 106),Z5159,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,Z5840,Z2634,Z2634⟩,⟨Z3596,(R (R Z7257 u31 31) u95 95),Z3596,Z3596⟩⟩,⟨⟨Z903,(R Z4648 u127 127),Z903,Z903⟩,⟨(R u110 Z1970 110),Z5328,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6326,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3876,Z7512,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4164,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1178 u88 88),(R Z4796 u78 78),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R Z2264 u42 42),Z5524,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3015 57),(R Z6819 u88 88),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4305,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1481,Z5068,Z1481,Z1481⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5717 u103 103),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3451,(R (R Z7059 u31 31) u95 95),Z3451,Z3451⟩⟩,⟨⟨Z655,Z4505,Z655,Z655⟩,⟨(R u4 Z1825 4),Z5184,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2693 120),Z5958,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3721,Z7321,Z3721,Z3721⟩⟩,⟨⟨(R Z969 u91 91),Z4673,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2056 u56 56),(R Z5366 u103 103),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6412,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3966,(R (R Z7603 u31 31) u95 95),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4187 u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),(R Z4821 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2293,Z5553,Z2293,Z2293⟩,⟨Z3098,Z6891,Z3098,Z3098⟩⟩,⟨⟨(R Z487 u78 78),(R Z4345 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1519,(R Z5093 u91 91),Z1519,Z1519⟩,⟨(R u110 Z2482 110),(R Z5745 u103 103),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3527,(R (R (R Z7109 u31 31) u88 88) u95 95),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z714 15),(R Z4544 u103 103),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1862 68),Z5229,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z6076,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3778,(R (R Z7367 u31 31) u95 95),Z3778,Z3778⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4706 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2123 121),Z5401,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R (R Z6534 u31 31) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4001 u78 78),(R (R Z7769 u31 31) u95 95),(R Z4001 u78 78),(R Z4001 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28600 ok28600)
