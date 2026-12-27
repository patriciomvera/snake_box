import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36320 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260721) (lf 14765293604) (lf 90117)) (node (lf 3959808043) (lf 1008923973335646294) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 8855464071760653877294) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 124809335259198) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384601) (lf 3359079) (lf 108864402407486) (lf 1384601)) (node (lf 1369155862660448272) (lf 1144009971319816220) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8781650092016033906830) (lf 927843783860142138) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 7010510422517748121612) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 138547391594524) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 98967723868206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443482261) (lf 124809334849548) (lf 16443482261) (lf 16443482261)) (node (lf 8121131061) (lf 82473304375316) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025429) (lf 1135002772535476270) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685090993) (lf 126457662455886) (lf 12685090993) (lf 12685090993)) (node (lf 9150593986187843141784) (lf 1022407286104293408) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089087) (lf 14765178902) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1138823) (lf 3309887) (lf 999917875672842278) (lf 1138823)) (node (lf 12685025445) (lf 139646903238746) (lf 12685025445) (lf 12685025445)) (node (lf 42336231399437) (lf 8855274923874838855732) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 124809335472216) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3359091) (lf 114362497499206) (lf 13624369291)) (node (lf 3959857203) (lf 1026922976333217820) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 9298185946023162839116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911023) (lf 122060555780108) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638710399003) (lf 112162266251316) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511405016791359471638) (lf 15234875406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 90169885884436) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 112159246352438) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 16107044954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139653010940110) (lf 1022408385884373028) (lf 139653010940110) (lf 139653010940110)) (node (lf 3383707) (lf 999902481704517658) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3457357) (lf 14765391920) (lf 1220741)) (node (lf 1433647) (lf 1144039658604183652) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 9150666023434607001652) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958125) (lf 7674485122781442850828) (lf 1958125) (lf 1958125))) (node (node (lf 927820697673220230) (lf 3506557) (lf 1802344) (lf 927820697673220230)) (node (lf 33538661720085) (lf 1026933971449659420) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353737) (lf 1144046255204073562) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 6493974567954688507918) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797335) (lf 15033491552) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 15033172022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804116066455) (lf 124809334915092) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 107762072190996) (lf 2039929) (lf 2039929))) (node (node (lf 15369412773) (lf 918836587491065914) (lf 15369412773) (lf 15369412773)) (node (lf 47834057990211) (lf 136354877866086) (lf 47834057990211) (lf 47834057990211)) (node (lf 123709890961617) (lf 1022431475763118118) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178773) (lf 7674638256163890004000) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335889) (lf 3359067) (lf 7969849227131725791292) (lf 335889)) (node (lf 131403519221903) (lf 12080021532) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 1135024762163740726) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 5903651734897633214476) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715087) (lf 98964972404764) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 1026943867054456860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 9372081023002843512934) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 101164599672846) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 17046683653) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148527) (lf 138550948364346) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272279) (lf 124809469149206) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 999890386807996438) (lf 1040507) (lf 1040507))) (node (node (lf 3288670247) (lf 1035940073407561804) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1008901980485500974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1022425979412856888) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 120957017325600) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 792724800862027814) (lf 155655)) (node (lf 1532075) (lf 1080981567239487574) (lf 1532075) (lf 1532075)) (node (lf 5302231115) (lf 9150620984139798331438) (lf 5302231115) (lf 5302231115)) (node (lf 1071983720075411622) (lf 1022431477910601798) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1138699) (lf 3211625) (lf 14899724350) (lf 1138699)) (node (lf 11879702697) (lf 1008905279020367900) (lf 11879702697) (lf 11879702697)) (node (lf 62127843434569) (lf 1135009369000984634) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735143) (lf 6936804511016068513804) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 11678031918) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136297) (lf 113261375242286) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098999269854691476) (lf 15234859020) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980582645) (lf 990876590349172756) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477261) (lf 837768495663366196) (lf 33537319477261) (lf 33537319477261)) (node (lf 855787295642878112) (lf 139651802185806) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 12765696388194831515674) (lf 1022420480244023328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832075838) (lf 6936696432321592819738) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1335435) (lf 3195205) (lf 14899527718) (lf 1335435)) (node (lf 15906349233) (lf 1035951068658057312) (lf 15906349233) (lf 15906349233)) (node (lf 12249124496039062568972) (lf 9150512901047276126260) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528037642281) (lf 15235530972) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 3375481) (lf 14899789894) (lf 42333143965709)) (node (lf 12148170899) (lf 963882476215304220) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 8486529207877977800782) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 9396092940) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 13825515598) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 123157382692916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881991) (lf 1022401787740766228) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 7010555462912068419604) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013838499) (lf 8926216246) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 125359358771296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 1022425978070679588) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 990900780007997466) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3457359) (lf 990895284463042616) (lf 188423)) (node (lf 34637904994343) (lf 1117019159478976517) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 9372062981116543303732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 6051198665889813790732) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 1135020364117164060) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855378520966094717072) (lf 9150621013826612281444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958563) (lf 87970459942926) (lf 958563) (lf 958563))) (node (node (lf 3825410069) (lf 15435874311) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860061) (lf 16643981366) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076770979996205891734) (lf 15234924564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164312) (lf 14765162516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 56628540137507) (lf 1008908580038639674) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821732469624815622) (lf 138554572243056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764496) (lf 124805710676006) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293461) (lf 999900283083882528) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 990900782289698876) (lf 79791760605869320014184452)) (node (lf 131404458745999) (lf 13825064988) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606508239) (lf 1117019159478976566) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389501005) (lf 990876589812301836) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 112159112134684) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 1135030259721961500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564352149) (lf 1022398488668962828) (lf 14564352149) (lf 14564352149)) (node (lf 2023651) (lf 855762001505796110) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 810743599364210734) (lf 1269787) (lf 1269787)) (node (lf 1432179320012849198) (lf 13690945612) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123709622509769) (lf 1022408385213284378) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 7674674279463350894614) (lf 2089211) (lf 2089211))) (node (node (lf 3825541157) (lf 1144026464464650316) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 1144009971319881774) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 15235219512) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 7674593222366639472676) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 101166210285606) (lf 548875)) (node (lf 11745452171) (lf 1135024762768031830) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 9372062977818008420398) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 15235334214) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9597722763) (lf 3457387) (lf 936856481612562500) (lf 9597722763)) (node (lf 16174686377) (lf 102258474139676) (lf 16174686377) (lf 16174686377)) (node (lf 53331750395977) (lf 9371972912422530613306) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735087) (lf 7010609501709550452748) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161240211) (lf 12080701492) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 125356003328046) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1761367) (lf 1022413881966198798) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 6936696429023057936404) (lf 16980549861) (lf 16980549861))) (node (node (lf 1297054836503805968) (lf 1026919677798285319) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 104465954111648) (lf 126458199326806) (lf 104465954111648) (lf 104465954111648)) (node (lf 16980353229) (lf 1022431475360464928) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 7010510430214329516058) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597603) (lf 3342661) (lf 103365904662576) (lf 1597603)) (node (lf 15906152589) (lf 1035953267547095140) (lf 15906152589) (lf 15906152589)) (node (lf 112713566560397) (lf 9298167918430513791028) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 1859806) (lf 893003) (lf 893003))) (node (node (lf 13758472331) (lf 3473785) (lf 122060556337232) (lf 13758472331)) (node (lf 1482805) (lf 1035940071326973980) (lf 1482805) (lf 1482805)) (node (lf 132506252353743) (lf 8486529212276024311894) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 666610817155891214) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517546404981246148614) (lf 14362001415) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916399648923) (lf 136351522422836) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441649815) (lf 1022413882368851988) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 7969822183543728963604) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 126452763508790) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 138553498501216) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401054597152) (lf 124805576458276) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244301) (lf 118757591285786) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3359063) (lf 107764488110136) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 1135033558995271782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1116994970222805046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 7231790286609372577804) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 3539327) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995749) (lf 1080981565829988380) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 9372026978707803340900) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 990883187016384526) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 16107044871) (lf 5973155865) (lf 5973155865)) (node (lf 16980091067) (lf 113262180548666) (lf 16980091067) (lf 16980091067)) (node (lf 53332287348809) (lf 1022407285433204758) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641107641) (lf 990876590483390486) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88859811120682653817520134) (lf 1135009369605242938) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393151171) (lf 139654889193596) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013431976446263456) (lf 1022421580829409328) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227927) (lf 103364830920736) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646727) (lf 3408225) (lf 990910677894496316) (lf 1646727)) (node (lf 8781505959783715651726) (lf 15301640220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439694991) (lf 1144046255204073526) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974509) (lf 6936696424625011425292) (lf 1974509) (lf 1974509))) (node (node (lf 14027202705) (lf 123151744991239) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 1135032458745249820) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836805) (lf 1022407284762116108) (lf 14832836805) (lf 14832836805)) (node (lf 2056403) (lf 999913476015652878) (lf 2056403) (lf 2056403))) (node (node (lf 10403070090) (lf 927837189676056622) (lf 10403070090) (lf 10403070090)) (node (lf 140200551866543) (lf 131955086458956) (lf 140200551866543) (lf 140200551866543)) (node (lf 136903762043033) (lf 1022431474957811738) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050675347516) (lf 999902481436082198) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7046897705) (lf 1035941172919189582) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 9297996778346138517550) (lf 7047028805) (lf 7047028805)) (node (lf 1062975421309026468) (lf 1022435875286089788) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227943) (lf 7010591500505180471332) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 7674701309857208188966) (lf 1138821)) (node (lf 11879669901) (lf 125353386082394) (lf 11879669901) (lf 11879669901)) (node (lf 13893197963) (lf 1116991671687888948) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 124808529248336) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 3408241) (lf 122060556238916) (lf 10403045515)) (node (lf 16174686377) (lf 136347495350300) (lf 16174686377) (lf 16174686377)) (node (lf 62127843418129) (lf 9372062984415078187066) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194319) (lf 990900779068473356) (lf 16175194319) (lf 16175194319))) (node (node (lf 83417800140907063963435012) (lf 1105974) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622825) (lf 138550143057966) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 1022431474152505358) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443547829) (lf 87970862596116) (lf 16443547829) (lf 16443547829))) (node (node (lf 15100813465) (lf 1135006071070359604) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 124809469231136) (lf 140202833862863) (lf 140202833862863)) (node (lf 9408965512754617893054) (lf 990893083426488346) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3260743) (lf 108863462883376) (lf 172037)) (node (lf 1062946280492531852) (lf 1117018059967332357) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912724033677) (lf 9371972909123995729972) (lf 114912724033677) (lf 114912724033677)) (node (lf 811083) (lf 6124958620587021942796) (lf 811083) (lf 811083))) (node (node (lf 9961448974183116652550) (lf 3391869) (lf 14765719640) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 1144026463994478620) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 1035953265466703962) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 6125012664882062114830) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117657945956486) (lf 737287) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227824150620029098) (lf 13690830902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211661586583) (lf 1130511268542185492) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 990895282047123476) (lf 17114783975) (lf 17114783975))) (node (node (lf 10773348927599102173188) (lf 136348368306230) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 123710025212065) (lf 1022420480646676518) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211535) (lf 10335617050) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204807) (lf 3211609) (lf 122060556140600) (lf 204807)) (node (lf 97318524510351) (lf 1135043454465704056) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551622) (lf 1135020364117164086) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056363) (lf 5903633720499123699724) (lf 2056363) (lf 2056363))) (node (node (lf 3288604689) (lf 136348368306183) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447573) (lf 131948912263196) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586579) (lf 9298240003512342544486) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 990888684574605326) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 16912449541) (lf 14563877015) (lf 14563877015)) (node (lf 1548469) (lf 125356808634426) (lf 1548469) (lf 1548469)) (node (lf 66526963769417) (lf 1022425977131155478) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521802424) (lf 999887088273063958) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1035923583082487942) (lf 112159112249420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 9150395804158429397038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876195) (lf 15235153968) (lf 1876195) (lf 1876195)) (node (lf 3490077) (lf 936836690403262496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646725) (lf 3375461) (lf 120958896373820) (lf 1646725)) (node (lf 62125695688745) (lf 16912449564) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191291231262545068174) (lf 7896125300132025040954) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 990879888347234316) (lf 16980484301) (lf 16980484301))) (node (node (lf 5570207763) (lf 131950321729564) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 1117024657037197340) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564237461) (lf 1022421578413490188) (lf 14564237461) (lf 14564237461)) (node (lf 9224480056518695862450) (lf 14765113358) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236565) (lf 1026916381478387758) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341473) (lf 117661569302606) (lf 12819341473) (lf 12819341473)) (node (lf 16711885001) (lf 124809469181978) (lf 16711885001) (lf 16711885001)) (node (lf 1139548161054703836) (lf 108861718052886) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11879653541) (lf 1135020364721520718) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 1144009971320176686) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 124807187071036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 103365099356196) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 14899511332) (lf 155653)) (node (lf 3959775243) (lf 1026938371710943318) (lf 3959775243) (lf 3959775243)) (node (lf 14564335817) (lf 9150611976940543574062) (lf 14564335817) (lf 14564335817)) (node (lf 135805189808295) (lf 15235268670) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646745) (lf 3408231) (lf 114361960628286) (lf 1646745)) (node (lf 1450159) (lf 98959670804508) (lf 1450159) (lf 1450159)) (node (lf 1712209) (lf 9298086856935755857978) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 7010555458514021908492) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403094675) (lf 138547525812252) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 11677384750) (lf 1515577) (lf 1515577)) (node (lf 16443285653) (lf 138003474382860) (lf 16443285653) (lf 16443285653)) (node (lf 8389566565) (lf 5903651739295679725588) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 1135002772669693998) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685090977) (lf 131955220676686) (lf 12685090977) (lf 12685090977)) (node (lf 1558312547387064394) (lf 1022408385615937568) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1720444884832141422) (lf 14899396630) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1204359) (lf 3350935) (lf 118758396592166) (lf 1204359)) (node (lf 11879620749) (lf 1026943867054456837) (lf 11879620749) (lf 11879620749)) (node (lf 44535388872717) (lf 9150422829054728552500) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227497) (lf 124809469689944) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 999917877820325958) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 1080966172666970140) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461164236816) (lf 8855473095452583051340) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718415) (lf 120955675148300) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268876947) (lf 13690830853) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 113261777895476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12618104419007622332438) (lf 9530466318) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147479) (lf 6936723450620822208532) (lf 8121147479) (lf 8121147479))) (node (node (lf 2886000675) (lf 113258623778870) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 16643981402) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446862) (lf 1022413883442593828) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178761) (lf 846761399320805402) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3359055) (lf 14899609648) (lf 1351813)) (node (lf 26941189349415) (lf 1144039658738401380) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 9298239976024551850036) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 78074720927756) (lf 1941731) (lf 1941731))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 1818728) (lf 7600842263877932630150)) (node (lf 93091568025198314593337380) (lf 1035941170838618140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353681) (lf 1144050653250650202) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124760752) (lf 6789122473134578204686) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3825410071) (lf 15301910628) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 15301640246) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 138003474448404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 114359142055956) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8412526037914533249156) (lf 927843786745823290) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 138553901154406) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961569) (lf 1022435873809694758) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 96767761055776) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3391835) (lf 855787290273235004) (lf 598033)) (node (lf 105015105904783) (lf 442396) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609573945543) (lf 1144037459110920246) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194637) (lf 6789095450437302304780) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456911) (lf 98965106622492) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 1035951066443415580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9298276037806919712880) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 846754802251038734) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 17046741118) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 139650460008506) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564384969) (lf 124804636934166) (lf 14564384969) (lf 14564384969)) (node (lf 1007707) (lf 91269531746326) (lf 1007707) (lf 1007707))) (node (node (lf 3825541159) (lf 1080976069681348684) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1026916379263418414) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 1022431476971077688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 14765260832) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 96768163708966) (lf 548871)) (node (lf 1400971) (lf 1080981567373705302) (lf 1400971) (lf 1400971)) (node (lf 6107537483) (lf 9298194936729743179822) (lf 6107537483) (lf 6107537483)) (node (lf 1108012517094375590) (lf 1022435875957178438) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1006739467) (lf 3260777) (lf 12751536190) (lf 1006739467)) (node (lf 11879702673) (lf 1026919677798285340) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192783) (lf 1144016568389943354) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 990893082486964236) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 11678048302) (lf 12013723795) (lf 12013723795)) (node (lf 11511025036863824265240) (lf 117659421818926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1098997070428668052) (lf 16845471756) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712114405) (lf 693635713455046676) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537050976269) (lf 918833288956182580) (lf 33537050976269) (lf 33537050976269)) (node (lf 104466222612656) (lf 14362034262) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101305037) (lf 1022421579755667488) (lf 15101305037) (lf 15101305037)) (node (lf 140204310388959) (lf 7969714100451206758426) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597579) (lf 3227973) (lf 11140923430) (lf 1597579)) (node (lf 15906250893) (lf 1080987064797626464) (lf 15906250893) (lf 15906250893)) (node (lf 114912724082885) (lf 9298086853637220974644) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751456828358694338600) (lf 1859804) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 13288407110) (lf 9887580933094851559428)) (node (lf 12550824099) (lf 112156226453532) (lf 12550824099) (lf 12550824099)) (node (lf 114912858316945) (lf 9150611994532729618510) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 6124985643284297842702) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 13825531982) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 125356405981236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804653084887) (lf 1022405086275698708) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800631) (lf 96766955749396) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476983971) (lf 123154228576310) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 126458870415456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 193520556769360) (lf 1022431475628900388) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293449) (lf 108861986488346) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3490127) (lf 103366441533496) (lf 319495)) (node (lf 26941189316623) (lf 1117019160351539302) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 9372080995515052818484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 6789068428839538032652) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 3441023) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447603) (lf 117653784674332) (lf 103916265447603) (lf 103916265447603)) (node (lf 8855446076609906966672) (lf 9298194966416557129828) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958547) (lf 738668411193950222) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 15436144742) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810909) (lf 16912449590) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076798002144061472918) (lf 16845537300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 14899380244) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 56628540203047) (lf 1026922978548154426) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 139654083887216) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8302034753247350751392) (lf 15235072038) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326229) (lf 101165807632416) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187975) (lf 3539291) (lf 999907981544439868) (lf 1187975)) (node (lf 7010555477762724118670) (lf 14362001436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945487) (lf 1135033558256894006) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177957) (lf 693631315408535564) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 113258757996572) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796967) (lf 1035953265466703900) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832787653) (lf 1022399588180606988) (lf 14832787653) (lf 14832787653)) (node (lf 2023635) (lf 104463134605326) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 95666571755566) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 123158993305676) (lf 12819325103) (lf 12819325103)) (node (lf 136904298930391) (lf 1022418280818081818) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056379) (lf 101165136543766) (lf 2056379) (lf 2056379))) (node (node (lf 7046766629) (lf 1008919575154917454) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 837765194242801710) (lf 7047028807) (lf 7047028807)) (node (lf 130307497435301) (lf 1022421581634715708) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 7010609516003201613862) (lf 286739)) (node (lf 12550758563) (lf 1144031962022789206) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 9372080992216517935150) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498697) (lf 1022435876628267088) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403029131) (lf 3539307) (lf 114362363281476) (lf 10403029131)) (node (lf 1450129) (lf 125351036895260) (lf 1450129) (lf 1450129)) (node (lf 62127843418185) (lf 9298239979323086733370) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449731119) (lf 990895281510252556) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 442373) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 126455514972206) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587207) (lf 1022420479036063758) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072821) (lf 7010483405318030360596) (lf 2072821) (lf 2072821))) (node (node (lf 10625756950164750401552) (lf 1080962875541815348) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103366442483872) (lf 131955757547606) (lf 103366442483872) (lf 103366442483872)) (node (lf 138553499295948) (lf 1022435873407041568) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555360443678910) (lf 7010555466210603302938) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 990896383437815856) (lf 7158066364012550996100)) (node (lf 15906349197) (lf 1035953267681312868) (lf 15906349197) (lf 15906349197)) (node (lf 121509793849485) (lf 8486529193584326639668) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 2056414) (lf 892971) (lf 892971))) (node (node (lf 13758505101) (lf 3187075) (lf 14765654096) (lf 13758505101)) (node (lf 31339638579237) (lf 1080976068271767580) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573265) (lf 8855464093750886432854) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225344864161882050265136) (lf 81373390077966) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10256777044238889312262) (lf 14362402902) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916399583387) (lf 138550545711156) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804250415255) (lf 1022418280415428628) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114800375) (lf 999900282278576148) (lf 17114800375) (lf 17114800375))) (node (node (lf 10773132748219717271556) (lf 126452897726518) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369576645) (lf 139653010145376) (lf 15369576645) (lf 15369576645)) (node (lf 1585320401054597152) (lf 15235055652) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260685) (lf 120956614672410) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3424599) (lf 114361557975096) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 1144040758250029158) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 1135009369000722486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 990873291277369356) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 1105925) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995733) (lf 1117010363385823260) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107619411) (lf 9298276031209849946212) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 747675610448707598) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 16107233392) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 117660227125306) (lf 12685107381) (lf 12685107381)) (node (lf 66526963769431) (lf 1022408384944848918) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708437720) (lf 999883789738131478) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 783718705347707014) (lf 1144016568860000314) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127007486173379) (lf 810743594062610478) (lf 127007486173379) (lf 127007486173379)) (node (lf 1013430876934635680) (lf 1022431476434206768) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277079) (lf 104464342564896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3440993) (lf 999917877149237308) (lf 1187973)) (node (lf 8781505959783715618958) (lf 15435874332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491847) (lf 1135043453861691446) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484325) (lf 7010483400919983849484) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 125353251864604) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1080990361923141660) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482329) (lf 1022408384273760268) (lf 16443482329) (lf 16443482329)) (node (lf 1859795) (lf 114358739402766) (lf 1859795) (lf 1859795))) (node (node (lf 12483518610) (lf 963865986695086126) (lf 12483518610) (lf 12483518610)) (node (lf 139650796044462) (lf 136353133035596) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101272265) (lf 1022435873004388378) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065756220) (lf 103364159832086) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11342766245) (lf 1080977169192976462) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 9371783754641110941742) (lf 5973352521) (lf 5973352521)) (node (lf 1099004218327990436) (lf 124809335242812) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260711) (lf 828752498369429540) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 990896382766727206) (lf 1204357)) (node (lf 12684976293) (lf 126452763508826) (lf 12684976293) (lf 12684976293)) (node (lf 927853687049044106) (lf 1144013269854765108) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454243881) (lf 13959454800) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3441009) (lf 14765555780) (lf 11476787339)) (node (lf 16174686353) (lf 138546787041308) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192721) (lf 9372080998813587701818) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 114358605185036) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182728842672787832836) (lf 12482723845) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 139649654702126) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 1022435872199081998) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007221) (lf 7010501419716539875348) (lf 2007221) (lf 2007221))) (node (node (lf 15100813457) (lf 1144013269854748677) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 15033172058) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 124805308022816) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195139) (lf 101165404979226) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3293511) (lf 114361021104176) (lf 303109)) (node (lf 1062952877965000844) (lf 1117018060839911524) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306960662733) (lf 8855473082258443518004) (lf 130306960662733) (lf 130306960662733)) (node (lf 811051) (lf 6493893502061884063756) (lf 811051) (lf 811051))) (node (node (lf 9961593089371192508422) (lf 3416479) (lf 14899937368) (lf 9961593089371192508422)) (node (lf 33538930286613) (lf 963883575726948380) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353741) (lf 1117018059967332442) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124990160) (lf 7010456380421731205134) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 117657878806662) (lf 1106010) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227824150620029082) (lf 13825065014) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804653068487) (lf 1022425976996937748) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 846758100785922068) (lf 17114783959) (lf 17114783959))) (node (node (lf 12148056227) (lf 138547391594550) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 138553766936676) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025179345) (lf 1022424878693253158) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244303) (lf 6493992592248802672672) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335879) (lf 3227993) (lf 14765457464) (lf 335879)) (node (lf 105015240155303) (lf 1144050653720461432) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364581849158054887438) (lf 117653784674358) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1663147) (lf 990874390789013516) (lf 1663147) (lf 1663147))) (node (node (lf 5436088337) (lf 1105948) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 136347495645212) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 9372026979807314968678) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 792711606722494478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 16912523388) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 126456320278586) (lf 16980091061) (lf 16980091061)) (node (lf 12691792317210438467608) (lf 1022431474689376278) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905708208312) (lf 87970996813846) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1035923583015338118) (lf 1008918475643289676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 9297969756748374245422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892579) (lf 16845766704) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 114359947362336) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253521) (lf 3391845) (lf 14765490236) (lf 1253521)) (node (lf 62125695688721) (lf 17046683676) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781587041621250719886) (lf 9150503897146556252218) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2072813) (lf 87970325725196) (lf 2072813) (lf 2072813))) (node (node (lf 1812127763) (lf 136348368306204) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 1135039055815114780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449493) (lf 1022425976460066828) (lf 16443449493) (lf 16443449493)) (node (lf 2007157) (lf 14899331086) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 1035923580733145134) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308721) (lf 13825163342) (lf 12819308721) (lf 12819308721)) (node (lf 16711884953) (lf 124804905369626) (lf 16711884953) (lf 16711884953)) (node (lf 1139548161054703804) (lf 114359276273686) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12416524453) (lf 1144027563976278094) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 8855446057362144362542) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 15235252284) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178801) (lf 104464611000356) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 11006705700) (lf 548869)) (node (lf 1433771) (lf 1026938371845161046) (lf 1433771) (lf 1433771)) (node (lf 972891882211819716) (lf 9371972905825460846638) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1108016365720846534) (lf 1022425980218163268) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1646761) (lf 3424615) (lf 118760007204926) (lf 1646761)) (node (lf 11879702673) (lf 918833285130780700) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412365) (lf 9150548933142830039098) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 7674638245168773726220) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 139646903238684) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 102266258800686) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269854691524) (lf 124809469067276) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566517) (lf 6789095454835348815892) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888187405) (lf 1144009971790233646) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685025441) (lf 136353267253326) (lf 12685025441) (lf 12685025441)) (node (lf 1558312547387064346) (lf 1022413883174158368) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 14093884496544902529086) (lf 10067181590) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3547567) (lf 122060555993126) (lf 1335431)) (node (lf 15906250917) (lf 1026943869403299936) (lf 15906250917) (lf 15906250917)) (node (lf 12249124497688531386436) (lf 9371783757939645825076) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500738601) (lf 124809066119256) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 3424627) (lf 118760544075846) (lf 1155085)) (node (lf 12550840499) (lf 1144016568389681180) (lf 12550840499) (lf 12550840499)) (node (lf 114912858317001) (lf 9150621000632472748108) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718383) (lf 14765096972) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925139) (lf 13691297868) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665754) (lf 117659824472116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110882003) (lf 16845488142) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147447) (lf 7010510426915794632724) (lf 8121147447) (lf 8121147447))) (node (node (lf 11208532131) (lf 113258757996598) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 16912449626) (lf 55530505183301) (lf 55530505183301)) (node (lf 139652943757518) (lf 1022418281489170468) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211529) (lf 103364428267546) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3408207) (lf 11812012080) (lf 1613957)) (node (lf 34637904994347) (lf 1080990363332509798) (lf 34637904994347) (lf 34637904994347)) (node (lf 130305886822541) (lf 9372026952319524274228) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 5682263784414951669772) (lf 2056429) (lf 2056429))) (node (node (lf 927837190414786694) (lf 3359103) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93091568025198314593337364) (lf 1080977167783411740) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906966728) (lf 1144052852273938522) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132506990543024) (lf 6936696425724523053070) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5972893719) (lf 15301927012) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504349) (lf 15435874358) (lf 33539064504349) (lf 33539064504349)) (node (lf 8191327264458147414166) (lf 124809469132820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 118757188632596) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1368103) (lf 963872583764852794) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 139653412798566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890896033) (lf 124809335062566) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227925) (lf 6936804522011184791584) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335897) (lf 3440987) (lf 104466221613116) (lf 335897)) (node (lf 105015105872015) (lf 12482723868) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 1117018059967332406) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501029) (lf 6936669403027247153164) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 9060139036) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 1080987063388209180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832836819) (lf 9372081032898448162936) (lf 14832836819) (lf 14832836819)) (node (lf 2007219) (lf 103363622961166) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 17046683655) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 113263388508236) (lf 69823216705583) (lf 69823216705583)) (node (lf 16711885015) (lf 15234940950) (lf 16711885015) (lf 16711885015)) (node (lf 1007675) (lf 96767089967126) (lf 1007675) (lf 1007675))) (node (node (lf 7046766631) (lf 1117004866700378188) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 1116988373153005614) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280644) (lf 1022435875017654328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 14899478560) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3473719) (lf 6936804525309719674918) (lf 155659)) (node (lf 11745452195) (lf 1117010364258517078) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 9371981913024715604014) (lf 6107553867) (lf 6107553867)) (node (lf 9076870067985174806694) (lf 124809469542470) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3359083) (lf 108864805060676) (lf 1812045835)) (node (lf 16174686383) (lf 1080962874132037660) (lf 16174686383) (lf 16174686383)) (node (lf 53331750412305) (lf 9298167921729048674362) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 999900281741705228) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 12080021509) (lf 14161207443) (lf 14161207443)) (node (lf 94300641405253634983526424) (lf 11677679662) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1098999269451923604) (lf 1022398488803180558) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2040053) (lf 84672327663636) (lf 2040053) (lf 2040053))) (node (node (lf 10478020867438799912972) (lf 963869285229969460) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 104466222612640) (lf 123159664394326) (lf 104466222612640) (lf 104466222612640)) (node (lf 16980386013) (lf 1022424878290599968) (lf 16980386013) (lf 16980386013)) (node (lf 140204310257855) (lf 990879889286758426) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335443) (lf 3260741) (lf 828759095439196208) (lf 1335443)) (node (lf 12684927117) (lf 1135030260326170720) (lf 12684927117) (lf 12684927117)) (node (lf 114912724082829) (lf 9150548929844295155764) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 2056412) (lf 909421) (lf 909421))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 972891875701358672) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 1008918473160097820) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 9150621001731984375886) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 6936642382528994508814) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256632912558071889926) (lf 14362001413) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105016045559987) (lf 126455917625396) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610110881943) (lf 1022407285298987028) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 6936804515414115024916) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013854883) (lf 123154362794038) (lf 12013854883) (lf 12013854883)) (node (lf 13758931139) (lf 131956428636256) (lf 13758931139) (lf 13758931139)) (node (lf 193520556769312) (lf 124809335046180) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326217) (lf 114359544709146) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3244369) (lf 7674701319752812838968) (lf 581639)) (node (lf 34637904994319) (lf 1117019159478976519) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 102260621656118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056431) (lf 6936642381429482881036) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 3473791) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740197) (lf 1026938369496236060) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906933904) (lf 9371981942711529554020) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 90169483231246) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 16107044869) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 17046683702) (lf 12685107381) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 1022401787874983958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466033208) (lf 9932963860) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88858040197222780681601030) (lf 1080966174076698682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393167559) (lf 138555109113976) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013431976714764448) (lf 1022418282294476848) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162391) (lf 7010609512704666730528) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253511) (lf 3318163) (lf 108864268189756) (lf 1253511)) (node (lf 8781505959783715651750) (lf 737308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 1144040757645852726) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517101) (lf 84671790792716) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879587985) (lf 117656670355484) (lf 11879587985) (lf 11879587985)) (node (lf 31339772796951) (lf 1080989262411497500) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832787605) (lf 1022401787203895308) (lf 14832787605) (lf 14832787605)) (node (lf 2023603) (lf 107761669537806) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707979) (lf 837765197128482862) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325179) (lf 125358016593996) (lf 17114325179) (lf 17114325179)) (node (lf 123709622509721) (lf 1022420479841370138) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 7010609507207108591638) (lf 2072701) (lf 2072701))) (node (node (lf 3825606697) (lf 1026933971449659397) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 8264979110216524578862) (lf 5436416069) (lf 5436416069)) (node (lf 1099008066820260036) (lf 1022425979681292348) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162407) (lf 6789194542823244169252) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 999902482509824038) (lf 548883)) (node (lf 12550758539) (lf 123154228576346) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 837768490630168628) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498665) (lf 124809335406672) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 3285391) (lf 972885278631592004) (lf 11476770955)) (node (lf 1974449) (lf 126450682740764) (lf 1974449) (lf 1974449)) (node (lf 62128917192781) (lf 9372026955618059157562) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 103363488743436) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 1089590) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 131953073193006) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254343) (lf 1022425976594284558) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549813) (lf 7969714097152671875092) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297089471455625232) (lf 1116991672560844852) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 136353804124246) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 124809335013408) (lf 123710025162959) (lf 123710025162959)) (node (lf 1148555360443547838) (lf 96767358402586) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1089541) (lf 3211591) (lf 104465416306736) (lf 1089541)) (node (lf 846773498378748044) (lf 1080989263820882020) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 121510062301381) (lf 8855464075059188760628) (lf 121510062301381) (lf 121510062301381)) (node (lf 909387) (lf 1859688) (lf 909387) (lf 909387))) (node (node (lf 918813498284261508) (lf 3219847) (lf 14899871824) (lf 918813498284261508)) (node (lf 31339638579221) (lf 1117004865827602460) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595473) (lf 9298194958719975735382) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 6124994650483552600078) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83573018345606) (lf 737285) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911276699) (lf 139650057355316) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631495) (lf 1022420479438716948) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 101165002326036) (lf 16712130791) (lf 16712130791))) (node (node (lf 10773348921001831055364) (lf 131950321729590) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15369609413) (lf 126459138850916) (lf 15369609413) (lf 15369609413)) (node (lf 123710025212121) (lf 1022413883576811558) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326221) (lf 14765211674) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3490135) (lf 990910677626060856) (lf 1630343)) (node (lf 97318524510375) (lf 1135039056419192944) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 1144016568389681206) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 666609717644263436) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 9060139013) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 1135024762163740700) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151171) (lf 9372063007504822370404) (lf 5839151171) (lf 5839151171)) (node (lf 811091) (lf 91268994875406) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 16644087928) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021045) (lf 12482986042) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526426882121) (lf 1022418280549646358) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905708437688) (lf 693636812966674454) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8486285992611741450374) (lf 927853682350473292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 6862999539014284247086) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 124809469362224) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 107762877497376) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253509) (lf 3490145) (lf 118759872987196) (lf 1253509)) (node (lf 8781505959233624260750) (lf 16107044892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 1144050653250650166) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676941) (lf 7674566187574735667212) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 125353386082332) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 1117019159478976540) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832836757) (lf 1022418279878557708) (lf 14832836757) (lf 14832836757)) (node (lf 1859763) (lf 118756785979406) (lf 1859763) (lf 1859763))) (node (node (lf 12483518602) (lf 95666437832750) (lf 12483518602) (lf 12483518602)) (node (lf 12819341497) (lf 138552156323916) (lf 12819341497) (lf 12819341497)) (node (lf 16711950553) (lf 124809334964250) (lf 16711950553) (lf 16711950553)) (node (lf 1711436586065690684) (lf 7674701301061115166742) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11879653543) (lf 1080977169327194190) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 9150503890549486485550) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 138003474776124) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 101166076067876) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 104464745218086) (lf 1335429)) (node (lf 11476967565) (lf 131950321729626) (lf 11476967565) (lf 11476967565)) (node (lf 1679437) (lf 7600896326860307644468) (lf 1679437) (lf 1679437)) (node (lf 66527500754985) (lf 15235416144) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3457393) (lf 14899773508) (lf 13624270987)) (node (lf 1466419) (lf 139646432886812) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1144026463994593356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 990910674673270796) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836929063844724740) (lf 12483338298) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424494424216) (lf 12080037940) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12618104419557713788998) (lf 124809334865934) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 123156108083344) (lf 102263507337270) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624729795) (lf 15301640282) (lf 13624729795) (lf 13624729795)) (node (lf 123160269340878) (lf 15235022880) (lf 123160269340878) (lf 123160269340878)) (node (lf 3416479) (lf 7010609509406131847194) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3342663) (lf 118759067680816) (lf 565253)) (node (lf 1062952877562298508) (lf 1117018059967332359) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 121510062301325) (lf 9150620987438333214772) (lf 121510062301325) (lf 121510062301325)) (node (lf 614443) (lf 6936615359831718608908) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 3441021) (lf 14496366680) (lf 113811198713999)) (node (lf 31339638464533) (lf 113255738097692) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 1144039658134208602) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507124990128) (lf 84671925010446) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1253401) (lf 15033475168) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 14362001462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976533143) (lf 1022431474555158548) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 103364025614356) (lf 16577781975) (lf 16577781975))) (node (node (lf 12148088997) (lf 139646903238710) (lf 12148088997) (lf 12148088997)) (node (lf 56630151028807) (lf 139653278580836) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025179297) (lf 1022425978204897318) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260687) (lf 6936723457217891975200) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598023) (lf 3277145) (lf 14899675192) (lf 598023)) (node (lf 97318524477583) (lf 1144052852743716988) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758551566) (lf 1035945568885194806) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224444023323630321834) (lf 999881590043754508) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436219409) (lf 95666437472284) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 138546787336220) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 9298276032309361573990) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 96766553096206) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 16912449543) (lf 12416393365) (lf 12416393365)) (node (lf 2072765) (lf 131953878499386) (lf 2072765) (lf 2072765)) (node (lf 12691900403601495359512) (lf 1022435872735952918) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905573990584) (lf 6936723451720333836310) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1384489) (lf 1026932871938015237) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 9371756733043346669614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 1022420481854636088) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 118757993938976) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384593) (lf 3424613) (lf 14899707964) (lf 1384593)) (node (lf 1369121227842846736) (lf 1116988373152940060) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8781650092566125297806) (lf 9371864826031473524794) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941709) (lf 6936714439023520940044) (lf 1941709) (lf 1941709))) (node (node (lf 5570224147) (lf 136347495137287) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 1144046255204073500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482309) (lf 1022431474018287628) (lf 16443482309) (lf 16443482309)) (node (lf 8389599349) (lf 9530310670) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477275) (lf 1080959577006932014) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819308705) (lf 123159127523406) (lf 12819308705) (lf 12819308705)) (node (lf 136904298930377) (lf 15234973722) (lf 136904298930377) (lf 136904298930377)) (node (lf 1139548160517701820) (lf 118757322850326) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416589993) (lf 117656670388310) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 9371954891426951331886) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 16845865020) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 990899681167441956) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 990888686185218086) (lf 90119)) (node (lf 1400995) (lf 1035945571099918422) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 8855473078959908634670) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846502) (lf 15235317828) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7379454317793767374980) (lf 3457383) (lf 14765506622) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 98962086723612) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434573) (lf 9298122885732774887482) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 96766418878476) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 11677319173) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 112161863598126) (lf 66524279136309) (lf 66524279136309)) (node (lf 990910679371776148) (lf 124803965845516) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7852564533) (lf 6936669407425293664276) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477269) (lf 1144009971924451374) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416589985) (lf 138552290541646) (lf 12416589985) (lf 12416589985)) (node (lf 1558312547386998810) (lf 1022418281220735008) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1720444884832141374) (lf 6789122479731647971354) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1204363) (lf 3178821) (lf 14765309990) (lf 1204363)) (node (lf 12685025421) (lf 1035951068523839584) (lf 12685025421) (lf 12685025421)) (node (lf 12249124497688531386380) (lf 9150503893848021368884) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528037642313) (lf 15235481688) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42333143932939) (lf 3252619) (lf 14765572166) (lf 42333143932939)) (node (lf 12148170915) (lf 927853678659469340) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 1144027563506221134) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 14899314700) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147957909) (lf 13691314252) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550600218) (lf 12080332852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748167) (lf 1022399588717477908) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 91269397528596) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476967587) (lf 117656670355510) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 17046683738) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843297) (lf 1022420480512458788) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 104463939911706) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3440975) (lf 7010609525898806263864) (lf 122887)) (node (lf 26941189349391) (lf 1080990363466727526) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629901) (lf 9298276004821570879540) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 5903624713299868942348) (lf 1941707) (lf 1941707))) (node (node (lf 927837190347636870) (lf 3383707) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568007182266614972436) (lf 1117005965339246620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8265082710607389065360) (lf 8486529217773582450784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974965) (lf 7674566188674247294990) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 15436128358) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 16107044918) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002144061571222) (lf 124804502716436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 120956212019220) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 56628540153895) (lf 102263507599418) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 136355548954736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709622460577) (lf 124809469280294) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277077) (lf 7969822190140798730272) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3473755) (lf 107764756545596) (lf 598057)) (node (lf 131403384938639) (lf 13690830876) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 1144039658134208566) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 7969687071156861091852) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 102263641554972) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 1117015860944044060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564352197) (lf 1022395190134030348) (lf 14564352197) (lf 14564352197)) (node (lf 2056439) (lf 990896381156114446) (lf 2056439) (lf 2056439))) (node (node (lf 7969822190145161576596) (lf 17046757502) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672815) (lf 117661435084876) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564384921) (lf 1022405086678351898) (lf 14564384921) (lf 14564384921)) (node (lf 2072827) (lf 6936804516513626652694) (lf 2072827) (lf 2072827))) (node (node (lf 3288670245) (lf 1135019265209892940) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 1135002771930923054) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280612) (lf 124806918635576) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 10738270240) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3211577) (lf 7674674288259443916838) (lf 286731)) (node (lf 12550791339) (lf 1117010364392734806) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 9372026949020989390894) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243941) (lf 124807858159686) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 3391851) (lf 7969930296323065118788) (lf 1812062219)) (node (lf 1450153) (lf 1144013269854748700) (lf 1450153) (lf 1450153)) (node (lf 62127843434513) (lf 9371954898024021098554) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 101164465455116) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 12080685108) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 123156980039726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1098999269854576788) (lf 1022405085873045518) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712114357) (lf 6789122476433113088020) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 1026919680013271092) (lf 1318945) (lf 1318945)) (node (lf 104466222547104) (lf 125358687682646) (lf 104466222547104) (lf 104466222547104)) (node (lf 139103322218701) (lf 1022425977802244128) (lf 139103322218701) (lf 139103322218701)) (node (lf 140203773386943) (lf 87971265249306) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3293509) (lf 101166881374256) (lf 1597587)) (node (lf 15906349221) (lf 1144037459580928096) (lf 15906349221) (lf 15906349221)) (node (lf 121509793849541) (lf 1116991671688183860) (lf 121509793849541) (lf 121509793849541)) (node (lf 893027) (lf 15235530856) (lf 893027) (lf 893027))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 118761215164496) (lf 9887797105876965343236)) (node (lf 837768498751226002) (lf 1026932871938015260) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178595529) (lf 1117010363385856086) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 7010429358823966933006) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777027746147745798) (lf 14362386518) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559963) (lf 131953475846196) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415303) (lf 1022408384810631188) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 7010591491709087449108) (lf 7986798647) (lf 7986798647))) (node (node (lf 8338730055520019054755) (lf 125353251864630) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 136354475212896) (lf 13758963909) (lf 13758963909)) (node (lf 193520556703776) (lf 124809469263908) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195149) (lf 990910675612794906) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3342673) (lf 104465953177656) (lf 1171591)) (node (lf 34637770711055) (lf 1135033558861054054) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1008908577555300406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 7010429357724455305228) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 3506559) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740181) (lf 1035945568885194780) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609772716176) (lf 9298240002412830916708) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 7674593210272011567118) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 16107217008) (lf 5972959257) (lf 5972959257)) (node (lf 1548475) (lf 112162668904506) (lf 1548475) (lf 1548475)) (node (lf 1777753) (lf 1022405086409916438) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 5903651740395191353366) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88859811084653856798556166) (lf 1116994971095728186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 139654620758136) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714698912) (lf 1022420481317765168) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211543) (lf 990895282852429856) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384583) (lf 3375457) (lf 114361826410556) (lf 1384583)) (node (lf 8781442908838841073806) (lf 15033171996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439695047) (lf 1135039055815114806) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177933) (lf 6493974566855176880140) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027071633) (lf 117656804573212) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930791) (lf 1117018059967332380) (lf 34638441930791) (lf 34638441930791)) (node (lf 14161584277) (lf 1022405085738827788) (lf 14161584277) (lf 14161584277)) (node (lf 2056419) (lf 108861181181966) (lf 2056419) (lf 2056419))) (node (node (lf 102264984453258) (lf 918829990421299246) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325167) (lf 126457528238156) (lf 17114325167) (lf 17114325167)) (node (lf 136903762043081) (lf 1022425977399590938) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065756268) (lf 990895282181341206) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7046832169) (lf 1026933973664432206) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 9150422825756193669166) (lf 5973286981) (lf 5973286981)) (node (lf 1099008066820260004) (lf 1022431477239513148) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211559) (lf 96768029491236) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 103365233573926) (lf 77978150488493595035746308)) (node (lf 11879669925) (lf 125353251864666) (lf 11879669925) (lf 11879669925)) (node (lf 13893198019) (lf 1035926877187260468) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 124809469624400) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3375473) (lf 118760409858116) (lf 13624254603)) (node (lf 16174686353) (lf 131948911968284) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395921) (lf 9298276008120105762874) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114734831) (lf 104463000387596) (lf 17114734831) (lf 17114734831))) (node (node (lf 29139004497941) (lf 442375) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 136351119769646) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 936826794463068174) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 990879888884105236) (lf 2007269) (lf 2007269))) (node (node (lf 10625756950164750401552) (lf 1116991671687872519) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 138552827412566) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862871) (lf 138003474546720) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555359906676926) (lf 6936804518712649908250) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 106501) (lf 3227975) (lf 107763951239216) (lf 106501)) (node (lf 1062952877965000868) (lf 1080989263955099748) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 130306155323589) (lf 9150611980239078457396) (lf 130306155323589) (lf 130306155323589)) (node (lf 909355) (lf 5903597691702104670220) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 3375485) (lf 13959495760) (lf 1171471)) (node (lf 33538661834773) (lf 1135019264605519900) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085556937) (lf 9298239994716249522262) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 82472901722126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963853893275631750) (lf 1089626) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 12482723894) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631447) (lf 1022424877485293588) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 7010609506107596963860) (lf 16712130775) (lf 16712130775))) (node (node (lf 88255274414891845003001860) (lf 131950455947318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 131956697071716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212113) (lf 1022418281623388198) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162383) (lf 14899429402) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139271) (lf 3178841) (lf 118759604551736) (lf 139271)) (node (lf 105015240155307) (lf 1144046255673950320) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 963882476215304246) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 81373255860236) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 8926216199) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 1144031961552699420) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586627) (lf 9372081021903331885156) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 7674638246268285353998) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 16644104312) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 123157785346106) (lf 16980091067) (lf 16980091067)) (node (lf 66526426882073) (lf 1022420479572934678) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521802424) (lf 84672461881366) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1035920284480454790) (lf 963882479369502796) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023109831) (lf 8855247898978539700270) (lf 127008023109831) (lf 127008023109831)) (node (lf 843875) (lf 124806381764656) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 108862389141536) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384581) (lf 3514795) (lf 122060556173372) (lf 1384581)) (node (lf 1450033) (lf 16643981340) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 1144052852273938486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941733) (lf 7969714092754625363980) (lf 1941733) (lf 1941733))) (node (node (lf 1812111379) (lf 126452897726492) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1144040757645852700) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443449541) (lf 1022420478901846028) (lf 16443449541) (lf 16443449541)) (node (lf 1728691) (lf 122060555796494) (lf 1728691) (lf 1728691))) (node (node (lf 102264984453258) (lf 1008901982968873006) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819341489) (lf 139651667968076) (lf 12819341489) (lf 12819341489)) (node (lf 15101272217) (lf 138003474497562) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347516) (lf 104463671476246) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416524455) (lf 1117005966212005966) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 9298122879135705120814) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 124809469460540) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 7010609514903689986084) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 114360350015526) (lf 1597573)) (node (lf 12684976269) (lf 136348368306266) (lf 12684976269) (lf 12684976269)) (node (lf 44535388921925) (lf 8264979113515059462196) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642341) (lf 16846028880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3482023) (lf 13154189380) (lf 11476885643)) (node (lf 3691421747) (lf 1008908577555300380) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 8486529206778466173004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 118756651761676) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931263069331460) (lf 12482723847) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 102266661453876) (lf 1531963) (lf 1531963)) (node (lf 12618104419557713788950) (lf 9530269710) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523817079) (lf 990882087907393556) (lf 8523817079) (lf 8523817079))) (node (node (lf 1335331) (lf 112159112134710) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 15435874394) (lf 14161600707) (lf 14161600707)) (node (lf 139653010940118) (lf 16845635616) (lf 139653010940118) (lf 139653010940118)) (node (lf 3514795) (lf 990895282449776666) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3375437) (lf 122060556075056) (lf 1155205)) (node (lf 1062952877964951692) (lf 1135032459349426276) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 130306155323533) (lf 9371981916323250487348) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133264657432618) (lf 7010402336126691033100) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 3473789) (lf 1818844) (lf 783705509597364358)) (node (lf 64325255864341) (lf 1008919572671741980) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579089) (lf 1144040757645852762) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 6125039686479826386958) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1677910037) (lf 15033171975) (lf 1677910037) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 737334) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135804653068439) (lf 1022435872601735188) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371723990) (lf 104463537258516) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 15369314469) (lf 139647037456438) (lf 15369314469) (lf 15369314469)) (node (lf 56630687899719) (lf 131956831289446) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025113761) (lf 936839988602601510) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326223) (lf 91270202834976) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204817) (lf 3342681) (lf 12348883000) (lf 204817)) (node (lf 105015240155279) (lf 11677319196) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920480632667160590) (lf 1117010363385823286) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 82472767504396) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 95666571690012) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 139646433181724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728659) (lf 9372063008604333998182) (lf 1728659) (lf 1728659)) (node (lf 2056437) (lf 828740403741523982) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 16912539772) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 136351925076026) (lf 1564735) (lf 1564735)) (node (lf 12691900407449987383320) (lf 124809334931478) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1024123) (lf 7674593214670058078230) (lf 1024123) (lf 1024123))) (node (node (lf 2751782949) (lf 1026932874152804428) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 918829986595913774) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859747) (lf 1022421581366280248) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 122060555943968) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646737) (lf 3457381) (lf 12617318460) (lf 1646737)) (node (lf 11216124826914795094032) (lf 1135002771930857500) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781650092566125265038) (lf 7896134307331279798330) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 6936723446222775697420) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 136348502523932) (lf 3422773267) (lf 3422773267)) (node (lf 93696104703966975552176150) (lf 1144052852273938460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832672917) (lf 1022435872064864268) (lf 14832672917) (lf 14832672917)) (node (lf 8121131109) (lf 5903633724897170210836) (lf 8121131109) (lf 8121131109))) (node (node (lf 15944730714125) (lf 1116988374025961518) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819243169) (lf 125358150811726) (lf 12819243169) (lf 12819243169)) (node (lf 136904298930329) (lf 16845586458) (lf 136904298930329) (lf 136904298930329)) (node (lf 9335178535360133824700) (lf 122060555862038) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400875) (lf 1008923973201428566) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 8486529190285791756334) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 1022431477373730878) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244337) (lf 114360215797796) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p36320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc2af52398fbe065a91bc0f5025d48d60ac8134a27f06443d7d13f0f5d48ce1ee8480a46315fc917c4c3010d2f9e6298be718ed202e457880aa45b1c1c452c8af114a1b6a42dc8a710b51ede45987b6a457229c3ef5229910e206a913c36118ed489645a87aea447058c0768086a4430d8c5f3c36517cd487e326921d852a1af290dc18f0725486614a83929433286450b80868fcb1f943d24809a1a6202290bc55f0f5301a43d4885ca427484c3d3521590b6484e453884c94870e0435e47e7914e1f9a520ca411486021a908c0e5010d483e0b2808682eb0a341c8417382ea009c0b9520d85360a64043450f850e1a6c13845078a0e1b8c287520b873e0e642825209855a0aac209519f8ed21a948cf5207903e209443552058ed21ce434e8792a4071d941b191b6a2a71d9c8a951d3a3a61e4a429c8af10a5480684985e31ffd47fe84e85e3200547f60b281fd23f703c404350fb8eca05ac87d51f9904a207a8fbc28304d947d61418270a3e72034443c89f110d45663b2836322b147c61eb8604918b231440a87858ec21e143698322a3df43d445b50f18ed643c28f6c8bb10e147ae45b8843918e210a8aec5d722b947a639386890f05479e07180c0a3cb0f0c2fd518590ea46128f1c09902e143c687883388ef719b43bd51e1895211ea8efc4110891477626985828fc31f848edc7a900d1204e4368812a3b3134c28f51c38ac2470a8ebc68310c147563d08782a3a71bb419c51d18d061e0a8e7c69b0d812246448863ea39b1a5c3c851cb8e761e428adc3c321511e763ce88b890c7121c35a47a18ec6231446487a10f3a22dc431915b0c621dd28b9c763081619a48b951c98ed6083c1b5833ca38f083c32e51c5876a1122430c76310ea21848c251c389b6151a8e0c6e50dee14228cbc76b041e0dc435283390dda1e62430c8610f061e843639196a37f231c43051858ec6161c2c2863523091e263b08788a37b01fc041819ca3771a3c3c451b98d2e1e5a8dbc72b0f0d21d63af88c511921e843ce88b710c646da3cfc79f10e946de2c385850c621b2c3b751b5821204ea8bfc68322fd46ce81482f31f0546c62c990bea35f137426f80328a971dac39d836d0f2915162a586eb0a8946b634887610e560d9c3c251ab8832105c01951a9863a0e4a8d3c7610ede45948d2c7610e4e1a243c245ff8bae17fa8d1c5db0d3e0f5c39e860ca34310448bb519f86e21e4a8cec1f30bdd466e2ed85df03a922363d0888d0c7d1dde3bb863f116e231c44648698f3e21a28ccc577010d465e45b876ea32b19a48c9c761231e1dbc8c8c8b70f42218446290e4a31f103434787610d8e1b2c3c184cb0b05463645d8862a2eb198434191750f05104e20a84130065132e2658862a31700bc0b8518986ae19ec11b5187a2c2232a8c2c6d10f05460e2ee85df0065460639487829083227c420458f8b1e19e43be517f8e561e0a8bec6b122f722e445d8898a2f3432444b51778cfa44b28bac40b0ec245ce464879d10c623143d088b70ede1b2c2c151718d0645be3b08784a2db22dc3d088c50f0545ae0d681daa2d3083c13851678bb219dc8965165a29623128b1c6510c9a0d3c19c5161915e22128afc20104a1223e447863ea2bb0f0c2ff515b8ec6160c3658772a2b30a8c19151578c6618f435a824708b9455610082a306551e0e3b08782a2a716343898778a2a3160c213914f90c2231c41f514d90c2452e46388b68ff3227c3fc514983a61a840eb514780a6074c350910ca28b0c3c03488110f5322543d4514387320f6a174c04303e606940e142df85be1b94174425b80a607d412d81d2a2831f0c89fc8b50fb944f60698190820f041c08286f8a2770a9419c446587f6119426451398dda1bdc2a151378b7e1b0289ac5250a561be27ecc3f707e63f62899c5db0c021972898c1f503e608da897c46f073a0f62896c76b04121972895c69f0822197288fc053223d3eee0f781eb1f7544a602981f7010d449e0818128a24b07b41855123801e00040f481b2a243040c0ae8128a23f075c01883dca23b14ec29a86f8a2370fec23184cca2333f9c3568fdaa22f0dec7e151158bb61da439c86f8a227040c16d8128a22302d433e8236a21f0df41c390348fcb22d43f2510d83e6014c0d281d6a217096c884c05303ea0762883c011000e000403483c50f4620ce4598832a20b1da439990fca20712dc04351018f4222dc3bb50ff8ebe205440e87a10f3e22dc43485850b0e1b2c3188776a1fb1a941b78792a1f70ca436c8588a1f31d9c33987110ef543de18c831b010d18be3178777116e1e8440a88a1064618ec36d462f8c5e18cc36d8323114a22bc40c50f5918e2052879c51708b1437e86f85aa89971e7446444c5898a01fc26550f18dca1dea877c76b04120d3c19e50dd8ece1c4c86e48178ec2205c40e879d0f3e232443487830c6a161a876c7670cf61c4c1ae877aa1d70a9417350e98bb217b2873c7d1114e1eea872c7610d1e10343c186d10b05438e18b82e2a1c310043a950dfa19221ba86ec67b0ef5436e0e090d98bb20ed42fa50d78ed6082419f50d59192434e45d8816a1a30a8419150cf8ece1dea3bfc7670cf61dfa866c76110c2218c3d0879d116e23243b7862d0f05223e45d888ea1970a8c19450c9918e2312863c79f119d431620483c308b1) (ReplayFast.packedGroup 6 0x23463b491d2918f1a2c86248bb8bae431a45ac76b24c922ce0c38e64915f1d9486848ad809248da453c5d7249d22863389290913f19c4945489d8ec23e2244ac76323b9224e1b0915491231d848db488b82ba444a440c37d222d0c9e3b283268bcb17542f24119807204622fdc5d70bf506d601d81b4836f00ec0db41b3807606ca1d4c03d07510e9e01e83a6875700f41d540af806e02ba055c037015502b601b80ac82630124098412f809204ba099c049026504b6024812c823b00e408e40b9808e02e205dc0470175073e02581ce83a3012c0e841cd8096073208fc039023d06e601d81b8823700e408d487d8eca432a1e3c04d078d0f2602683c8878b01341e243cb809a0f2a3c3c7610f0d17f62eb85fc90f722ec43d46db918e1b6a43bc8c7110121464638850905b225441647f3912a1fca3f4c8950fd11ece44a87b2907322544454801912a20023dec8950f7920de44a88389057229c41547f1914e1fc23e8c8a70fa11f1645387c4904b229c41b4807904a201a42ac87710a91f6643b87d890db227c448485f913e2272427c8af115920164578804906322bc43e4823904620c241ec82310bd20a6411884e9043208c41e480390da20823fac86d10051fb643687f48fd721b43f54017916a005a3d6c8b510511eae45987ec8db7228436d463f912618fa034c7ad00d11e963d580688f471e94034479b8f4601a200bc79b002d207e40f882511a245ba8ddc76123750c8e3b2832286571d9419543258eca0c92194c76506511dbe3af876e8eeb1d7c3ba45878ec6161a2c1c7630b0516163b185848b131d8c2c445e78baa179a2f4c5d50bd14af602792bc852f19c414b523580a248d2944c769251149863b49260a3cf013c8f3525b8bb6496a951c66f25454a0e3379282a5ab081428751b98ed246e23bdc7670ef547363b491cca3971da48e5516b80a645aa8a3c1f3228d45260299148a33b17648ce514380aa450a8c4c209231146d602891b48b1f1d9c2c752d38d1e460289dc76b227544be02a912ea243010489051278082449a87ec76921f9074e02981d283ab014c0ea41d780a6075a0edc05303b50f7602a83dc87c301541f043db80aa0f6a1ecc05507b10f7e02a83de8f2b1da43ca47938ed21e4a3cbc7690f2d1e463b487908f331da43cc41d980a607621a0c76b068102d601f80b4835f177c0d743a18bba0e82094c0410251030e02780c2818f013c063460d8bb6183209bc051026d04ee028813a8273014409c40c5809e031205fc04f017d030602780c0826b014409a45ef8bb217ba2f9c5d90be5182e2ed860a8c13176c30446078bb6181a302c5db0c09070e02181c2876f01141db43398ed60ce219dc76b06750cf63b5833c867f1dac19f45f18bb217c22fac5d90be91df63b3877c8ef31d9c3bc52c1809e4b02644c75f191133163af8cc4a54f010c95352d18cd64952938c67124e1466e029919aa59f0db40b9524b81ba492a966c7330e1a1d523d3cb1503962efa140c0690f4e229c3ff8280a4970f9c92552cb817e026c04ec09d0cb93d3e2a98f7c9dff411481e8747205d396672c8eff02fe3d3a964c6f902264b0a963c4e109c600ca962cfd120de16a483a52c38caa4b0a91dc14b007a48ea961c6530146460a863c6890bf9212e863884aa583039423092bca57f1b843748752a57b027406052bb809e014c1374c898ec61d9464452b98e161d4a662c7630ec2331295bc7370d3247c62ed91f0873f0e7c95ac0550a894ace2ef8655038608e2958c70d0af61d5a14bc297253d4386775824b203917b638590e10bd94abe7ca817b1d0d4ab679a81791f354aae39b870d0aca1d5a919c02b083248ca1cfc7370a8a151c1cf83daa4a3136c285475d8e1a49423adc75b0dba1d72921c57d24854aa60bc81851cd14a9e037802503854a96010802302e14a8e34c84a90d814a8638685790ea54a7e34c84b50d814a7634c84af0d754a6e18b82de902b1d7c40a529982d6288294bd1e910f3432443c529586ca0d844de51ed8bae1a3439792948b6716cc45cd1ed1171497e14a925ea52b072c2fe5293807e010c1a19291852a08fa462c75f11894a16020804525094a3e381928d8cca1dc63af8770a5170a541048238a5131ccc930519f8e66467a943cff91e7a0af482552858aea141a941c03f008a12ec229528182fe359a93fc04100861c3c875527d8d3212c423f47738ebe1dca868c20121a149ee13b8250a4f33c6493bce7b02fe3e3a8a5c69909621b02880c6950d793e262698584918b1dc48a588c49093227c4244e719cca39c40bf8f889ccb05e40c28e64902b440440a45278a4e1be293ac2af0df149ce3b2820106c20c8a938c03f00860a1c1028238a4df0c5c936c35905bd49ae32886c0a4d31fe440d526783be3722932c25904be0d02931c69909621aea930c6970f25497e01f80430d7a194411c525d852a08e292dc6950c0d496639b856b0ea5495e34d828d0d7949562ec9254910b22144578846a4ab1c2c2f652538aca150a43fc89f10fd49462ba850aa49f1a242fd524d914e1e9c034524b8942484e90980688fcb01a43f281b2a49321f445788bca48f055c043524590ae1f3645987cca48715fc0435241910e219a451c8bb11461b6a915d22b0fa148ee91d811b247f21643e1c8b50f8548f63fe8280a477)) (q (ReplayFast.packedGroup 6 0x4d3e0b98fb6873f4aac2b2934f073d458e1b687950f2e1bb48b1539d8e661e5287fc09100653316352939c8f4f0db41a687970ca244ea17fcbc917421e9c9f58cc505fe16d45a38bcb0e562e4c53a84d321fe2cbc9ba93f3178d43fe14f870506964fb42c186310c7243fc9ac53f3862e1d6a9e9c36b27a54fae9f58ba0a7e30dac141838ea7df1cdc9f453598e0a4d629f5cbc905fe16543d38bcb170646549f553ed90d223043b8866927d7162c5b8534d89b615223d3c2ff0b2e16645e487a7174121f639993e88f4f2d1c5c98b8314ea134c206858310ce21ac4348849110e47e446087a716ba05ac1a493c910fa2c5431991050ee21bf45e347a797261cc41b69205177e1a2c1e1845f0bfe02dc0e2934d0f4d4c76334931ca7d31c3c18b8756888319449bd42ff85fe167c22085a0a7cf43348c24441968e2f2c3958ba11792136c4a9894f0b2629d49f48b5d0ed6435c9f3835f06ce2f1c58a86fd26ea083c9e986a7219a4f5436c8b2f230a22f4183834b02d22014427874d058a0d042a7811508814fa6395816b06c64f629f3cb4717961cac2b2873709b6254c4a7876b21ae0d7c1b38b15041e4f4c3538b2f06961c148ea90cd0d1246145df816907ae0d042a482ad08824f960a98134a1af1cac9ec889102d21e841a1834b21ae2cba9f1c1c10bdd4f868c391eca7bf1cf430351f38e5e072c8f691f305f54f762eb872f11494f6e152833aa7b321d43c353d78c7a161a9ead3c127122cba904c2150679110637286f52412142c220865ca1b71c5c86d53d3841e4dea9e0c34b22ef1c143b950ff8db622da17fcb4727a64f045e38bc90dfa2e842c98a7505fe2d740b5834921fe1dcc43e88b70c7a46fc2c342ffa2ee1cec17f90fd162945de2ce84110d461e4c374917685ff48145df81cb0d1a1bf439784db0e761e4c328937b165e0a7c183834b0ee622fc45e88871016213c2ff82ff0e9a0ee4095854f0a914f4e5e48ba1168e0db41b78b5d162a4f469e48a748fc31f840c853c98ebe05ac1a493c8a2ab175c3979154a79f1bf497d50e38e1e438a9e6c65b04754f2e87f83249927056409c4c219842310c1a28c9298430d2c1a48c20a79343fc44953c7882216729e2c1f703b14f0e03e808103394f06399870d0f261a8c2ce93bf8aca1d4a9dec6410c9223429ddc6dd0dca1e4c9dcc65106714ede352820f11a14ed60b093b3833a01f418e53b180fe0eda9d7c5090a0e4eb638b83b6a757136c28453a9a29a161a9d3c3ad0a094e9603d84cea7470a9417153a1865e05ca117c22f0cb94e7e0aa8134a73b0dbc3cc539b8f861e8a9ccc1c10be54e5e1b69388a72b1a9c32e539384120ce2909c2a50df1127e909849ea72321a44678786a6eb1c7c9ba538f91924e363ce876ea7171994381876ea71308249bd538784264e1610a91aea70706ec11b53818e7a0f5c26d85610a85467639a919ca6ff0f5c23b537d8e0a4dca9bdc34d22754de639c869d0f214cae1b5932aa6ef134c39493758dfa4dce86685830c6218d48b6876ea6e30c5c3aa536f8c5a1e0a9b6d0c90b0618d43c1536b80520aba9b4c3b90c094d964348584a33b181430586410d4246749b281d2a6cf45943b85365834a17ba9b1c39907b14b8697d848525c223029b0c69d0e720ff4302535f8d3a1ce4302535d89b614129adc1350a914cbe99788c8a6b30d2c3b85357874e208c0345355a1f611ea9a9ce650e924d4643b88a8a69f1cdc95043b18cea0ec4874534d8d4a083c13a534b86060b8298ac67326294d2604c80bea68f1c342bc8756a68b1e74455477788121dda9a1c58b0b914d06084933f82ae04d21cfc737073e055c09a84e3005e0f6a99ec1350a8d4cee0cd90f6a6731bfc308874aa1af0a9486b53378cf64bf299ac5750ea54cce2ba93318e1a1d4a106c27104e608340eb532fa31a160a3fac7f50f494cb60ae8128a657083c19c5329a63a161a063c099018d492e33a924aa64f17641da850b264b041c09453239fce3f743a38fcaa6431e943fa827ea36f46dc861531f8b16174a98ed14d0ee14c6e09893198f9a1e6a98bc71721d14c5638890e8a627081432e53118b160ed426d85610e2e14128e2c4a7082219d42c591c4a61f19d48e251e78132479a986c09901814c2e35293098e661e42983c5750eb54c161458289010d4c0e35291caa6030dbc97fc6a50f2d4bf61ae90cea5f719a43b7524f8cea493a97cc73b21f94b9e33c871325cd231e24288c6a5df080497752f786a243e297ac6fd25e719a496f92f1a29a1dba977c3490ee24bb68f78326a5d7039406252e98d46472a973c5910ef14b96077819ca5c714a42c051538cf6454a970c79f0b554b7e26992dd8816160a96dc6a30b321e423bbc75f04020d243bb52d9890a42ca8a2c1ed22894b5e2068582a3a70a4c8e952cb821604d2959c3db252300bc09a528b821204d2932c40b0b0d493e38b924b876a43a2271c5450a86138c09a52378aa61d22919c201065548c639991e58d461e42423c84710a614728eec0e3018911e63278478a3a70a3c04351b7a0ba1d1c85d515787320f728aac8a510ca16128a8c88f1105445e026924aa2271a4c8ab51118ec64542317c75f0c5d43ee02792caa1a3176495950cb804248ca863c4c12461431620590fa9f1300fc88845ed8bb217b2732c72d23c9) (q (ReplayFast.packedGroup 6 0x4da300c6030ea509560258ed5009a3bbc6928d210b4e16a47798efb07f6118ca36853d225e0f7c01780310c0204dc040807b03a6446c263866f0d7a0954aac556782a6055c75982bd1dc151562699454aacb0aac1098338aac719f411e556182be449aa71c6ff29c5545e3999516aabf03bc078838eaabb03a4078844caab703849a455598d721adc32e555789a61622aaac36d2371554e36183870eb5554687b875aaa9f1cac8b753ef8aca4fbaaa6c02d0385552e1a89542aa931994308934aaa8f176c39e9410aa8b142c2218508a8131a5ca8b43558cda0d54a04541189b65042aa1c66d280d4dce39484d326e54c7698e92deaa834d9c3c1553f89a654d2878c20921e11b1690686c38d8a1904361553d8cde12ec35d4e658bae3992a9dc36d24c254e6376940aaa6f45342c455358ede453496b55338e46154ca98c76f2a5f4d143a4552d8e761e52a95c3b9090611da9a9c6850bae185c9a9552982ae04e2a93c877116d549645f885f0d5d548e26290b4aa430db49ce551f87ae1cf42a15239a49a48e2a8ec6770475546e30f8748aa330ae42f3512b8bb644aaa8bc36d0f25436638b90d8aa2b035413e80ab244a1ff2a70d4e10e91544e3a493510bf554461ae94f2aa1f45bc31b8322aa1b1d2ca85c84f1135542639e8604aa0f1a5435d55058d2e472aa81c59726f154062cc9378a9ff166491854fd853e1b6aa7dc3c325a623344248458a9f34b5c43488c10ee953de3418663092a1abaa7ac3b525a153ce389877ea9e308dc11e829301694e1637b94b9270a0cfa8efc4a723bd436e33e90daa6972334465887f109e179c3a581b1269553be37682e0a9db19843ba54dba9b62332a75c1c10cee08daa74c87b1131515ea2b88caa9cf187c2f394e10e95539626d8580a9c7187c2f254e190f622aaa6fc3490ee9537630785e4a9b7217c35854d98cc21dbaa6bc705068e1dc28bcd1790f05535633094d38e0a1dbaa68c67d08914f8e33b93e2a99f45e435754cd898a133c0728480a99703bc2e3819c83670af40d954c982ae1d443a794c7826e0436086810b0df1531604880df016a518405f94c388221a9c98954c1802a003422b80bb078a52fe41087bea97b03d408e44538c82193c226444b88a6191c22554bb888e10cc32e54b98556084c19f54b787ca0e5c08d9491074d073e2fc81cea96b19dc2f754b382ae07dc18e54b18f56073412080bea95f034c01b804901ea1e8c3e194ad830a046aa55c0f702f2046aa54c8210fad11fe1cb83a688f311e423f54a78d3a1e62a52c5a921751ed61d388230f69528e0408580a94303c4267549f80f61602a4ec43d099d526e07584cca93352142675497825a004c0e654958dba1bac28454938c82193c22753138cfa4c4aa48c8230f95523e0b18580a91b1ab4861548b810a01f426643a98c1e0ea291ac109246945f6330917ca9130fac92654878c8e196c11b5485885a10fc32e548383d200ec024814323b552062c0870d0e6a1be2273c4e709ee1be2a3fc10f01260cc40bb547d821e1be2a3dc0f5023551e60d481c2a8ef0b5409441f383e6074aa3ac11928e7003405554718a6204daa37c0f702fe046aa36c4630a7a0f62a35c093016951a604f8170a8cf1eac3f147eb8fd61f223dcc08b017602b491287b8a8cb0464a19812ea8c71cec3c954618122037c0604785a19243d43c2545fa2de435686a8322a8bb025407580b4a8b707e40e1517da2fa1dbaa2cc141289a03ec3dd87d1025d34e601c803d1a71515e427874aa8ab1c8c2a9851ca8a71c6c8d7850aa8a31b6c454544f819e03347e0544d811e02eaa25c0db01a23b02a24c7d10259511e1f98e18a2af0fe48ab5445909e232aa21c1a1036551060b592eea87f07b4140470f8ed60a94387833f0caa1be2a1ec209067950ee1a8933704121b9419f543982aa04e2a1bc0e1018950d608c94338f861f3aa18c09302e150be348916ea85b2014162542b853e4f72a14c6fd0ee5509e19d833d0dda19443c954258f661f1a214c40b085150868ed9420a8471c7c3c353b786e24edaa10c85d0ab9507e3948786a83b19a43ba541b821204daa0cc6d10c6a160aa0bc8cf11821e243c3862d282b1b1c3b754138e3e4552a08c71b0df10bfe87682fea3e31a7c39e91f0a81f0d4486e540d868e22baa05c34f2725502638a90cea80f1c4c86753bd86da0d449dd93bd219d501639088a4a80703b40ce54018e2a0d6c86753d7a7ae0ca29ffc20504754ff61028270a66b1ccc99a53fb8d4a0dc43cc53f983820b9a9fbc79d0ee14fd6206869308bd4f5619886f885ff0bfc5e453cb8996161a9bed1ab0cb90bfe17f8ba0a2ab1dbc8b2878685ff2d1c8aa82ff16ba0a8c1b19375a19a29d286bc28306e543361a4816b27950bfe5a3915514ea433417f8bc6a19b1cac37e937521ae4334269835f06ce46145c993d5162a05a445b820f21920d043c190e523d21bb433f8b8323e22efa17fca7505fe45543b58b470e56435c7188367162a4f4c597937d09a62e4c965c5650e1a136c39b92ab0a8e1be418d92caa7db45cc3c353d18ad64fba8aac2ff168e2f2c9808b1522aa4f445ae5155a6f22efc3af836d0f4e1e543cb8b2f0dda1cec328829f0e0a2e4c1a084d302d245529dcc7950f2e1bb49dc537f88221a7c9bf519d8e1646729f5c6390b05) (ReplayFast.packedGroup 6 0x34056563582521c340835633809a0e5c9ab42cd859a070ab18c2d9265952ae0a394aaac5f0b648904095812a025c32e56238a5a588a004c039032e1f743ef87c3249a002408d4ec381b60344761562d849e02e2b15c7df032158a622b80baac4f092c05c55d980725762578c03902960fccaec4aa195422a2c1a38af0ac4b1634a79562382b2506ab10c4db0a99587e01f80e7010d1186230846d0cb920d61f28397078a0e9c3d68834ac3b1a8c3cc55d588f2104423b94930d4e5752b0dc6fd0ee14ba62cd92e8a4c719ac931425984b2098432e56198a2e04bab0bc0f7057a0462b0ac5b90339584e3d287ed90260c2a0e8c7ed03a1584608d923f0ab5583e23892bcac1b11d41ec41b783be06840db560b83f617bab04c4752619581e26d85650e1a142ab02d4330235580e41b91db000a0f12a64c0d92991580626684c70cde1142affc1932282046aafec3f908ea4d8aafdc25d03aa00a406155f9807a0fbc8ed4e45811e02e2459c8b31c8a05f472655f794ca0d9452f55f58e2a1c440e155f38cf61b8497e55d3aba606240be8cecabe3070c11b55ef8a2e358aaf6c099230551660669458abd735cc2d48d70932356e44c855e58caa5792af4cda71b4a37741608d32abcf033468c55e5847a572411d55e38d5a3642af0c6f30dc20e8c28555df8576052408c55dd827e56f607a812ca4cf17642ed8c33186e185c61a4db1ab7a499c6d854438582510aaedc14f028e34faaecd1db0f8e046aaebc0df2bab024405f55d39ada05ec67b55d19bba062467a55cf808600fc11e55c38caa1bd42ec85df0dc208ec11b89972b8557368ed874710220c42ae5c0d30157023405555c98bb2177ca2d55c781ba033c68c55c58b220edaae1c2e3038531066208c3c9b4f369c69a82b91a59369e15d82bd1b4d570607280912b7f10f405a55bd83d607946d047e583421f92addd5bb030e05f469455bb9a6a05e46b64ae781a6036c67e4ae195c22b9aa3ac7c328e934de01c803d1a6d56b6ad68cf7030a34d2ad6c1872b5956e6010806b016956de11b95b585b62b8aad9c6e1219d56c670c85a91c4956be04880c2a26344c40eb55ad831233a26ebd50b0d6136d66da8dd703c237226dac1ef03ca36d2ac1c3fd2b0556ae70b85a91c4556a669f85a91a79569e6c881791ae1349e69d85171a4d566e069808d2b3556964208426ab4738d4abac5d90bb655d2ac6c5c50ef1491609792450ab555d6aba958d2b43185c30f8aea9883183c620559f986a184461d454182a61502acec7b70171566e05587af032556663ed87cd02592b8e2ec85df222d2b862ec85db15c618445705597804e02d26c6c5e31b1956560a0812eab2702d40138128ab231ba437985db0bba15242a3846307b5563e71a8e270e8e37a2ac6c5d90bb6562e579861115d956262359460ab0f05acac2c4d30b09560e2ed85dd0a520f72ac0d2250155238647088e3010d55fe46e88df010d55f67138e1d0b523672abdc4352af30ffc1db557785e6353a4cbc041132d55d62ec85db15f32bbc57c860f15e955b61ff80eb0872133a680cd951a0206140bd8d412ac235d2ab3c1d704d95276075949ca9934934ab654718fea09f29f1c2e904d9447e07584c6a22f07ec0e14d619c1a388c28b8d609a4b115c88b4997820626460499182907334240c28d488f5321ac8fc83248c0710342c3460181e2133229cc6830e3e45ba12ac71927c5016602480591d6d01763d4855a80b71904324827080b33494690804d00963bbc76a85390c06264402c87530eaa14c4a6440599a4234940258ed5009a3bbc29c86031322043402c94711de901664cb85e100b2012c76a94b31dc23484692804d1dde14e43018991021a3bf42fb805d00b61d1c315883910ba180412a8136932f01640258ed529663b846908d25009a3bbc29c86031322043477e82e91d9a447c77a8747132e559cab9c2bd2adf04a4759511f80963b546908d25009a3bbc29c860313220434a384991809a3bbc0258ed50a723bf430180591a4a3484372870d0e2e52cc1748ee11d9a55bc77a84e709f63bb44c88eb291b319dc874453980963b540268eef1a4a348446c81d7005a06b4ab98539223e04daab9c04d1dde012c76a88d903ae00b4a388ef5221a3b3402c870d29663b8477e956f8e2e1c34ab987471dda265c28182bd1d6551c60ac947091b3012c76a910d1d9a013477780850102236477a853107ba00bc09b48d980963b540fb8ee11dfa020402c854f0e8e1d6c4cb82bd1d661506080812880b30134777956f00b215040ab81591dc23bd43a38efc80b30ac400480590a82049c12a8eb310b21f0c08e45418a821c6c0258ed5009a3bbc6928d2111b1095602c805d02aa05647648ef504aa157a300c04d1dde016402e85110a62157477a45418a82013477783fd07f2020c38d850b09b6137c09b454181061c6c0268eef1a4a348408085411dc20b3c3004541809a3bbc1fe8085010601fc38d8540aae71d1c2f18a3caae320b442e4991857a178c4c848d9826e00bc086860307b915060258ed5009a3bbc6928d210a82075c01681ad0c0314e409b45419dea012c76a804d1dde01446928d210c06180477e810d0e8e04dc46c83cf010d14e629c85410df155be29e8efaaadb1f7c0ca511f8106020488f556b83ee075aab4c10102a6)))) (q (q (ReplayFast.packedGroup 6 0x1a14ba5574f812605daba6c65f0c3e1aba401c8030fa95d2e24386aea9d3538ca7486aeae9307dc13557478b1218e4452574582d62e9aba1c72d114904ae095854c9baf197c30f8dd72dfd5d063fc973b04a106ee15381baae7f1a7439c860699b31a8c66c41bb840e06ea66cc41119b15cf6021803f04695cee0e286069943198c32f8ca0a7f3129c7c9c411089d1c6638c93f89e531cf492d4e839e523e4c0bf8e829e733ce474981851f9d5ce60c58fce87370e6c20d4f8783023e1ab9bc209054a0d4c19f5735881a1622431c68510c55cce0e5935099c7185c3584cd9894e11f2667cce3199e184466c4cdd8c3e3372b98cbc31696072c58c572f8862111432e54e78cbe539ab96c40b0b115cae04a80b4a9e353c4049823cae5353a435857278c82193c22457258746538ab91c7350c0d462e015918a87ab01541ea8032ae4307dc0ea50a38786428ab8fc60f19c121de43b8896a6ab194432a865b26a95c7630b8cccae3708ecb25826aae330aacb7e8340a6a31c8434086170bfa4d443a557178cee08842f7463f881618fc43691f910ce4312997d18109a64cba38ac715266d5c5614a97138ce21b02406c2010546072c17d82510ff22032a77c6dd29dd4e0e1039382ae2354a409c815305c55c3e2cb9302ae1b199438185e6a753102c9d4938a837706ec0d75103897a440ab85c6712e13082411b5707adfa52e2a6dc6830cbe14e430f94daae0b1ccc3c957038c2247b2b80c2050ce21972b7fc7070c3e5bcaa2dc67d2ac6516c11d56fd805200b40b8532988164ca2b7dc6410dba1e4aa86d50d0d6143c633d90f0adf3187c1b396f3288a14e29b3d36722dd48be260922eadef535c8f7940cadeb183c8f656f3860e1c943a556d387d25b4a004c147001152660759498a903176ca4053278e2e4c9a9c7c661271d5bae33096eaabff051caff523f829648fab19c3e52c65570e32195c2ac070134b0153538e5a4d4a888c40b22215bb639596ecaa0f19d4a83557187d255c2b4ac71f2d29589e0479626ab3705ecacd54c181a25302a57c141295d4f9608093e4a9f71a3ca7d50d18c864342aa7c6832a9d5b1e1fb96c6ad4b07f4b5256178292585ab14c0d12c5158660a29618a887077ca214991807e2642afdc0e32bf552b60a394ac8f73032c3dc54cb82b6532a23fc3e908fd5bc60a294bc839f07940e741b383d206ca9f8c34f27e14ce63909338addf11ac975564582c65912a29c12528a50b360fd82cca9c7197ca7155e58c865792ae5c17b2b9539963458e64a8db0feca36544f81a2513aa25c0dd2895492e385924a91771c9c45d48ad827e22b2453c727114d224e3b2889291170104445427f819e09fcace87faadab037cb6a4059808e0162ad7c0df2b5d529e39c94a6a7331c649cc536387f24d8a90fc645243d451e0d29146a2870fe48a156ed86c6207c8ac538fa71e553ab60c2a92d815bae9b3954eac23052cb0853ff850e4ffab74d1f911861dca8e6c73323995b9e0b58586aa0f541c21a90e8adcb21a42c356e384120d3c1b688d0adc3161cb6fc4cb22dd5b76316863328bd483e0fe920eaae305141cb8517075655c42ae56db87e603743cd56d98e2e17ca444c7ad11115b5e1fd846307bd13be27785030df15b5604894610d4e02fab69c03d009a0514b6895f90f761f4c05c800d2c315b460248145249906d60f285e3034206d2b67c70b0bdd099e108826701395b362c585a0ad970394235930cad93054492656c782a21d1c2af400b807a20ac926800b074d5b16075843d28d502863208651046d027e050809f0cb95b0e07784ceacf703acb3d56c1854e00cab5fc67d0cb95af6294859c83e706940f956bb8d321044b5cc66f0cb95ade334840b08492026151830110120c8ab5ac73b24c1484e3b59212a3570a9c15491aaad670964b58c0e321f55abe2048424ad5b45ec35a56ab8dc61bac3ab56a987f60f6ab53c7690d4a1e44374865cad4b07ec1c18234a93f1edc3e680bb001a04b2139c07f293d09ae139865104d55a8e2cb859916f15a86152834d21c55a7e45f887f0bd15a760aa928aa9bb197ca6e569b8a2e41b2b4cc34506495a5e33094d6ad2b1bf4aa056938416028ab48c6eb0dc61d4aadec0f52b7951ee09f947aad1f551c094568d8a7a04dab45c66b0bdd51f6088947cad13022cb4450d98cea4362b44c0cb01595a1e10e865cad0b521405a568387fa021ab14c08f2c5158ee0a0963aad03013491c567f87f6119c1ec567d88ea518291fc11b247e1572b3dc439016959e62dc817306da167aadfc0eb2b7d08fe23580e5018108d611a8649047d514e0138023003600b4a295677826259d6a5483c8ace70ac408e567182c6587ab37c5f703ad59b60c2966b832e51d43ee566987f6118c1ec5667a4560652b32c17f2ca5598e46c81c2acc3110c05a5599ab320642b2fc0e70169597608c965ba2820642b2cc439098d595e35292052ad609b2b2ac0d7084602b2b29c08d0159587639d859b2c390c3e0a181f1025a0c3cb02c8130fa956f609f96052b79594604580cb0175593e33586bcac9b0ff41ec564b8122037c05a564992ce258c04356478d461e5ab22c4030b8e1602b21c0931f1152260269488ac83006c0118086ac7f06a4157563d803200840435475a44a51d2b1dc0490fc158e61cd83b6ac6f) (ReplayFast.packedGroup 6 0x45cca0b878710d21b4496e45ed8cd6593c95c85ed0d7647f68fe8754b0e715942ce587188164cbabb6c5ab07725db2c37c2950d8522e624586610b5622e43b7586d881a1a3c997586b8e3e1e0ac34c709266d619e45b90c923a1619625885d0b0c7053c0f787e0b0c3524cc2fc4f108a5617626d85650a8d1f96365876e83bf077c3f254978fa21fc4a4b585b82b6449abfac14b01ee5fd2c2cc7c7023912a620884a90891615e2699110a72b083c9ca585583625b62c29c2eb2809614626992d6a4935c34924938ab09f0fbc1f996b6afd35fa411d57f3a48a000c02e57d7a282047a435c66f10d5135e26b8016a38f1dac8e35739830a5ce2b8cc2132e31589e0679626a9830f9ca6053818b2a4e02bd8c66b2fe55dce1ac97b0a8031ca4beb45ff8e4e17fa878c66f2ee532863308ca086af0d5c87853358e1a4cd2166c66d280106a60d482ccaa931c0caa4534b8dfe4d2ac00c2833001613633786bcae4b21fcb924cd18c223342914d27324525eaabdfc2a32f7e49cac25c59723956126951859c90d712ec360463b90ca21ac45291f90c760ca2c1cc0833071611e25d98458d2e5c52c21c1f9072530d630b8611186961068c68894aed70d8458a46738ce65daac1fc61f306960f614a835929d74e640e094eb01422284105967b2e29029e34280a6b0771214b57583980f61322c1bc8710b5547be8f79272b06b1a1424586aeb0671a04357583186c22f72c17c7690e761be42a6913902b260b60868134b0572f0c30b8bc8a4e70a8c93954518baa5144a8d58298b2e5412a32c0f528c90c8e100832290c7198c431574d8d0a122cba65827840e074ac12c399076d608e38b88d8b0431f14a3d581f8daa4b72c0ec48b0d692a1634186ae86572a1487683630e4a0a8c53c832b1749604e8f88b8eafe71a5435f4aaf8cd219945574a858dfa0d8c3929813150a5fcc1a486fd0e4a60741b191550cca0954557581da1b65fcc1a486fd06c61c948aa866514e12a16bf9834706922a14bf9834706921bf41b1872522aa19949278a8aa6fb1a649be5245828a4912c0dc48f08b1466638b850d0a120ecc8cc580b8e36141428483af3015606637e938ead3305acb4c58178a1214342b983b6aec319a4bb05815a1da2e92c09c66922a9604614a867122955bce3278450902f1c04b79432b82d6205c195580fa9c6546c1d1854f0a09546e37f951ab01b100428656e187fe1412265c4cb2fad0cae19586370c7a5b82c05c127010d60261d1850cb00f1034b7358058ac2600e2ca85c8a8bb19c414a823501425172c00c205046d517611b945d2e295ffe35393fcaffb154c2d557fb8a8e1cf48a157f989b615842a285470dba1cf4bfbd1430a155fce39297f2afeb4e6c08e57f38dfa4562bf8c16b2e595fbe3369256ae8f05acba357d78d1e45ba8acc2a306c65b743b891592fad5fb6bf38392afd708141374bdb868a2f6abf4d64b04dd5f9e03e807b0639089610b82250cb95f960c18e7aafc70dcc1c757e18ce2495a12dc39304b60e32befc4bb0d855f7634d9714afb712ec2e757d9851a0dcaacec7ff04f954761dc84588ff72d448f88b5a8d430824a8e40a78812121c43186af084e07bc05480a70d4209f41dc87fb2b3a116abebd6dd26cd456645b863721ea4562a84c2012f991a863509508afab05ac5cd57d3a2ca4e2abe8c10b02755f3e33886bcaf9b205419157cb8d2a593aa74c61f29d15bae34196eaae771a7439c973aaf931904be451f58d4a47d2be4d49308a20ffc2665351860e4d42be3c3d107415f160b0819caf87011401f8450a85b50b445e57b185065ec2b99c3072e655f060b58584af7f072c40c880b05f55ef630b872522c2213cbab82ef0e954da6204936908b15ede45f88bd110e213cbdb57bb821a04eabdcd2fb22ca4b4abdbd75505de5d5a40fc81f06555ed630b8893245247b29c7c683271d5ece886826caf630814a7557af8cc25eb63b793eb917a22dc45291bf27d5538630f94e129c55eae0e59756af53185c2fd57a78e3e4742bd2c68323015e8e14a92a2af43024cb2f51cf851a473abcfc1791e89517e1b286910402517abcec09f02dd0ace2f382b30e955e6e30893390566179a446c69308122232bafc40d2ebd5e663c987950d461672bcbc295071d5e56328823aaf2719ac87457918d1e1e0a45dc61111755e3e338823a8bff1a242ff578d86ca50ba976d2ed0ee5331e30f8cc6add30d1cb74578b8cbe21b2afdc1f52bf55e2607080c0af0f41d483f874720955e1639d86f885a30b4437c57838086010417357818d224d9a3ccc6ed0f315dfe0e585feaefb432429c577b8d0619849b344cb89964b5ab74d6e9115d471e34d91c6ae031a6cb8057798a8e151427083daaeef1da435291c6aeeb3f8c7a481851d495dce254977188221132a1ac0f5027e50d2bb7d319025d39860c58e6087ab0f5430254fd8e4a53f2bb6c48308f15dae02280430be95da639d8542aecf01ac019442590821092bb2c5d70d16103443654058bae5012403c80711855d8e0a7959aaec3102443647778cd21a4c3bb575f8d2621b2306c05300aa1832baec65b04715d6eb6c89788fe707343f987d299c71a0467157598816109ababc6810c2e1c842fe5435a86a04b2baac6170e421d2aba1c5d72e8549d6017803124e95d4e24396aeaea3)) (q (ReplayFast.packedGroup 6 0xa6c37a85db0dc20d2c61f82e1037a570a406c32304820a6c37486550dea176c370880d137e072c666837706fe0cfc57b8cdb19ae1d5466f4cdb9bba361c0c395d1132e34ca66bc5db15ee1bd432a833f05361b841798307187e4e8c9f289971aae353c0c48cea901b176c2ef8c7086470c8c2ed85df0482076c4068dca999b1bd4a054a438e06290a191c6e10dd20a6c3aa85db0482335c66f85d90396333437f82010546190c3708323219e338433298b715ed0c8e2ed8cd70482337c0e582a306860c8c8fc88c30686176c2ec8ccd0dfe57cc9468ce099af176c2ef824118e3076c6e54a438cca62da406cb5b03962fca14dce351486192c32a86431c060a6c66b8a430606195437a85db04ee0dec19c829519b631c464a872f0d1a0d84406429b99ae290cc9981650c961bd432186e12be207f4b8e83172f06334435d92570536100c4c38086ae3b07f4c998165063a5c741418c0eae3b190cc99864b0d76495c14d925f0806261c87b55f18c86290c32586551c0717642ef86bd19a20c6418b95f099af5c7418b991b0bbe176418c81c30dc2190c52190cf19ae195437a85db32520dec19c8e03068e63c46484e039bf6290e71a8e05326e0dd41c08a43181a372cc938e02981b17642ed8c0d181e183c60259338dd21b843a9921d3265337e66f8c7503963042bf4c64b0caa190c14197e8b26f192c32a838106ea09b290ec6430c964872c9ac575257d64ce6688e34b26364bc704592db25a363a668d71d0bb2176c5e38cd119b5511ea2383f707ea384aa23d4471c4955ee2ec85dd2af564be70c85f91b8164b66c185f91b35294e5298e34ad3f1994381969f271538162ed85df2ad536a670285e31b51294e6e585f91c2126fe4df8a530396261a66bc5d90bb6335ac95ce351c0e178c6d95597a65a162cacb59298caa190c11b5831b062309262acc7718360d1c62a592784923762940d281324b06140bd8d289487192c3218a42aecf177c2ee80732ecd648e16b823aa68b4d143a55281a50234aac90c1f52335647e21c83b69b77176c2ee853107b936866d085e31b7536362c583b69b0336346c0571f8caa190c11c82870522466a66bd71f19ad646e2ec85db3235647634386811819646e61c860f187d646604283b6b22f36cc6f482bd1a915c762ed971d0c3e183c66f571d8bb2176cb8e8cd4b22b1ab46ec55e39b36578c6c25913801a52b2c88c6111c6957b608495ecb21f0d2cb4a590d88061332c85c6490ca21af2c84c5970f29641e30b8bc4b20b034c0a38185032148462019210b20719848c959019fc642e42d490b2a6330fc498c58ff8cee5b3aa16d42d0ee163f633486fd0c2e549497d58fb8dfa54c2c7cd0b52152115c77d58f78d46104424058f580da01c48e685810e76136c2a65837890a60dc8c6879d25ba1b2c97d52fd8cda1c4c97e51e18d320154027841123c153ee20494fab1e71a3cc3558f18c1e2d6ac77c69d0e721832c76c3fd080611da403c34b318d0b2640382c8b1d700bc1ec58e983ee074a2a6c05100aa15328efc9f513e600ca2ffc67d23bd04ae39381cb235a0d9c46688cb110e202c09585feb1cf096487d58e5816a19c404a568380aa5a0ac71c7250e622e52be1c65b0c925f0ac70d7e707115f1e20883ad2f8d637e5a48367162d621e1529886887710ec32e58dda37e4612c6dc16921dd4906206889524824572c6cc15728350d6e1ad9624b1af1044253847aa3ef0dbc8fb42518d1a0942462c69111893a460c28e90a41302fc9a492088c6f18dc8b7572d916e46fcb96573589a65cd2c6ac3fb07b905d61b78174b1a709dc135515d8e5a4572bdfc72f2f7d5e2e2ea978ab1a31c4c3bc58cf916e1dd2c66c815065118be36a86c90d9e1b5c31758cb8cd25d6286ad8b3116d231646298cb0d9a4352c65d16f0d8e2312c64c3632a9d631e3308770a4d31caca87425186c249cc0e5926904a1631633096f6a3ef08148fb58c38e3607cc0e981f705c16306155821306814576345915cb17f19a49ac51f78d4a47dac5ec09300654e469c88586b1771c6c021804105c962e628e91d9078e0bb4a54812c8a431c8c3a682ed0a41077e02581deb16f0d24be658b58c223992a89c72307861a2ca8952378e4648daba5c6852e954ffe33893fea2bf1fe48af561ba06e178c7f75345a68a586a290c52107724d7a99cc3b9114f184445348bb917e22f4443884f11760bbc99c55138c22544ac59d0c923595f4ebe991acae97187cba558b18c3e515ac57d0b50b8e3f929b6d1bf26d962b61b38a62b1572d449e98b08b1530cac5a558a7afa65e9aa43d48729a1511638f97a7288a546ac52cb6127a62c62c51c16b230962863948ad297df05cca35820904752f965f2836317dd627e074946ab13b0804baf43018ce20284360412b86020ee4095589b8c1e2f02c4cc1692e6d625e3418788b12b4e5c5af58938c1e3992c48c0f1099160ce3079832acbb051cb2e43d387a61812c47c72b22b162361b79260b11722f43b75889809a012c2ff5887869a0ceac42c6a50f2554c639086610c2e54c2c41c6612eae549c3b756df8286584a44ed6df1139515e38f94572f4d334e30b860f19a562062ba987f8e1a1d5ac3ec70b0d2e1ccc2f6587b8d4611dac3cc47730ef0ff41ee5875852a5e3a978c6690da21b1c97892dca82f) (q (ReplayFast.packedGroup 6 0x35b42218d949adb1074329864319de113cb4484ff0f6260846954d259b1e176c8a184631b312fe670385d90c86176c2ee8bf907fe55ec0778db9076e35b469293f909762b0c56099350536383a6b6c5d90bba0ffc1db85db2286129c077957b1a492fe670380b70c96194c6b6847b1c1e192c2ec86430bb62b0c5fc8ac09adb192c32986430bb6450c23e9583195b1aec95f95a28bcb0a0470385e51ada3872655ccad053632aa6b6c5d90bba0ffc1db841d0f7235b26e8c38706fa37427ddcd6901de1ba437984f90a86380e2df819c9adb36e46844d259a4a06725f9c3e92d9117961dc8281016e192c329848308f617941dc85db15861764560864b0c86366cc96860f158a205435f45e58ca60ee432580b7090611ec1408e070bca38ac374864b0de613c42218aa72be62b245f985b90a861e4495f8abd157604849bb8ac697e7120c55f8dcf092a2b122f2c281077202dc24186530c9611ec2ec8ac12be62b2438186650bb62b0c32a864317e60d0c3b888bf10fe17942f4860f036249745624bf3abe62b242ec8ac10caa190c5f9823c99a31bcc2ec85dd0dc20edc200850897f3183c35d8ac48503381c6688bf91ace35b46ca8db91b22034402384f109fe364c6958fd90296366c01c81811b1208b41138d851f76578c1404d6d99de4a0427f8d9497f333447038bf91c5613fc6b64ded8c961e4a6f5d58f178e377671a99151c3935b670380b71c5635e46b686530caa028c02286e90de61bd437786e11bd616e46ee811325925d9c036819c9bbb02dc7158ddd287137ae6a2817f1a093776329957b0c9635e423d84f1008a1ba437985d90bba31b42a18549258616e408091bd076e5b346ea8d359a6a06040bf8cf69a6b33a40c18d349bab1ba43258ddc9af355ec022864b0ca61bcc37a85db00aa450c8ab92c308fa13fc29e81129adb33b47038e2b016e17642ee84ff1a52062c6b68dd5076e162c3298e072af6192c23d84f10dd21bcc6bc85432d9a37761bc87929af316746bc4dd580fe020cb0a8d789b9f192c32186ba9b7707a402e4d25808a1bcc2ec85dd01060204036807b02c636ec1db4bf9816e381c32586530bb2176c2ee80e71b722fe48a183f922ae11f41db85952b06110c6e7819c97f333446928e071c5616e42218bf89b9f0114379808100da36eec0586f30dc20ebc284815b2c8204a2692ce071b7235e47068e171b9e37dc6dd8d45007238a427884431c4638bc0a595f3045a089c2c98daf1baa169c0f386ad1a49373e0c08d451b7713fc7144db98bb217741ff991e99a333447184da79c2e115c7064d6982aa506a6abc5d90bba024c22193b12cc12bfe028810915fd334664a8e070de61b84668957b0a123654689c5bb19c303bc66fc1630339334664a8e070de617642ee86e11b3a33441fc9583076e55140b9834f0caa1bd4321833906fe08ea668c0b70c96194c23d969d0dd21bcc2ec85dd0dc233441db8cdb0a9214242dc859c99b7194c32184f10b7a058c2278cd781ce0672668c6f30dc201fc04184012c2a1422666c15b25c9325670384ff1c5531c61fe8dba98db1ba43798c6780a201542a4496b85ee25aa61fc04f21fd30e60af8c0f88061602606c10123051de63218778980b0c8417b8a908ef31b843bc4bf9abe6164a191c04f06452fce0d8969e97bb176c2ee98d495ff177c2ee803f31792bde0fa825d23352a3e12f934893371bd4370822105c6572214dc6110c1e2f1a13fc04f00a609d2090c29b1bd2266c09082ef0bb6177c13f8c7095031ac48bd98c684ff09fc71a49bf85ee3552090c12113370a6c4c385db18da1764633991118e9261e37486e10ea920562ed85df03ea075a406cc3f1b0d0c8e02085df0bba026408180328243048471a4305ae8a29ea090c12104ff0a6c37486430dc2495c3aa8cd0824357cc0908343064617646028c130e0619941ac834f17ba2fcc5408815053e0c8cb4c8bf882430c8c4df81211bd60a6c37a86e1060a355c13f93e505c5184e3ed819084ff09fc59a430584fe0a6c6ee86f50bb2176c2ef86e100920bcc0a18db903ae076c132910b221a07746898dcf05c237e4067899b1872646c309932084ff0a6c6ee85db0bbe0ac4182880d1b72075c0ed8265221644340408d131b9e57a46fc827f224e35b213fc5d9011e09fc3078bbc901b0a6c6ee8307056217642ef82f31aae203409a808102a6070c6d3480d85620a6c6ee86e90bb2177c37081011b4e070c6fc80850bf237b46dd8759179d048609083230dea20344c3932b154a312c6128349151d2a96552834b068a326a552caff068e2a924c3cc1317ba0d2c5404121937e0c8c14d86f50dc20b844c38120894b354c6b185f91ab104862ed86e105361bd4170910d03620b8cc5d864b0caa190c2ef85dd2be606f457b823b2b860cfc606826f2fd2024406f80c100660484b2084a514f6303c5e84c919ad235341798d6a981f192c3218349181e1afc64a4c0f8bb232443079248981b304c5f9834915012bdeaf985d90bb609dc1418295180a304c6078c0d0cca647457b49878bb644343258655009e261c141826e987f55dc6c14af7ae525c324dfc5db1789203632195b28647176c2ef824103b6372c406832303960d3c2ed8241137e0a6c32a86f50c861b848678393067e3384aad8af7187e373c1258d12987f) (ReplayFast.packedGroup 6 0x450c1fc915708aa0edc28884ff083a110c2c58a3915ce23f251cce2b1c0e17642ee83f9076e110c27f957b016e56ac2d495a91af233f247ec14f0ab63f6441e8cfd1a7a00dc0c288f100d10a0605b814f1c0e38acabd85d90bb6177470c95b101b60a048a183f922ae11541db8511083a3f62140c0b7029e381c715957b2b620a046838e1901b6511c707804d006e1e8c3e1800909fe01746a38511192252b40ab80f3026d0a06707804d016e381c715957b1c32036cad8814f288e13fc6a38039147100267038e2b2af6511c05b85d90bba34b447e80090502389470c8d072b62036c27f84431a8e0edc01c83f91c1e013451cc05d0f4632443e18aff295635ea140ce071c5623f400480b71a5a55eca2385d90bba13fc1408de51bc633d469985a901b6110c01c83b707f23784026805d0f46145c3e18d5529562bfc6b542819c0e38acabd84ff147223f400486e90dc21d6405b8d2d288e0a047158e0709fe55ec05b8a3d1c2634fc67f80db1aae29243d195eb0f8652aa51ece2b1c0e13fcabd80b7031e1d1c51e85a92b5233f42218d572c96569caf58ca3149b03dcaec4a3d9c56381c27f957b016e29245d780db1946162cb258cfc94731ba437087590c96176432185db0072327c69f899b0e8e1afc51c42819c0e38ac47e80090dd21b843ac957b0c96176432185db008e0a043a38a3d149a1aec14d428199fe0a0468d4a499c5602dc70387a300d21f0c41e96c71a7e33fca558d571ae523f632a86430bb6177c47e81ef03e207ac0f28dcd1b4a36dc110913091fb07742ed85df1bce078c0eb8dc88013292405b80d31c0e38acabd944711fa2b3427f80091a8d2b3605b8e07030a13fc6a348fd9c5602dc70388fd159a061427f8d32959b381c715957b11fa292405b80d3006e1ba437087591a5a511c57096811bc123f652480b70dd21b843ac8d2d1c0e38acabd944711fa2b3427f8d3e959b02dc06980371c0e17642ee8747175e2b3427f9217009a34ea47eca49016e034c01b86e90dc21d646968e071c5655eca23818515c232543a388fd247132568868e0a95c317642ee83f9076e162c5704a49816e34b47038e2b2af6511c2ed95ab2b623254ad48a491bca07c48868e0b22ae14f4a578d5ca21b07c405b818501a600dc02694890f461ec43e194732959292605b8e071c5655ecad88c952b520614ad585a701a600dc6969447008a16a46f1874703e229246bc8e09009a1e8c03487c3107a192c329947b0aba356c28880512bda11ec2ce4d79816e381c2ed91570a7a52bc6ad4a49816e06147038e2b2af656ac06980a50bb657ac5248e09228611d46bc4a4981ee0134aec4a3994920a6c51c50ff99e256d467a4d759aea05e46a04c0d80a230327ecc3f3093a48542ad4ddf829e05046ae4dbd8a2e017269ac04d009636f2696c14f195b05346f24ca583ba466c6d84ca381b6579a64fc039007634b2648ce252bde383a4dfcdb7137e377a642c5d90bb6328c652861f193d31065698caf18be32140b58c908f8b176c9338c410536187c61d45e581f64912140c4432c9502de05b8d9d1c0e0a043e28fd91c561794374864b0de6176432185dd257e1aec69080e109fe38c465697c5237a067423a958f076e05545e384430a92167c87e8da71baa4d246c68d351ae13f667158fbb8b7238c2711c34f26553636c8a8e348503381c14085e58bca33462e38ce08bcb13c427c8cd10c96194c32185db089e336c2de856122ae11dc2f24cdb81ce337a140c7c5050131062ed8c4124cd32b607086e9018a43f42d04acd87f236323e2ce072af638aa2f2d4611a410a0632586431959040635d95a2816f381c14085e50f8a381c32985d90c86177405b810102b613fc56683b7089e039c0ce85db08aa450c6e7993519b52b362ed845522862b346dc8dd19b9e55d26dcc6e92541369e374864b06fe1e4a080c5db08aa450c6d386f30dc2040428485b90dd217642ee91bd076e55142ce85a10a9237540aa819d01da358e3218655047534960f0824b2a2904062ed8455228604046d34cdbaaea2b3670c84571c1d04062ec85dd0802336c1db40b79c0e02dcabd83ff0bb217741db8db902011fc609f9464820303bc22a86f30dc214242e384cd0c9604043f8838530991fc637a81218dc20b8caf241018c96190c1c386bc816f381c6dc85db08aa450c05b804502b6048402881011f764b0a090ce0709f217642ee83ff076e10746dc85db08aa450c37486f30a9204843d896891a4a3412090ce0709f2176c22a91430de61ba42a485d90bba0ffc1db8db90906011432586430dc2358c6b087f12b1a12ecc9a879102421a3c5664d6d94a6281a566cacd15aa2b44569866529d11fc60778455099a383468287f11c45358e27c85db22861bcc37485491a4b16fc2ce4bf98b7e33323f8c0cb006e056c077804707d22fe4b688bf31aaa56d48948d511aa606846a987f11ac6073c125824f1ba12fe60ad80ef03ba021c02982951b691f162ed845522861ba437985d90bba363c22b8d911b320ffcabd8db9076e33bc20e803701965a243d887c510b62fe427c8d9307d24f946a785490a2e5b440a28acf0aba18746cd4bf98de61b84695850928f616ec6a7852d0b3917961408e070bca2fe46c78d250bb217741fc83b70bb6455c8a180b70c96194c23e853d1a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x64b41e4883310ae156a3dfc5c51c55129668480d7002e364470a85b91c2d128e68480cb01ae176c2ee8bdd07c2346423a8e16878f0fecac841b782b606720b6c15b2c2904660ad8e02802f018c064800501a603341e3801715ce339c57b8d0719e606dc67d83970bf2046467584a519da03ec0b684a3079252a4aca44a3836e33ec00283a30ca6145c6828cff08d616ec20184f52c0105b600b80d3023233ac0318ae7019a339c1e38af719e6341c0db8cfb0bf205b40028397009e032437a85db0dc233a4251851719fe100c907899b19ea0b9467882bd05e6305a252d6cb1a09128eb3a88ac8233034c00b83c715ce341c0668ce715ee33cc0db8cfb0bf205b402795ed023105b600285d90bb6010c2518a308233005c06983c7019a339c57b8cf315ce341c0db8cfb0bf2195437a85db19da05b467b833f16b60c8408c44a38bc633c20b6c01701a60f1c0668ce715ee33cc5738d07036e33ec2fc8005044233c42f185d90bb62ed208cccf904be5bbc6824017878e036c06486550dea1b8401f8223002e328c1138dab009e024457b8def1b8204642528d71067e128c606816d05ce34f46ff82c106422c7a252c2231b56265ca218d3c8947036c00b8d5b078e328c57b8dc1044e37bc06486550dea35c419f817d094630146ff44a3812205b208cc0db002e0f1c1118dab19462bdc6e081a1009e00fc048918301e6089c02f806101921f8c3f487c70232356ca5884a305e637fc1bd8de2823337bc01f8aff181a56ec69e82c10231128e03080c905ee52c200bc0cd002e34820dbc4670fe5005e00b96c52d9638a202bc005074636a42fc8da0802f013c01f809123060f1c57b822300ae032437a84a30f7e030c12088b51c6a1fcc00b81b71b65005e07980050bb635346a88d531ab212940d08397039e2d6c00b87ee8fe7176c2ee96a8836f38d404883c7007e3034ac487f31a8a024400285e3009e00fc8c180f315ee06dc16082271bed1fce11395ba836f017c08c87c70fd206dc6e347bf878e088c23584670f7d05b612f80be802f001401e85d90bb606842f1801702da32e23dfc3c715ee00142ec85db1b8e36bc7068e2f0bc617e45da44a3878e0244027803f2306088c07995bf09451d161cb83c489470f1c57b805f00c203246d68dc50342128c061824104be380417b85158fe604b2251c46b1c510f1e06c8dd8850307bc0f881eb09463732002ce07000a13c47154137a44a1f0c140411f81a652aca12885c816f03dcaff406587ce476a004c3eb23b50016004800500ca38940f28e051b8501960028009078e001408f81e5026e00247038e2b2af602dc28a8dc10b52019228ace050011128e32a86431b46648c571449da1ce5772032c06500c238146978cf31b622b8c158966c823f04dc002806500c200247038e2b2af602dcad88d47023e2b8c15882d71bf2061c24e966b1a0d12860718a8e893b002400283c7823e088c7028db4826f001400495b5023f38146d840059c0e38ac27f80051a7e02dcaed8009023e0f1c7038e2b2af6384c06d9447149235cc09b8d5719fd04de00280b71c0e38acabd94472bb634fc70980db0012047c1e380390f461f0ca5794ad1aba03cc99f411f823e02dc7038e2b2af6001470980db00120c0ca2385d90bb617748a183f908aa0edc27f858b083a110caed8d3f093a33fc4128185109a23c4926411f9c0e38acabd80b7031e55f2002ce071c5655ec05b8a39016e00142d480091c0e38acabd944711fa0f1c0a785d90bba04dc01c87a300d248943e18821107a12841db807f149a29242ae95eb0e82047ca358cfc823f38240c294ad295e047c00a8d5b05620f24a5999308943381c715957b016e16a420e844319fa0614140d913015904de05b80051c0e38acabd84ff2b5100160048e071c5655eca2388fd078e0a0405b814f060617642ee8005083a0edc27f84a3026e209402e8511094254a469344a1878e053c1818825242e01740418a490a2235f4250818519f6145ca0d8cea89431d046e841379c56381cabd9447001223f42ee85d9000a107427f84a313ba0edc041807f078e0a0405b814f0606192c3298d572c9602d423d8027094200e4524805d1ade144428b81371a9912860a785d91a7634a468684572c521eec3df885b249a20a42ad855f007627b425085150e8a539a4eec3c7016e053c703957b149a34f401c805c8947381cabd80b71946592c57340059c0e38acabd80b7147238ac703957b288e002414088fd000a0f1c05b814f0606277451188251a121e8c03492251052217425184ff1a75128eabd84ff08aa34f469484a308ae1ab468691e71a61288e703957b09fe110c69e8d3b08ae592c68649dd9c56381cabd944700120a0447e83c7016e053c01c8069249a20a43ef89dd1a12110c02e9217149a1d0425186a90c2e32124eec0b7030a065a42ec17b2ca5209601c803b006e43fc67443c79c0a34d2002c0b7029e381cabd85d910ba28f4526849d109a216c2af8e11104a522400283c70c22288c2c589dc949b144405b814f1c0e55ec704804d0a2e356c0ab941b1ae2292427f8d3c949305e45264a3d9c0e55ec05b8a398192328c57380912cc121760a7855b10ae20cc42e80db01b2328c7048dd307962bdcc97485d8ab621747ec96031c1123f67038e2b2af602dc2ec85db0bba) (ReplayFast.packedGroup 6 0x213c3b381ff0e92197430885db144d0d0603a807904fa28c43f3801b0b02153c37f89290e3e27243a488a921920d048f48928939318441a0d1f1144d006e37f89290082011460b89eb06824bec9bb88b713fe432426d850b0dba006c51391a5117626aa00dc07500360f5c9ad434192520104022840b0e3e28b4389850b09a21bdc2c18869119e1e1c1af89ab06560d044e44c1780820114205868f232a4cbc51689ff0e2649421a0c20f003600640b883408fcf24a413e8a31182e1f9c4cdd2711335305e33386830c3e1254a6797a69337266c52a47e7925209f451886ff0e3e4654979917322ea47a45ee92710fcd2f7693889f2946309f40578baf24e227940398043008a01e45e384cf092a480485b49f78da24742480c8b721925e9a3fec4952a4909f602280432db2250a057c92925ce010c86c80af04fa1ff451f861f13ee29523fec929015e09f402190d90ffa24044fb804321b21432480c9290036006400e801f1202187c332919323be27de3379256920324a44f791930cc2328a3fec27d0086436401f804521e214349bb87fd140628d48f887ff8c2e28c23fec61f0c221f9e50491f1177d143650e861f142d09f6973804321b200fc0228a3b14b21c0c13e90f10536292c8f88a0d26e6287a13ed2e714b2010c86c827d147502be93880ae84fb27dc3329193143d02be02190d91252010401f8ea91e9a02bc51d8bc70cbe1a0c9738a59143e23ec0bf8860815f010c86c80411e9a00fc75492e7125202bc52a8a350dfa19943b78a1d11f222dc0bf98dc815f010c80280411e9a00fc75492e7015e09f4286871b14462f7213ec0411e9a00fc754807500e6240486181852c2a3f9a057c9290d061c7c20e82410dfa198454794d922fa22f406a81e704fa213c3ff87fd0e961f9c9129123015d2f7603a8077063a417a547c6fd05820af49a2450d80ea010402280790a19258e03a80730086011403b80790c3e5b64520450d8a0e539428645f58086011438b866b0be9251e5478450927b1754916492992c644144aa910517ba305c49484db125e1c8c49e8553126e1d8c2688c3f311a256c4a786fd2a6253644a388bd27d6214c4278521122924a60208045193e2f744949105182e24f428586fb0e2e1c4c4a1895b0cca1dbc45e884f19d624bc2a987232a363252675c0750036166c99e4c9f925244145ee807500f227b42c04c1780ea010402280790dba305a494cbdd187e256c4948045220a1bac02196d9193d339e2a987230e9924a66738c3f12b6441403a8041008a01e4285854f0b021cec4aa8929127a1bf445c8c9499cf30fc4ad91050dba1c5c64f4ca3a4e228d264fc955125224f44a18665271622fc42f983f192b62344a74c8589a653e2632c34f13b92f76020804521fa4c0436e86eb17ba16d42854c3fa20a01d4020804500f21c4c87e8c178dd61cec2c0850a981b19a49944c058dee14325eec041008a2bfe36e86eb0a192b9e37b850a95c316142c384d30816275a3d4c7a90b09266e1ae899a959f19f411c4acd8082010c9374a8f88221332526ce4d1e2205ec7834a49829a3cc251ec9cb0ce6274251cc6fd2a65288e4dd8999060e29624f6c36f2c392776141973c937f010402285610a0d1c4633091a68ce71c44339499b840a19ecae748fd80a6013c32d864f04e922d607288b491e30fe4c1248b587f6119c26447eb83661facb0b484d849609f241dc6ad07ea4c82414d14927fa074a412d1e526f20f7a406c1412b311fce91581908fc713a427d86f88f7f0af479d405f8c3e1a0c332871f23a22334b4a945710fe5462009c7e300be1efc00947ef804604a2009c7e30192337c00941d185e60c3a009c013000a0e8c37986e10a09004eaf9805f03a2004a252c3590251074621e859280bf004c02f81d089470ce40b941d1800a0e8c32986430892592c70a80d11a39017e02f87e3019200141d186f30dc2142c08cc16300c7170c0ce405f8fc6004c03186430ca600141d180c900be009c05a844902b6162c0ce405f82b61bd4370805f02520464111838505c1018e3f1801300c6017c1c38119ab8e34440688dd280c756d43f18013019219540138383070e3e22030c4630fe5017e01f85df0bba30fa009cd0909461fbc00980d5002e361406481b700af57840024013894a1fbc1e38bdd1a12032c00b80c9000a0e8c2ec85db00ae004c40a83871a9e343c6c98d9b1b0664b46c782f70a2e362c658825f1b024d24ada9281159d004e02b8d090196005c0098af7070e343a009c057094a1fbc1e38bdd002e017c0318061000a04641c38d931b0664b46c783970a2e0f24b3b883b0026074208cc057002e0e1c6a74057894a1fbc1e38bdd002e032440a880d00ae1ba43708759104a361a02bc8150dd21b843ac83c717ba0464ac785d90bb631946348c5f00ae3242412c5db1b26366cc96874718d104664cd86e90dc21d641e38bdd2b1e317c08c8d60901b205440688251aca0bcc6e54825902a0dfc4df43c78dd21bcc1e38548894b129468447ef8946032466f87e3802e3672251cd09002e128c25285c70b823652252c0d71c39128e68480d70dd21bcc25185490a8e16543f98e1c8947342400b84a3094a1fbc3f18d4f0b8a357a3f7cd930b8a38823f1c5a701aa032c00b805f00c600143df8d0f1b0a363c57b83970a2e)) (q (ReplayFast.packedGroup 6 0x107c28384930896120c25385bb315e0f6486190031d4e3d2c84e8147215207ac069963289270104022841f0a0e153c13c92850bea010c4f294450db5107e05782f504f217d433086830b1623a44ec89d710c21ca48ea816b0696270450c898a815f09e43868717083e162c27989e5015e277a20fc70d0df609e42fa8041007e010c0228507137e153c20f98c70686124c4f297c32ac5124e38b94450cda277a20fc5f5116e4324bd385f50d06460450642798bea09e420f86fb29b1107e13c85f50cc21a0c20f987129b21bf43818a1f1286285a20fc2f50082011497d87750dfa1c141a18a0d131a227cbc142798bea22dc86482790df61b1c38282f522e2107c1b28493138a28644c6427984f209ee38b88ec84f309e445b90c904f60bd420f91ad134e124ebd285f4883f17d4341801b12e661c44ba427b916e432445f885f10fe17d433086830ec2006c38d870d12d2263c4ca861f29c614e435886af083e0914bc542798b4e27f446e8717114e22f442788bf10be17d433086830d52006c01a8975143e235c4da850d0e3e144435886af0e921d2c13c827b0926268e0a8805c914f27f446e8717114e22dc86488bd109e17d400d91ad12f25bfc4bf48a78bea1a0cc38919511ba1c5c37186dd13fa22fc44389a70ac2268c9c085950a860ee44dc89af114e26c246ec8b7219217d434182f511b926d645b90c90bea1a0c4da49fd916e43242fa868300820114b0388dd91ba26d68c089fc91bb22dc86485f50d06006cc3888a192e646b44d345f58bea22845e386fd0e3e006c4be8691136a45b497d48a1803617d44be8691136a01040229607141261c450e489f8dee1d722faca2b007e010c2fa8343114117d62fa889f0d2223744da866926ce1c7c394872b134e26e402080452c0d17d638187050be9227e46e889f1369278e00d8041008a1c7c394897f2c0e25ca44fc01b12d21c143388669007e010c44f8295252625b411c82a103fe5f3246ec671136a19a400d803f0086278c1b28969068e535c14a88b7047246fc87a81ff11ba43144ba49e3803600fc02189e3113e25b24f1c36713c626724daca231369278e01f8043113d26d65018041008601144f1899321b219f451a8665136a28c438f8729178e581c50449b5803625f41b389b494631c1400d897d0d225bdc9b389cd068628b610495ce9407280c515c3591455231610088c4945700fc02188a0940701040218359136a0b7c18b8a02944f1bf438289948beb17d44c74a238ce2497a50dc3432535286602080430e360d348754a038e36010401f804314060cac1ac90eb11422732501c03f00862f1c1ac88a093bb47444edd16529b12756020926c935316ec225499f919a217c54249298e364dc2428c6830d61006e00d807500e60104022807700f22144b03899f13aa19cc5018a1925ce277c205867312524cbc34197ef1469267e00d80450082581c4948043135e269c86c92d1133e26d4341987113512756022801b0e1a214402189d50be628fa4eac9290e5621444ea8c6513ba0d644e58343131e1c148ac49d58036250e38688ed808a010c2f9485191da2142492c7350ea523b600d8041008a1d74375933290a321444768929008a006c0209607134e4e2c4dd92e7133e26a4205932f0d0649c44da48ed808a006c0209607125223b44ff938b145a4b9c4ed8a1508164cbc34197ef145523b64a188c9119e46343cf938b12b6006c97380450082581c49b892511d24b7c4764925808a006c020960715c21c3401f89250a16153c2d689c982f605e472b492589a24b7449249439252480c4a149558e064bea428c01b008a0104b0388b7219224a442889a724e25e944da4851916e43d486489290e56250c1b182a310a2543a4a1cc65123921461a189dc85eb010402284db0ac2142a00dd27100860114b6c89550036319449489c7065626a200dc94f12860bd4205801b12522554341932f10a2629c50848518082011449482f512aa006ca22854f0c3e1bfc26d850b0e365e9ca2b91731445006e8a9801a88371a0cc3842f58036010401f8043008a0bd44f290d90b16106c51d42f58036010c02282f50cda1b6eb6c89de8cdb010401f8035003e010c022807921b2162c283844b250626fc24185bb094e28d41ec8ea7315e430c7a5909d2152051c06986292c650bd600d8041007e010c02282f50b16106e283844b0b7647fc86142f58dfe1754494871f015e153c2b082f51152546c93889e285eb275c4948761219221444ec84d323b21e1c36d82f5133d02be37f8041008a141c2c689d913ce4ddc332876f13ae464c45f84db13aa221c28593810b2a1b744f093390a85006e057801b146209f4494899f065627049e9898b0836279c33286ff0ede22f4938884f2dfe278a20dca31003602bc4cf8929065627049e9898b060e09f437f97ef3162278a00dca3104fa178400d841b0cda5fbc286466d84fa28c420d8611003619b44e480af0b25272603a8041008a01e4283858123e2286a4cdc307053e0b0a3f3c049263519b613e8a310836187c4cd861f12524f3c45b90c931e62f7220dc0af00e601e493884cf068300fc0228ea9213e108c85b401b84fa199c51886ff12521c7c2ea80af0ec2006400f840b0fce006c2a78341083627aca22868f31e6465451588cd119628b434d866d10da) (q (ReplayFast.packedGroup 6 0x7fc13c920503aa006403cd08b049e40aa039c1ff04f2481436d801f1446143403980751496183c51d407584f207fc03a8a2300f101ce4f0860f13bd006613c801900e6006c03a80c31dd2007403b801b03fe09e490281d5003201cc03a80c3121e01040218ed31d963ac412482c1057a3b6c77183811dbd09e600d8909121e245414f81ff06da0d7c36d90ed12b6243c330891d0e0a09e203cc073007e011403c939d2e0a1904327845308a216dc2664279868e542200fc07504f2288c4f9841f092a27ac0ff801f04f601d413c89f1144627cc0398079083a13244f7860f0681107e876807504f227e4334890f0e0a288c00d897100e601e420e84c903fe0064061801d00ee116c13b973d06860d3c4e182a104025f341af824d0492481420f445b84f201d487689f9121e116c44c879d0be9116e13c8075003625c451189f30d0e43b44fc86690d6909e600d8a2304f225f4243868521da2604334840900e601e403a841d099207fc487801d008601dc33985f5117e212442f84590d5e0ee422d935f03aa25ec2fc8fe88ce7011484945f58cd2534a22dc01b008601142f1975a84f31b6c876895b0cc6243c3af87050ede121c3318693081201cc03c8a2300ea107426481ff0032006c061801d00ee22fc45b884910be1ad413c845b1a2e0ee4446935f0486107e0ea8ece84f3121c331801b003a01dc123824b111a074c6df41ff806a243c5118a5700ea27ec0ff88bd109e22dc8df90ed006a29743828041008a2884c288a132c0e26f452d83070e4a258c3a541ff806a288c52b90ed14ba243c3828807120901d601a801b0ce6261403a89d3040243b452e890f068e0a845118a570cc224142fa94d680eb00d4511867314ae43b452e8661121e1c1400d89850d0e218403a8a2f083e27a497d84952d5901d601a8a230ce6295c00d89850d0e243c03a807300ee01e40ff8a5b069e0824ae789bd0cee375c52041ff83fe09e2430c27704f300fc02182788fff19843c2c3612ded1b6e511894e8ce7288c4a7863f121e19cc36d866106be5bdc382875f06da4ba44ce89c5138e0a7c39884d32f591b6e00d89088ce71a8cb0e863f2e0a243c382875f1446253c48a892f126e638c14f84d32f5d18fe876895a8843122c1e190a0803f007c03c84208beb22dc87a9299065117a601a801b130a1844b9f897a84a30804128450d8a1a1ffa29cc1cb22b9143630f86111489124e3b1863e88431a7439c93790b2e0f6430241ff808201143ae85750dee5aac1bd940a806b14e4c3480350bd226541ae867b2b9e08244e781ff068a23ea0ffc50d0a7261a401a835d0cf6573c10489cf06ca19440ff973d04ee17a44ca86910cda22bc38e872710365d0452540358a7200d41a8867b145900d629c85e9084200d413b849288431c7c511850d139a264c336834511f100d629c86730e3e17a4286803506ba108451e898f0cda0d1447944218e3e143434880410dfe197c30f94db0d6254341b2889b131220c421085e68bd31c5429cc50d006a01040218539143226ec4e88201065617d450d8a588a7300d44cc80350a7229645118a550a1a010c02288a12db228fa29cc7850082010c29c86db1e4114e601a8a23128628fc3838a550cbe14e43c2850d0d2200fc02189bb0e5646b433688cd13a221fc42f834f083e17a435a8e7d0846279a36dc8610f0a143401a804305761b6c1bd89bb06ce3fea430c5390f0a010c7f74539806a1434020804504ee5cf41a1834f0a7227423c2c0350a1a0104022878504ee5cf41a1834f06b227444cc85398a7219b452c87292c0e28423dfc17f1f291e163df850d0d2200d402080430f0a266450c83171376274416f820106865bb23c2c7bf006a288c52a850d0036007403b8943147e1e140ff820113a20d3cae781d3137619048d688cd110e5bd4b918a4e8f0b00d45118a550f7e250c51f865f008201143c28861112e21442f18f4105820af4833838120a11e1601a8a2314aa1efc4a18a3f0cbe1434348804100860114795973d2c360b041a786b113a2225c1b287848f7f00d43df8a588beb17d428647bf806a288c52a850d04f628fc3df94da91431c0401a96f91375218601a88610a19227e38d90ea90c362cc4dd47bf86ce26ea36dc04100863fd41608f348cdb0a84a2f45f58d2200d450c89bb2dda274229cc71f0686143401a945f05420d644cc450d806a006c876898089270d74b9e442185721efa20fc03f008608241a7956285eb0d944624279869e08d201ac279006a22dc86485f513c6474213cc035116e43242fa97a5235a269c01a88b7219217d402080452c0e5e9c4dc4035806a17d4330804329b24e2c3ba86fd0e0a0d0c13c82f521b2263c479927f29be272a17ac04513be4e644c542798086279486c8a3a806b011420f8035117e4f3c97d8955144e4e6451d403580e601e401a85f50d521074267803f04f2125420f8e9b008a424c21080431ffe386c34182f50cc21d8400d885f10da1abc35a85e32db228ec4bc82450a71107e13c85f50d060bd4bd2801b00820114b0388a085eb125433088cd1192217c3ce86b50eea09dc1a1973c84f300d42fa86830082011413c8baf2c0e27fcc388a1484f300d400d89770bea1bf4a6c88b7219246b44d540af892a42ca01ac041007e00d400f8043008a01e413c80af05ea) (ReplayFast.packedGroup 6 0x525c3dd80b9001a003c28a4c17941a5d225f9c2f102652f961c58bdd83f20b82570c20f06d609c2566c7350e161d52192c16b06492a3e39a92a08c6f2b34c348a8e864b233c40e83250db218da566ca8f119e625ca1192fd178d2a3e4679423151e23043c3878911221b1c316876f18e52a3e467989711822b345708bdd23761e1c3c486c70c5a1dbc5478c6e97bb233ca0f4ae1919e2242566c8cf1122233c3c488cf118218b456694150f0d2b3646791a518d52a3e63092b718b118de3d483270da618da4b3c16b12cd2976205953725f5296e8ab847a94b30bcc4064a57806e00ec01e80391e3e39242218f1c94ab0db4944444186da1104a8b4a4f8e1a15d4525c7330ead29161ff84c894830f0c3394a3f86be503251ec36d069e0e3251dc70b24b1271e1b389c6946b0c6c18c89f9142e174a518c4bb30dd28be36c8328945b4534c2843538cee08241a997370382436ca784429806e00f433484289457050c178812d2c0a4492513c2f32869211e39683c30d161034269884708b1006600c921094470064af64a2180325a0a50fc01930f917b600c85ec8d8b00643624a1d8032602a50dc0192331286600c937c87ab00641ea4a178032440a50ac019245d284e00c91aa94230064b604a0d8032483a504c0192aa1280e00c938693ff00649c249fd80324b1a4fdc019260927e600c933a93e7006486849f180324b224f7c01923a527ae00c924293d3006491149e78032431a4f2c0192419104e00c841293c700648d749e18032460a4efc019225100ce00c8032810f006404349d98ed605ca4ebc1451b79274638d837906fa27444ead0e313a71bb43aa49d1820627440b849c78396271a4e8c37f06f2024c338810328d208ea4e7cbe506ce0d9462849cd8de6602400248a9902e25c445448bb8cca1bfc9c588bb234d272e3b49784938f45748c394008de31bcc37586f10dc65eea4e2d5f5219d270e00c840323f504b60a1812c80cb013403249c1afc207ca482c2f7120920de0b18836909b033c426413781a604da406c0fb101926fe0268bf283bf00ec0ef49bd8cbe5d2a4ddc6ff2a252276394889c93731d8cc4e497f8cb225fa05bc179016d19ce2438672936b1dac9ca49b182aa06724d7c1552c29201e382880693571bf4c4149a786c25efa484c0f712111d161f2874486830a941a0499d8e766422270c4e12f8d00461b7801093331c6c9d149958e36484a170c71b05c10b9e38d82e685c71c6c171494f89b6253a4c9c295069e5c2a4c7c71b2a91263638d934a93171b34bcd4989840a5c6a4c2c64f2f9126063b193ea92ff19249aa497d8e365c424bdc685303525e63af976092ef1bfca7049758e0a5ba24b9c7632ebd25c638094fc92df1bfca73496d807a58ca00dc6632ea5004610291f4801707b4a6440078846002c3d880ad000e004400d49698206478a032c0db00c9259e1a492ec926f435497d460d809e015449b84790b3e259c0278055126e258c4b48927127663444af92f122e647a43c1894b0cfe1cf4306496989b6253c49b8411261e0154027847b0d3e258c22483a323c2259c4a289531296255c94b94e290f35e9c43c94e2914f136c2b288a692c71904323847a8feb07843fa884c92b71b743718548929f015402885650e6e15224a1c14f029a1d3249bc5a100aa013c497d8f912552476a62847a922b4594bd247eb83421faa487c0d904922414ace49098302577a482c24903c2525a172c71b05c923ee2968c9291f3055c09a81390a7e0432479c451089e0ffc07284cc91db134c26548e9803243da04dd2c1018a030426684c701361a6cb5c4837a37a160205bc0cd016d0f163de8837017600441e248dd872e0f941d54803acf656fc2834369825a200c1b448d7816a08ac04a48c589b61cdc92948af8ed60a94aa348858e461a141e186170bf6221422c48a78e1a142242ec0d310b9228601c80371c8d223639185532a3521863428849090e4da236dc80b0e4a0c1cb9d82fa8ce7102434284588c7f0934125901a8beb3b6476882491dcd17c626f81708bd31cdc38693be8a1b125496f91bf10de5ff222dc28327fa09ac8a380a0883f3cf40c28e9486831c6c1a982e084fb0fbc1d3427b828a050c82a427997662d041b18b56803b05ec00e41ff8e360aa417341d5828a04ba0d3c81d23f221a446185890c621dd203cc67b00ef08d411d81a70385011600c804480e700648fe4045a41e1d52021c66b2d9d00fe00c8051248d00d617895dc803b00dc069963a803700f421183ed26ad006600c801b053a1c6c1ac9782803700d400c801b137a01e41ac803e803701cc31f827d0e06199401a801b003a261494a82012f9a0d24482401d803a01e41a1803f80321c6cbc186ed007e010c022837b0f260106320865104790076039827d0c7e4a3c45b90f5008222f44278079060601dc00d801d03a61c0c93987250bd21d2a020c041003625fc93989b880e701cc31f938b04f901ce039899d0082273c00d896d006a274c03b801d03a609f445f88872e065cfc5ad40798032010c4ea40758b320f62039ca190031011600c83592e7901065668018803f01e477e4019803e07fc48790ed0036010402186db04f248140228073003226044b7897b0cc201d44bf87211e9a2a3c8024045808601142f996fb0be1006600e80770036)))) (q (q (ReplayFast.packedGroup 6 0xe748994fe98cfa113a61bc7030e0a30da7ecc71729693d9e7b3904705ee403265cc2312d0d30d6323975c98671aa461a861f186532c601989e3074132a6665861f0c2e198437e8cb1197254fc6544f11acc61c5c0e14cdd9db24504a554cd38cc254947884ccb99a633746654f118e0a631a728c039007a00dc7284e75acc651e478841ad83ee06b2720ce411ce93cc60648f311ae53f06294827322353dd67718b6a9c8303647204e759c82037406a8e749ed30cd437c426f880609ba20bc47907fa105a7a0c16503f60c725dacf411772185c5da4cc987fa4b8a310c41108f5186631086270c3233224e6c6e113993d7e7af904d1eea0bcc80c4f5f9f823da41778f5e9f830bc417b900e9f172eec5dc98fb1769375e6eb8ba89eab158c4f74f418c3e626a602c6e51809184e047861293c3044c4f04f378bba49d2798c46b09993c8676c87dd0f8651eca558f549e3f608c1744eb580923ad220bc6a307bb11f423c841707b93b5e06c8ed69e3b1a941064edb9dae037476d4f13811644f4ac087dc9e23177c37c41d181f60742783c0f5296d0e761ce83d89d6b012c0238eb49dd3014c0fa80869dcf1a1c8af4ecb83e23b2a524c14b1491331e6638bae9dbf036c76f4ec78f8e1eccb324ec181b640ea311c6290c46186c6644be99aa22fa2742c7930b3d0c36179830c9cdf1f043e387b70f66594424396889c83390406980db1d09390673780d71f8135ce6b98ec1019639ba71bce411c6e3b1a771c49509162d9271bc0d701a238da763ce7501963b1a720c0d301b603347204edf819a3bca76bd44f28963b5a663c617198d38ee0a397d7032135ce06980cd1c752a0633086fd1501251e6b9916e84df251c267409d842202741374edb819e3b1a76cc147032124160a089049da7033c06a8e369da303d409849d78092275a309c0bb0f6e184a767cf4d1c9a3e12004c04d00113b2e1fb95cc9d630224ac04eab849209347554e9181d6133a73ed49d2ada100c2854e778a7a04ea739c0fb145512a633784a89ce319dc92a4e4f828e05e4b2d94aa9c9b16042888e49915a50cca3d4e47807a4d5a710c517140d2f961898be49c371da42cf4e198c86194c2264e1785a61f8a70ad4bf0e89384e06b879b249a1edc3d89651090a02b2706ce7703063e2a16ac71b05aa1be2705c6a706e5382670481e303e207b48044e09a02207848174e0785760b047f84e03a9222372700c1f503a500d609f82f1006a37feb02830a91671ed40c488b29bf31cf42a44df7a79661aa6f7c30703960bea526c1810306391a3dace711499003e125800e801b48ec00680150f6937968598ea50846426a6f1cedd08ae40e26f0c1e903da3fba003c3ed000d1efe3df8e869ba70c5cc404dd1875a00ca6e6c70322a9371e0e589aa9b8b122c342840d08b247aca6c4dc39b86371453d836314c537166e18dc506be1bb4c424dc594be0d845314dc3854a29926e0c2cf2241279e2cc96468bdb1c2c2f642999a3a130426189e711d20a641c84dbf840a176433b865c9b7b43d486482a306c649a2168c71b05a136d69f091ac9b5f136c2b1850a9b5b040ca18488f8ec6125420586b511324634c0f888e8033013c00c4dab828603d415d811c9b530fcc2f24da58dca1bdc282414b8296053c0a88f0e8c9b193432b847a9b47194c325847a80030124a4f80bb00021e6a6d0c44328d5366e07583ff2cb136461db841d023d363e5a38307178d06b60d681d69b1705e47a5432588160c926c2c16b16b9360e0b58b3e9b030c145b14d7b9f060bdc8144d79810a133a6b9c72b0e4e1ca462e4d718b523eb252ccf351e323c3472b8f271e0205ec52c4d6f8b3e167435197049aab51f46aa4d6b94de5f545ab4d5f9f96415c2d490529abb038407183909ab7104434f847a9ab33d2c0bc8fe4945f28bc46491e880170534005432582d60d14b7283249aaf12546ab4c3f908246343cf8c3e9aaf437cc4b4d55a6d605da693c4b3095a021a687cd0f1ce63f340c58f129a1f349c0c38d0e95cb529485a42758c921904137837b04e92afe24a848515892ab65728aad090e2afa647c5b920f9318e0eb8274989f1cdcc2e4bfd9f2a3eb43568fb884ff1924320827e97db2c741b38b0097c32f846478c6306c22ff25f0cbe117da0d9c6274be186ca0d8c5f04d5186c62c6a6a6c36506c22d3217dc72b05f51ea60b584d30f5120ee0b5883a9a8f58f4b2081769a7f1a3c8b79401234a1cac62e4d3d8c62161a69dc58308162d3a699c26325821972517d0d3231a05acb7385850c7a28ba698c4bb263d34be31886cb0b0534b61a2866c9a533fdc82382bd1e6d349e7488f36987f102c3318495187e161a690c1991a4215f42e386c49a43066c50484c12aa5347626184c11411346e0e592409a330e8c0024d1793025362289c72322c2213ca0285fb0a261d22688c68d2efd343e78981891c9d343618387250e99341e47492aa99fb020c9d24285817a0a14bf54cfb93b65e9267cd36d116d33dec06850899d760c41b1836717a9328e1029826993f07f40fd8234992b0b8415381d2920b2414b154c6f81ea577a10ec0eb043a0254b424c65806e03548ed4c5981c258222adc14507d2145c2ad4c3f8b5e05ecbac47b5acaa108c3da483ba6ca18da3c3c6370f0e1e2443494188a2b07bc41d400f83c2) (q (ReplayFast.packedGroup 6 0x4b9c3b4821b044a43641bb87b520a9086e4708f3b080616040b28159012e167423586a9106e414448e84110d464b9c3b48f3106de0e4c10d91af21b2074c52c90549e77247479d920d23f9415682a8a710cca29e2906c769298a575c12f8ddca3fb3cec4708837123a025c2ce84110d461da46d1847b199205941b7921107260864b5f4f3b812e394e909859c91c324743c6876911c213d4715857b0e1a394a784d499012a081c6584e539f661d52470c57b012e167420886a30ed2394c255819d11c20d6418b8f0891c315ec04b859d1ca612ac0ce85790e1a24743c692e706da47f479d9105242a0c64474957f11c248344905215872601cc49088e311be483648187ff11c947f638683750ea9454e5308a6514c629e43ff8a5e9e633cc4769c0d91da53cee3da843d22d93c2687182df1e120e4a729c91d012e16749068e5294b329648fe92769ca744142bc870d0f1a104435192112426575c23d80551e763b5c7299152a42710447f4521188221a8c3b4867d1fd2575c10f8da30cb91c3e4ff870ea41f013ca62809113c13fa633e8fe909e21132906c70d123a1e341be8754a40305fc0c08e94923b025c2ce84110d464b9c3b492052f321ba4399924f2402057c61c84f909ea332448e844aa40320dc2a78bb51f163d347dc8fe70cbe05e482a4f0bae4e2bfc3c94e6b9e16062c73551ff8cfa08ea8feca5902f247ee0c28e6ca3eb3aa47a68fe7023e3ee28f5d85f1309477e0a0814d1ed5474e7c28f650d5a3dea8ddc6ad211546be33e8feb840e08e276dc6412de53b5e76b8eda801f40ec80f90531ef6003c7794f279fd63c9c80e90111ec60af401a400f819e050c00751ab85ee0bcc827519b9eee3d8c1778f6aa293088cb6c5141862e0b82875c2bb209d025e04b85b509e64cdc2c94e17b0d2164a54fcfdb22923eb204bce1729e643ac8a080970b7a2a7a891d5b913dd2a7e70b916c812f43ac70b94f32282385c875883720a209cc354915f153e592c05a802b0052025c008859d03a61a8c23d973f30ed43ae70b94f30aea15e42bd91230d52466c87594a1015d43ae8828e1707260e3c18b836d21d5466e0ce80ef015d448e2bc870d0aea1ccc70b919b153e1aa474891232265466e2bd85751c2e0674073907b1f6a060c752518184be47728b6cfe320f605f47da4fb3ac6a0b3c3f14f3b81d20112057ca67015e29ba73cc17d02f23cea729d07917fa05f40bc8f3c9c2f45b42de85991ca613a427a84fb2302385c2a782271cf25c5c4238ea3976a3f847518fb2a2db394c70b815f0b024d84664827309ea13e48c086a922be1da41bb97990dd21e2c8b6859c9d4705ec751516da33608a48b6519b92c64c5c8cccbb52181461e27d82d2a3073a1c75486ad1d3546063548e1722be394c27a9132a2fb1ba4bcc517580e201b42c04e5386ba394a8a9cbfd20f23374803d1531e55394e72985b50b25394ea888e17200e089c1c28e52a2db11c4c73515f880616ec8acccfd0b01454e7a686ad1e85452666e8f42a00f401c2dd91329ca7394c8a0ca7714da299c53592f514f1211e53490d114da29ac4238a72a00f385c3548273221a44ca70bd00709ea385a789c1411d4a3c4c77c4e17a00e1ccc3b48e16a26742cc894d0410d5a430270bc15f1c56385a891c0e92b72011288cd61b2089443620184cea2072ab485950ff81c6011287bcf2b0d5a3d32803c5750e66401c3c7835921fa0d74a8b83790b2640cc875ca670cc6297c5328a6314f21e1453050e79fb63d0c0bc8faca1ab434c7e14e539ca63f8a819cf491fc605e47da50078aea1cccbcc463f97fa41e40bc8f428beb18fc2fa90072065434e79581791f2941e688c8fc292ff41441398581144210046028339265625fa7ffcfff09e613942788e190df13ffe4e68ffea0ab29c47cf8fa38c3e29da7cfca7714de29ac51c8a789f1b368c23d8f8d0fc5027e04c8da3013d3a4e751818320f110560a19054814710540514ae9830e3e8a54fca9f15d23a4c0bd8f9e95d305f457450d194d2121c53350c78c86194c2244dd1882637446585007849e401a862c6fd2a7d278637a86f313c1317639187250e4231727bacee31eea121c5be505585e6003a784c6f504493c0e0c28aac85cb0a9c172426f84de112a729d2a91e1205ec7294e6182ca0c72526ca5f14ca29844ba8a7891672994530834714f11ed645987b5149a39847814c53868a0d2c6295051810a528a2d9cccb198e19842d98774a09b4a046778fcfb24a33a40bc8cec9f1b284c7fa42d385a61f8a73cc7690bb61ce488a82d385a63fd2734d15715fd2ba60c48e68953f3f3c73c81831f192a265448ae9068e2a7a31fc63f0be9368eac18da2a037299c24a8a6e91731c1445c4b43968a183c5a150198052070a11ec6430caa08f2807cf5f1639385e70b96349957195411b4ca99e723d1a61bcccb195230dc3548ccb1952331c45c8caaa01b0864115865ca013057c08394770fc54016539861714ed3d1e5398a7114d629a44dd8a769e733f8483c81871e8d3c5e32393cc95f31904bca4abf95f22afc78b4af99e7206240c38e52957f5ce473c43fd8d520ff21ced36107392ab63548aad157e122c55343fdab422be2117c3fd07bd086e10d822e9fff139c2254ff788020eda7fac15f26493fc6a5386a52f650e763b4973f26be) (ReplayFast.packedGroup 6 0x105c07080bf00561064c3c421b8032272410d88eb0d5235cc04b8d5526f208bc2a7858d26f223cec7c8a4c91d71aa46b9809726f213c4699421b91d61aa44e48d73012e173c10d48eb9392058c0768063012e27241bf87970f2a1bac1c2864126f21b749dc80ed0d5235cc6aa822f0032153c57f8cf70746523c0b988f331f217bc04f81f911d6286a4e4ce17012e00642a786a91c8228442788a5913924b3c9bc87970c824c5c7a34e419c2e025c9bc854f1c820db40b99033108d390670b809700324de42a786a90f2a1e5c1c783910dba1bac320816519ee16042e784c92fce0d3416b81730bde3e3270bc0190147591405188369ae7100cc484d55a3024bfc8ee4d33b0463ffa664cd3321f52b06201915894b3272480390791c8233745fe4a4d970e2e14c7d8b80883f107c7e84a11880617048ac49c9a0a241e24d4d279132327248fd8f0c92ef00bc1db48f3b1f2027c5638ac118ba25da311c6610cc62ada274c91912be242c3ff891089cf3b4c6b9444b8312061c72b43a18b821312196cf131f010b2e0a381411e01031e1f883eb2119028e2e19132813f3ed47a4817f1d49006604b930926f248c411787330ed21aa4386857b0aea027c06382cb054a05cc19686f70c9e1944320844b09e211341d0990d0032028a225c64f0ca21904228898511e60eb4051c06b01462842165c0972612027c3b487330e1a031c325939d05960cd422542cb812e027c16592e7273a4c2ca9092cd06fa1ed48a9439d8e661d52196c07d07390b2e3b48733012e4c24386809f018e0cb41658754873b522c8f5432d812e1ccc9ce9309013e1da438680c70c960e74196844b8ed235521cec097273a1da439993090e1a027c063832d25ce15d42bd864b0c9e1944320923106be4c2c354837906ee0dd47f494c7047264348a380c914b22932063c64b09ce3b6a04fc09f0aea385a04fc0970aea48c435484c51eea42c204bc097018e040ca18809f018e13d41ce84f91352112a04fc6a91322457c04b80c70206057c27485991992478c35181030ed2258c04f817089d3031c354899122be025c0af84e90b3a15cc6ee92a513dd13a6274878d0f161bb406380970206188c729d4690945188e04b8991018e057c08181290d52457c27a876927125e74114913289d3025c06384e90c4630de4ca81729323025c063810302be1da4399839d01261c3409489911f6640241a08176947b3dec80f82f320a5188e0639561012d0e76063809709d213ec27c87330ed2608c3aa962f073a1e4c31195b50479188e27484fb0df206a41bd8234873b327c32580410df20b6ca3c40c7812e1da4063839d2d9651842cc94c5241a45f21cec097018e024c9088e530b6a56fc1398a3d2cc21394279946b30461074219844725ce188c82a82270432088c1ce46238d46368c896439d812e031c9089823147a45d404996230a9e0e7411783a10c4647f461b8f8521563d34785909f02823c1a8feca1105cd188e78c8fe71eb63f6c7eb8fd5198e188c09f849b12d941566ee9079245a415480381871e1647f43569030a45b1da4a3f89f10f161be2729ce530b76025c063809302e605c40879133044e0db49c950f7869e0e3a729d0f70f1e394c9e389cd012e44b633e912d02e543de90890f71ca748447294fff976a3dd485b4fc191e258e423d4e53812e09cca3580c692ff2ed49178ea8818f025c7e096cb12fe031c3c687691ffe0cd40b940c7812e3f04729859902e65bf40634e53812e3f04b658e5312fd3f067e08599012e462cb2685b5242248b49af9198a45b493c4bf4fc1a422025c4bf93c70b3a05cc8c5922d249e1aa47e0935f25ce28f491cd055176a3aa47f3922f830a3d32916c6a30ed211ecc3b92050e720cd47ff497f812e25fc0b95051a30606148034a3d8b7a20da4bfc97f0b7a0db42cc92050b6a153c51e40c7a40a4c348f380c700fa1a941079566947b5dd4423497fa4224144354915f0b3a28f40b28e61069a0db49de859312fd28f6908883714793da63c68f68a4570bcc81352118aea4842911c0cd01a6390a76dc6f909ca3b6a90ac3352e9d484e0c28e8685570aac0195211812e1ccc9679798955b2ab470e51fda0de061c7a14f0ba0fe061c7a64f038e0a54fa74dce9b030a3d0a10dcfe31d4a42cc7818f48812f025c10d85bd0b7616d478591fd0f1a15d427c84fb09d2493c86387690df23fd416982cf054e466412d973e9f7f3f2c7ad82f31f7d47f610d85b5012e15d487b51afa49e3d1a87bd2051e63493c8cc4f0b9e62025c10d85990b7a16ec2da854f20663c2c1af836f06da4b9c6448a7714f229b45358a6314be299433086fd0e46134cb7b82a314c2514486d8a709e3b481478e4f0ba40a153c78583b51f1b40cc7a34f3b8d5a424a798c575043536461fe8ea91fce3d346c88fb89e4302c44f089f09e1305e40c38fa493e319f410f865c8c7f41e45fe863f02f243da48ecf211e99238634086871625112e61c84f90895086e04b859d0d461da448e878d11c245d410d815f187213e427d84f519923e3486394c50895086e4709175012e167420886a30ed21aa479d84031f8216040ac821b087a55b421f89cd180a3c2426f811284371da448e878d11c245d42ce8f3b08d6100c2c0815904361b8437a86f313e1086e47080970b3a20dc48e84110d46))) (q (ReplayFast.packedGroup 6 0xe5c1d483c8914322840248e7b1e323f9c7e18fd5027e22b40f780d526310b2e6d182cb028206443ed87dd0f9a4894b1b812e90bb18fc803885d01b23b0242ed1d30a2223aa165cf57059621726d1ce5f1b4639b242ed13f10b9368e0a080fb0fe604ba6cbc0fb2b2925264b29889129136462948e108f230d3c0b9401da26600742b185650d52526c74891f11e61007600e85670f2235dc97291329aef4f94bba4791803a14b42b3879125ca195a3c8d1330aca00742968d4327ca1e426a1c5630d52261407291f1099e493c1fe90c28f2300742b384e725161e4200ed133003a159c972401d803a44ca196d003057a3d2a00ec5670ac6159400e8173069a449cbba832c803b15946a184f9213643047f18f8120823a947da83f103de00726a1c5670ac640cc196c32d249e350a6b9c46b1309355608494309aa3516477e4d4394e23e8c767432d88061aa4748910d2eea03941964d338a5a195a66cca7719b229e266eca7714f629941958a6299b363ec539400781ae001a153d3c5054d29260a38a4899531d8cbb24c9986c235425f9c14117e532363309834909b07844264137830a04da63ac13f297924766d1891c986304fc7684c1182b6335a511c04f14452bfe36c98b8814f198c05345218db21482574c1452fe51fd602587f480e7100c0394ac180725fd255fc6ff28a1263e390898e8a2b037428a405f8e02017a54fc7052859296634098fc87ab1cf41ea4a4d865e0e42274cd4309d2365a45cca6914f229bc45c8a60947b46ec8414a2b91e605ca50dc21b220528467eb88351fa9211e22a91f107fa211c754432d89ce0cb24f8c403139f03bc266432d865a3f8a4e4d0351eca0bc4817498581ca643248ec6530c9611f2479c76b27a9114633e8c3508a123ae45687cd0fb63b6246bd09f1e7640da423c7b91df920961258e808f233d247f1903319ba3ed23bfcf4920b641047c090871f6a400407b82bd14551c2606b8ec68dcf1ba437389f08caf42d4a4690428bdf273c2f78c9906c231d22f7c9cf18211646320864904d915f60a3811a89d305e46bb4449837e3f6220bc0db019a3bc2169d0c705a6191432b8448854f07cc0ed82a705c10e868bc86b4835700a40d58f8884af03949a4421b9fc63a940bd8fb48033006427a877e82ef024c0818176814710e45224097862e0e4a00cc0a3074213a404b9379003210f410d84470866095caeb84170b2113a600c83a10146111c10d80970866095c9ce83770e660dec1b684470e1203a411182df09d213cc2bc804481470e8400c809726f21aa405192311422105c98095d681470064051821b074215f404b9379044e03a4a35854f09e245245da88470aff3f9c73c8ae91e1915f610d80190bde15fc2be91228bdf025c984864100320e8410d82270e12164a1d0c019043603a404b93790bde47941d08019043603a43b480970bde479437486a311ad17be2f780190436028c04b93790a9e1e4441285cf0872089c8a48bb5195120962f787910032086c11392e7012e4de4051854f249e3e2c5da865f1e723e7a12bd2ff04ae5a9a3c8c097043617bc00c80a326f21aa46b985cf04463f647ff477f812e42fa1d0c3a108722bfa1d0ce692ba9086e3c88019012e4de43b486a904360e848f286e9298a105c21e8a108743086c3c880190d5251841d0877f0b23025c9bc822f0a9e1644479477f812e1dfc00c80a30f22086c35483a1012e4de431f900521a242da10dc09726f244cc201821b1cd2209210dd1330806025c00c87910146086c9bc93012bae23ac351891c91d7025c3bf86a92266025c00c87910146086c20184c926f2153c475491db1ee432c05a48eba06646ba384c709219d1e4604b923100321ccc984864b273a1da435485ef07421e4427984e528fa485437c43a1887a0e823c8c575012e48c400c946101463b5c9bc822f273a0db43c88a9f14d2122c5374791b1f22dec5a8816b1f6d17be04b9379246208bc00c9461273a028c354836d02e617bc20180eb0aea1332274c4e9124117be81998f914d1028e051809706fe4e7400c883706fe1e543cb85c30c824de436e939d044617bc8cc477fa2c605ca051c0a3012e00649ce837d0e66039c0b19881033912860fd8f8888ef32341a28c3084df034406e8edc801f28f4007421b84e603ac2e740198032086c137809726f24b9c927858b106e48e2137c0972602086c3bf826f08ee173c25392ea88ef1dfcbba826f04361aa400c809726f2493c980827308ee031405f93490f2210440158aff31da3642137c77f0436006404b9379249e153cbba84a10efe5dd410d86a90032025c9bc924f0a9e09cc33e826f22ae63dc7a3477f8436025c00c964529261e5c1bf9132894333647a344778d46261210dcc93012e4c0400c93790ed21aa410d91e52c8e1a8c36e86ed0dd20db4475891d06f60ddc17189c90942038cb5880bf0f6a191c015987708ee28443bf49c9812e086c8f286ed2c8e24741bb837b05c64de400c930111d60db436e86a9082e284455f877f8efe454a48ec09700324c0410d964723ca1ba435187690d5227245088ac10966247466480bf00561bac36e8677302d247604b937900324c0410d88eb13921aa4508964706da139c0b99033200a24747f049c9812e4de400c9301043623acb23836d02e62962475c6a32c8a) (q (ReplayFast.packedGroup 6 0x307e104987487131dac1b5828326560e2411a8f1715f236fc0d4498d8c3e2632544c88b072511de544847715120d241a58c1e9b87053c7be4d9186920bd26c6c293071d35e69d8946a8003527c000879b0f76000ca244d778b3e42fa6b9cdc305c5354685c8f810a2e429a406c0db101933d637585048f5f1ebcae54c83a0f631567f181891d49312e7f181871e91309652f98ad14f5305667a8bca97a70d146414aa398aa314c551836517a52a965528c250692312a551cc5318292a366108a8d15f60d1c551499f933e625a697c0eb28d533d65a3836316b91f463e88bca83f307e40434be997d22c12679c1511d9533c667e97e71af20c72287c20f06d6143a676d3e90dda438a674d22116c131ae37e941298172d6c635889318152f6e37f874a94ff29fc5ed8bf098e331c45e64cd98cd25a5225cc4bf0972021a663c2070065184e0668612993729c453b861114e531c6c548b609827304c9138c9a97e71bf49774a33968e2c545ae8b2f17920d844ba4a238162374250dc32b1681209650d88250492093471c4825904a38fa50dc98502fe27c64f88249049a3ae24f8cebb04963e424c2ceab1e4a092c757409b81ca026a45cc6972e2522867bc8f850bf23d8a168d0a9218617e481442af855e0b447f548399d6e092c7b147eb800a0fc41f28e0e8fc7008c0108171209a236a2b8c04f00aa11e22b7c5710ade27ba310c6990c411f465ae8365162919363ba8d2f0ee512168b991e88753463c8c8877285972dc42428b82815f33d46768ce919e21fac679401d94a628ca00bc01d015e08842ec85db06860e041c289871c6a186400b82cb1c55005e002803d0bb2176c2888db31bd2367471a8e1d03d6053400b8cc7092a0ea46c88e3085971aa44c3854f0906100ca4e84f52be617642ed8e5910720b2a320d2bd04b102be1ae80ae8a63013c87f447d8b26086a1e8cef91f023ed4a2c8fe285030f44019426184c24772061c2f11e6902be140801d07020e141bb80c30ac6159c23e8227015e013c6ae89fb2692164c859821b203502be22a85110b263f8c82d90871d4a3be4b2880af0f7635dc3e88bf31f0111f600e85670ac611f402789ee88fb030c208801d0aca136c1c282810a9e14c48f8847d0a5614a4326847b19b2461c3f1903288fb030c1408411003a228423e4531803a030c2b284db08aa0e14140851109e213cc298852d0a5614a45158d5b12c643a40ca453188221154288847908fa4dfc298852f0c8243a45158195976a16ca061c01d06ee0e141c08281032a089c45c8d5d009e158c2b389fb018602642c98a1a917300740ca8227070a0a0471b8f751fb642cc2a784f51e863a6c71d82b1117106562b1801d032a013c8ee856713f50b4e27a84fb09f20b4a20bc98524f106562b1801d06ee0a040ca852b082e1e4c450c22730c11f8e1138a2b09ee114a20bc5a1032b00741bb838507020a043f1952d0a223f9485a90891f063bec82e841723be2fcc3e687db032a122c5bd8b8717125164423c66123ad1f8e00e815900a227ba2d9cf851fce35447dc45258cc25ab4a76433386a205ca140c567003a0a0411386a9080618041c294a1082210742d990bf0a4a14ac6b98469145627640b986e506661f8c32e86752eea159442345b3850216cc292852b09e628aa2d9c6a9003a100ca50860101e23ba48d18565249e2082140c5b32a2216cc354801d080618041c28277068622840af82809143007420185b3070a27bc113821b11b50a0697484830a9e40cc1408a788b671aa400e8403294252743008385083a03c42b2856709ea3ba48d1924f11410a063308775117e230442f879f0d6a16ac3418bb2818f1a0c3408bc4817732641b38b04803b02ecaf9801d01761ba46ee840309ea1aa4a4e8d8d000a17642ed86e10686153c73480c71c6a342414083f113e216cc70b8d9c93e33594a578d48818f1aa46ee8403293a13c432586530a2214b46388a23299a120420e89f11bb238d46ce8d491c22051c0634e698d5202ec6ee8403003a52746c685d90bb60d0c2a7856509ea39647e785b31c6939662ec85db07fa38d272bc2bd1fdd362e8708249049a3b526a1d02f1eca3cac01a90349a673cfc74b817f1f4d1efe3df8f2a93230f5c6ad49859b163eda4bfc0e522190f261cb83e507910b46168963e90bb484c79540bb90ba159c97280ba859716cc7f340bb803a159442e84030d525274165910d098a0324072845523e2261400e84f10ace13d45da85111fce02ec4bf85311d9d261627893150b250b2e00e84db09e6159492782cb145614ac39e8821976a430a165c01d09e6159c165852d0a6638ccc1642cb8d522174201801d0aca527427a841d09e220842738511059522865da91f4859722844c882ca9043493c20e86a90a2226146b9846723e220844bf8d42914322847ad49919322228472c485d9a66007472b86570a56149466d907909e613d4515885c9cbf05fc5fe4e57803a460c32b852b0a4a474c2b284f30ac6159c27a8a2b200e2ff40bf8e4c9ca3594476e4e41b0562f32456c8ad078a1f4a70bc3830ea9208683c86a9130a115450843a9809a1e8c03487ad10420ea26d1c1eb03e238241748fec81773aa4855909f1dfa1d1404594bf0175031e06381ef01b20134728879b0f4620cc3d683a9213923ae3ee99048753) (ReplayFast.packedGroup 6 0x3c12791cd8b206a402c1278edc83a31584c3297f8806b00d40e84e578c9249aa6a1cd431cae3caa782ce2d230e40ca20acf81204e416c82084151df1342e6bf817b1a153a7e1f483ef21193a367d8817b1d3d39ae3b395f3086303a42184e6389b63eca725ce4b0306062c7824e4b9c9606047314e559cd606040c18e549d173d9c17882ef1eb939fe38695449c0f00f401d8ffc8863383cb95439b88620e6a69cc52b1fe934de0fb882899d715046274cb9a0923e640c18e8a861f0bc43a3830e95d31c7c3958ae897cf381c0c38f8697c33a3479946cf97c21b3c2d74aa38bde32e455146cf90de2f9c2f790c90dfa1b3a65cc30719d530ae69b8a571a7232e260ec5a91f2d304e73f8f23030a3ef25f8c04718392f9e438886f0f3a43243b986cf97ce1b3c60991ad17e13076126932097a730745e98c2a9f8f087c119865c850315c414084789e5f1b74371854698d3104ca68414d840a053411c4ae98e4e31a2524c04915d114be17887e68a4f14bc29343f587ea3cbc85683f1211d0fd61f983f4829b4ff48a3826a829729240a5814c9e2b020c09441d183a24184823874720c50abe15786f8829b3f1c0a4814d1e290fd61f683f521293f260f9914722d13cbe1f783f721212a06540946a9e37574c6c44f0f80de01b418e4e079e0a05f478742b99c0e3c6c15c8f2e835706940d54f9fabe63e7a6d4c5a91b51311e10394ba97b32f646234bff8c2e187c5ff4fc589b65fdcbb44ec59d8a3f341278fbc9d1b3f240c28e8c9f67150427a85469f2f0fcc02e4f2d9f2e3cb40bc8fc4985730746154fa387f61332462d607228623123fac0cf0fe93e7e104867b15f23c5c32e4f71a0e6145c7b84f9d89fe1132707c219297511167078447088a141a7c8c509085e142a6fbcdf71f49383eaa280951c1d3d6e0ad932480ef19f403b4e0f93c6081c32e805708665cbc2834df7a4023cf26a2c3fb2d85343634d8205050e383a430c69d0e722182672c5531a1928e630b94d922f63232455d237147222ac3189840995310346fb4c9782d2180a611c29f060e0b0c0d88992983308241a78ca9287a5e84c3a43e1845e0f8231dc3450c752f665e38c1917b235146114c5389a6260253fc34b151a0d1453f8c53192e33945ad4f0b8e0234326a2c3491187230c9394cf99a8a134c67c463b89a60a840b5863a97ab29fc1a5834917a935166a291d4987f23344648c3f119d3bc6903958487631c2c1d8463b8c76561272bce57205d383e33e8e0f047539c61d98e709db746dc5e34ce58e025cca3b2c7290ec9333eb9698be985b1bf43828c2c87c3482c1f04ccb8dfa536228ec3c30a3932a61a7979698bf12ec337844e953f0a7c3348a9e98931a6c4354c2fa8524f0461749b98dfa26e2540c29331c126e6624870519c9268e1a583a892f75dd4ab0821a8d930d1436447658e3e1cac62f46c98e461d92249c6c909251d267e88e9502f63e92396cea520f6062c7a446d79996333a367d22118251aae375850a8c5f1bf43a4432784020d84193461b8dfa1c8c1508f5b27810c9e1a484d302d6069c193451da2ba093c9fa44938daa1b3c36b8f0a891308041b286910c5e19a4249445fb1e64594a1443bd86923b6a101c6610dfa185c39098c7150222fc45e888710be213cbab85fb0d5e5d543a481e1077a123c4d140b987861a2c39685d709a61034778886710ca2124443885308be11644bd8e650a3a148c35584890c365b444dc8ca90f76080c05c4f8d90d22304a144f8b890e29627bec349075136f63958dbc9ef30704c7f4dd38e6a374a65ec3a3304632f27adc8b7237e22f43af84d32e8d36f6151834906c624f66de96dd319d1d96269816b0eca6142159c84f0e02197c30f82b3127930761a58349183921de43b8ce29eaf4634c284f4b8e2e5e4a36dc29f0db534f60b58d3d1e713cee79d89aa8a275d54175851294074dec50189949e8f549c9ac4f3bb0a65d5279cc771116e46fc0b585870b0a18f436c98cc9e6321dc3574f258cfa32e42264f138d3e5c8a3abc6ed0ead3c2e31d85889e0f1c1460644dd89ba4e9a38cd39909fe1c623b2c2a10e0218ee3b2863a9de305acb9a4ee989a65fc24edc6fd13b65e9a771c70327ed1d6639a870b0eb13b6e31787769da31a6476897ce9aeb35d46ca4ed7ab763622769cf3d1fa205e47d24d99a55e3f0a6a2c62d0ee9230e8fc88c329d934166cc8d45030a3412768c9e51d9f4784adc4d599ab23eda625cc4b20f53b2e27a907a9d8f13d485f4ec197fa41e40bd91829d7715ec2bc89fa9d730a8c8664415819e1052757c6990ae23abcc7686c49d5f191c32786ba913b0d9c44e49d58e362752755c6e30dd61d52744c70326e507467ce90471eda418c0e890129d073a24796817f1f2d00d683f8f3d20963dcc94381f10069368e6f08da31fe6079c8164a3d947a40d272fd0071cbe460a739d0871f02416c8208e731f6920964128e82894b009c2524e9bb1d2096a692c08b1a493a5e01c939b12113a0691180cb1d9139e614a97ce9cd32e945aa8347164d368e0f78da29c3300141d18e189c7f358c16a82349c77020c03d84cc9a3319f49898d1908990b2e77182ca9ae335c47c74ae59b7e08149f1408f95ca3f92046c08d011e390a35cd2c10d721adcb594e3984920784a384e0f9c6652ea6ecc2f10259)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e34169821b0a8205cc27a81130bbe176c2ec8e1903b6446c0a5958f178e31045da8c9085a71da40b988b92546167410d814b8a8213d41e3811281bb003c0ec817301ba052c2c9809e829703742d0800f03b205cc33e97a3029601f425589a92ee2038480683791cbe34ccbff87d083b30d7403c93c30725052e2d097a301ba167c00781731352337c0ce806d02960d0c1bc81731a6626a40c785a103b2120c23597ff0d9d076672f8c14829726a49e1867d047601dc105820713fa3e6206ec59f0b42003c0b9854101ba0d740a5807d00f604a401681af0b26086c1bc80e1105210520d7c67d09563e4c27f97708297003c2d0859f01ba0d740b981b7072211f40db859f09b6150428885a108aa05cc20e867d08225e8c10d84f507ae382c27f85012ee211ac88d83c71422152446c8d0b0e3a06549898d2c81bb0e4c57c82351e2e4f0c0ad819d25ca04a4070847b005a14ec0e184ef0cee196411d403382d62e8a007d0ed029605cc169800f07061384169800f0706052c0b9903301ba0dd424f8383087a10cc0d786a5029600ca0d7c6e70f2500ce0b9863f1465003e169821f045a052c06e876902e611149e180e71baa0de466f89b1033a53149028f1d03b23b6c09e806d02e602c486c88031b46003c8e08507035e0eb4019400f893e1da4a62844314ae0fd475a8d43001e3c9c519826f1c7228f2222c2d3029603743b4817307221e3c22284e18b2640ca222c21f046608b40b99033087a52ec3608fbc85a70b4c222844781ce5f12222c14b01ba05cc1c7916d0f1e164c8b68447087a1b047f942d3829605cc7f5839301ba0e2c1b7878f029605cc7ae80e7033a01b40b989b10162278420e813d2bae337c9e18769088610f421994bb185611147928301040e328c38b8033072a368c1fa8eb5001e09bc9ab906711ae30820a5c14b266e1404a88414b81ba052c10f82d306ea4cb4902802d004e137c08296572e423ff4aeb9205045a0d0c86c849f09c217d458a8b1916022ed4470912919a51386280843309421674bcc86a30dcd128639d8ded1395127eb5a984885a7052c1198c1101ba05cc1c8878f0f1a0b4c2c98f050b2630443b481731c563ed4b958d6b01d66402169cc11043e08b43b4826d18221da471591872e5e52147f190411c0e416c85c893f216509b627a843d297655f4ac78bae8297304406e876902e60e4c1c7932d0f1a009c26f97e7016a19f4655916c81bb43b406e80e7033a01b44d88cdf2f8a30449e1859f0b4205cc0a58379045a087c2508fbd1db61dfc131c0b10886136c270925107ae00cc36f86e5035e530c0ec414b81ba039c0ce806d1362337cbe28c110b3e16840b9838b1eba164c2218057016213849288e0b00661b7c62340dd84c6167c28885a108aa05cc1ae822d0466087c16984e92066164c221841d082203741ba849f009e5b54aeb847504da2844a59814b1e41127e0b985a10466087c27490330b2610f4873841d0b3e136c22190d50a22115480997ff0a5a14f4a598a111b1618fc3bc8bfa81bb40cc2c9841d0886167c28885a108aa3ef41c8835f01ba11d4a628a110297352c0bc8d7e81bb3db46f090d52066164c21e90e701ba295c20e84430b4211542cf805907a214b40a5863f07ea127a274d2a31d9e403c2c98029004e13a46ba8a1885a7098c1ae859f0b42150426d84a11e66404cb2596d508d611d423886e705a61522809c22d0a2211540b983d12ffe1f4400b83d71fb20652799c35d0b3e136c2a0822d0b4205cc1af83d12c965b5423a84710dce3ccc2a443d18a2211541e889df8a2211542c9843d132243642d98bb50dae2f1c5e58bb70cca31aa250c6992f9d098e87685a102e6098c8b68593087a5e8c7f94263871e0e4c996815d004e277c06f95d704c6128418e49df87264cb4013815d0b3e0e3c2d0817322da164c21995bf0166382c23d83cd13be5fac1b94cab89ea05749938caaa01f0a5c95180b48c37186c5e3500d876a01da7fac593249e01da277c105005a579411a84ef1e213a0e8b680571fe9386e11580e91c365cac9e3900c8c372e4c30d8bc8927f0fcc2d4893f00150abe3a38bc68227164c28084ed0cfa041c157403393c600ccaa286e50225186e5978b5d0c362e825e9c15d063911de23b8bd314fe122c8074e4b98423a2c5a34df99c963a0a1ebc3d71bf140265a7832b16711d0e5da8bc70e8634b2802cbb520072f1c5a38bcb06562d72696cbcb162a2cbc6968b5c88a3070c2284fff976a28ca655d32d0a0200b408286f9222e32aa7fed7e701693fd670785928cf75a9418e454789b658845108546814357cc33d80a101293fce31f8fef98423b4a487c2f7121d3fb68908e7a9fd7164c7ae4079a1f201e27f0d5450b253cb60b58b5a97cf2f9c7964fd7a09e3e3e17b90109cdb39b4bf28f8e9cdb05f40c48e6c9fab3f2c7cd817b1d1d3f3ec2d872c9edb4ab47e54f67ad8a39ea745ce8b1ece3db417990129f9b0d149624fbd9c6a645c3e24f099e1206047c74e7b883e112e2258e7b03163c627d9c22713513c360be8f0c9f330ed438b850a9f0f1b9426d97f7227110162b183cd08093d767a48fb5030241ea76dc5930efd34e632b8eda8a5f050c297414d80b605323bcc5a92f3e3ec227dc76709f613d43bc8d389b3f352c6bf81791b3d3cce27a8f059c56) (ReplayFast.packedGroup 6 0x2d222bfcbaf175a2ecca6d8ba88a5f30441048295067e0ab499683928a07128406e800f035e140c22880e719be082419f86e50dee5512295d0751e8a06047d845038b26110e06e84a1035e3d74608916c880b5f9c1c843378ed634bc104948481bb003c0d780dd069e039c1048cd702c65e849e1985b012650c4b7e82ad0222551438b940b03860dfc7c440dd801e503c0d7800f01ba0db419b40dd835e003c06e8337869e4e4c087943081bb06bc049800f065e0cdc28196c52862164c22192a52dfa36b42d0859f021202cc295837b01ba10144f7452b87263e240fd8f108a0706bc27dcdad189510ee6848d9d02f635f20d7c1af001e10ec87744ef8a024c9221dc1af001e10ec9e1837906fe52e4274caf9046a3c5c8b381c289570db4a9c443b835e12841fa435786ae1c943958bce86af2d2438f8b4c866b2fb459a426dab5a33bc6c4818b1a5506be13681af0dea1954007833906a238ac2c98e190c961ba420e8793000a16842cf845508c6144441a8e1084db06bc007832f2bc906be00781af06ae003c25084ab09de06bc9e191bd30b65bf49528593276a09b44f482092816516c37b8f9884db12841c581af89de46f4255918b0942003c3b5837f06d659e41b68335066e556c2d084e708764bdcae281af0cf21044136844c835f501cb618713035d10ee9e18ff484db09b421d44e789d2139a277c4a11fda12841c6800f094212ac19b90ed2dfa164c73d91270a0213fc04088d90386558a274c76b06da0cdcb5d85a089cf552c2c944e181de446a255c4a11f9e320c250c34f001d127e2978fd70fcd11f682d90b90e8e430223dd3c708f511de6b88fb0873700a401080270416286204acfc7012a0e6a239c16b16bd114e80e91ab1eed11467698f091e1a3c62227cfd31e7e05e47d3444993e22614124824d02f23afa0aecaa502ba2f52222c43d09890f5e6c78b2e87a310f488f426d88d2273a131c34b06922c7a0cac349169d05761b28ce906962c7a0abc7c31b5503762b3816680ef3dd45d6403580fa0204ac9400f82e6003c01a838707020fd4007803507020e1c1bd81fd00ee2f4c902822304560a54a03817322da164c86c857f176a3fba03bc59f0b42003c01a81fd07020e1c141822304560a5403b8157063901de0b9916d280e575c288845502e60f442c987d1087a43644c88194806b09b400780ed1362098c03b920502ba00d41c280dd050644248768e4b02e61cb46fb85931caa29fc9278c3317b1098e0b980dd001e09b41c280351bf201dc1418df71a664374551403584da003c07689b104c601dc902815d1b4e337c1c280dd02e60a0c111910907ae43b401a403380662d7a1ebc6a30b36386a01ad1bd139e392c23b803484c709b400780ed033a01b466f89b1070a4f0c06e815d02e6167c2d08223043208ac131877d266e39ac239895a84c73d747de82630b250eb600b801884db03740b989a900ee0e34113800e81bb003c06e822981da06da06ec00f00ee0e34113815d02e60a0c1ae822904420374902821b02e6164c86c8fff1d523f9c0bd8fb881bb15040b985a10b3e115428884db043613d42c983d709fe436406e977080ef05cc007837706fe09b48b6807706be0574141822304560eb422287690f1e3ef42184445abae08ac111817322da2f9c2d0859f0a5a277c87c8e6b0d3e1d0c2bf43ad82e601dc1bb837f21ae1da43c783ad1d0509b6007837706fe05cc13683f4886b38340c4817d1ccd09b6007837706fe0a0c10c83730ed21e3c13683ad845639ac3be426d82e645b4136859282bb0a5400741138b3a5ad42d0407786fe0ddc3da400f822601dc0078173276a26a2089c0772fce01dc0ae8541265a00b421a837502260c740ee8085240a55ac1c18343075a009c0078173088a11248fb8ec1017e446c26684e70b363a8c5da8c391dfa42f4855801f1f0a13fcb69909e888b0c0cab58b4723ee0762089c077086a0e0c1a183ad265a137c2a0800f0b3e111497384fb19e2167c2d083d702e63b0408944458b3e14442d0845500ee10d41c183ad265a137c2a0800f02e6086c27a84ff0b260f5c33e977108d616ccc119004886b01dc0ae93b3001e10560b983f59cda1d221d6ce7905a71a5c34c85a083b32c545df89a716b906be88e896282272efc5e58b5d145e2e8206ec46b032a400a03bc00f02e6076403b8593013e044c03d807d001e076403b859301ba1504094802d035e03841698379240a075c20a42d38ed20e2c3c684ee835f05cc10d4113801e076403b859302e6027c00781d900ee164c0b981b7043501de06e800f03b219f4089807700fe01f41fa81af01de03841bc8435249e0eb4169948f0a561e4a1fac07d0cfa0e4c78b80ef1fea113a03bc1130cfa03740078077035e46f466f8dd506f2127c1fa8435139e166ca4a9798886b3e4ca498433a8c616721fac49f19be46f49e1867d0ed2493c1fa82d3075a583c68c90fa87eb10d44e7859b2f320f1e36e86aa875b481416987930dba1bac39d8f910a16296c2ce42d38cfa19443c5845304725e6427e84eb28f212820d7c00f022605cc4d440778cfa0e4c11d93c319be0674105820700ee01b40a5c9e31f31044e06e800f022601f403d89f3025206bc01684df020a16744e585010a061c5c228411381ba1da400781d902e606dc1c9839106de)) (q (ReplayFast.packedGroup 6 0x16ae4800507461764c958a8a80af02bc19b80570026048427a8061044601cc2ed8e592b1e2bd45e393ff324229f46e581cb15310486057833700ae56d403980050746176472c829511ad02be057833700e6015c0a980130caa1bd4007812105c2088c10e84a3259e10ea090c0572b6a004c11e89970d8102be19180130c861b84867805700261774360405782b20cdc00986f504da048419b815900ae03c4057426d82a61bcc37082951cf905660a9833700260c8c080c0730dea003c136822305cd004e19b8385066e054c039850300260e0427a822100c301cc00283a30bb2563cc958aee802701841998012815f100c5064061866e054c16b8227000a0e8c3bc8013866e08840a980730a060b5c1438ca50202089cb8f829100c21fac3778005007a015c4e1813d02b2059400989e1015e3ac43d1410182a601cc28181008877018427a86e90de6167c9f28548866f0cdc273815b02a64b94267833709ea10ea2eec153132e1772273c4cf066e195432195b707250cde2678057066e058c6b180e72c290cde267823180e6192c32186bd066e08c413696c51bba1d0a267c15300e6140c19bc0730c96190c35e95a282a7054c2db8e3085af01cc3a495a282a720d47dd815327ca015a0a9c7d102a6169c02b84e70026511c0398005007a192c32a86430bb6177c11e95b52262133c19b86bb2b1e0b5caba92171c490cde26784e70026511c002803d066e563c16b92168fcf36740c48d088fa3054c02b899700e6192c32186bb2b461b066ce8dfb02fa35f221dc6550c8656dc360432380e6040632586430201054ea2385a70ba21f9c02b87ef04420e043e8843b064638dc40a81532836144429e86ef000a00f47138db31b7637a240ac221102a133ca238005007a563c6d892171c4d10ee3f380570fde0e0440a82210fa210ec0028e1d1a1236c400347ef8caa190c36095b504711f9e3f380568d8301cc32586430d8237aa3f3c0730c96190c11386c11bba2f1cac782d92fce565a329c06d00d60672039c98700e60e1c46c45dd9c32164a298c06d0fdd0b5e16b81f103ca36da16bcde703c63722039c073130d007600283a30bb2176cc95801c80e738ac95f84f51c5624fc2ef82d70dea256c17382230bb655ac32186e1257e07f40b287e7000a0e8c37486530a625574039844c8a6324fc2ef85db2ad607f495f81650fce1ba4370853101e201ce0398a21130914c695f85db0bbe55ac49f86e90dc2227c6dc85310bba24741ed87e70c96190c35d85db14a62ab457949858bb6294c47b495b8c860b5c49f95c90dc2433c3f3800507461bd42ec837b281637ecc958aa0927f0b5c1c988d9862e0b5c571992891af64ac57642d7930e176c2ee92bf0aca61dc16b87e7000a0e8c2ec8e0514a664ac575489fa57e20d62da8e308ddf20d457b8d3485af00141d186e90de61bbc2ec86e103f60b5c73a44e79bbe139a3e8c7d1195a364a41ac04d008e3452006c3ed00191f9e95f87e702c664d4a019935257e1f9c41a8cdb1ac520d63f386e90dc2385a3f3c7e711b24afa3f3c7e7106a09b411896c51be636540c38d40906b273441a8d05106a41349d092bf326a1594374864b1d0920d695f99350fce100ca4e83d10af63b423f3c835257e1f9c27a8e28906b4afc37486e10eaa1f9c41a831711ad20d644f87e79c6217a4c9a86e90c961f9c136883520991f9e37486e10eaa4afcc9a87e7257e64d40b9859d0b3e467caeb891c8fcf08c449f891d0fcd24fe3779529241d1f9e374864b0fce168a46cc4f51c55235e27a8d00913f4afcc9a8005074613d4c3990c72c96247241ad3a11d0920a618b9120866f0cdc6c947e786ea1e4a3e8c151029e361a2f8d19516cd139e6c981451a9d133e02580491aa50cde67f81891be108c676b95bb1ace0604695421daba63c6c67781831acd07fe038806b099d05de14a8177117217c20bbc5f10ed21a5c273850302ee1a7c8b64177801e140c34b8177066e61120bbc6970ed205dcba781ff04465c4c118821c8be30a5427387d10be210f436147d18be2140c007871b0ef6164a074c0e91c1e63923e2cb850beb17d459d469f81d610f4c7245f18a0645b427381731b5a140c007889f044626643b594c5054a024c38d85f10d3e5b142cf85a105a644744b186be8d3f142467b81650d3d1e2e6098d0f1d8a093c75681851c791dfe0b994692275139e14a850307ea140c273838e8efb2ebc51286111451139e27385031905139e27381728ef3164c9d090f102251d266ce8d49030a089c68447438bb2176c5df8e3505362eda172c1f305ca074a02dc05b24ad1c766f096128dcf55a44d446dfade2524423f447188e21a6423596b30d8114de29f853713291b3e20593908597420c2d4908480ef0b2c03b46ab8dfa28e234fd1350b0119e68cd82f11f1d19661788f808beb2d441958b8885130a2463145f38cd619bcabc86c28b673a347ee457f978e154c5c9452f968e5dac5ae450386b2003a250c9e30a1111de2c9867d1f39003e00784a12be648742ec85db1bf638d43e2834b0dad003e00780dd287606be06e800f035e110e1b690ee835f128406e800f088606bc281852f239252e46088e9b0a821dac27a90ef04120d7c19f86e50dda0ab427f84ef265a020c1c9949d04ee088c2f9857f08ee4b140be93231f7e) (q (ReplayFast.packedGroup 6 0x112c4878947b13e5fb46d0493f86b233b248ec34d1331243e1a68e7b08a2462c1a98d78920b2d3c5b48b3927922c1a074c0050d2e1da407486c291df00143b48f6891b32c5c58692f51615136626c8aaa91af2af455d92f5154d227e55a8adb25be2b4a44ecd3f234a2b0a0bdd86f02f51226447845f16e62e8c58b848916bd223e5b28cd91709133e5e88b77166a133c54f8b4c90c30d64bf1483597322f445e78ba716ee134c37e8d8114b91b4e5cc8bd1174e134c369482991921e743d08c2e85af0b5c5e84815928e46943488b128de7049c0b345dda63a2e6226ccab926ee2aa224cc6fd29b222fc42f8849108231346458499190224dc0538bea89331bf4a6c88b7219222f46268c8b0bba4e3a025c6fd29b222f442788bf10be1984c7d89ab14b2338cbaa804b03c2126437943058b2e4bd4568417b85fe0c140bd8a7914da29dc53386410ba2165c97a8a6a89af136426b45138dfa536445e884f0ebe1a0430b851313551fbe39086428fd72d541958b3e8efb5ef459c45f58dfa536445b91bf219243943be951f0be91df637e94d9117e2104214871f116e43248b888bd109e217c4438661129217745a298fb135629646719755309e12640a88e388ef32cd45a684cf2dfe0b0cc2a8bbc8de705447cb441b96e62f3c20d8b9482f70c140bd8ba50ba2169c37985970b2a2f345e88b7506665e9c331840b1fb642bc46688c9029e21048c684272b36161a379c5d10c9616645e68b75172e2e1c199840b30a2221443388611785192e5e886830c9505ee2e883050de605ec2cb875d9746276c5d34757869e11420bdc6610ba21d5c2cc875d02e62e8c5b48b7b0dfa102424394d91fb63eb445f817b2b491d761b6920517462da45bd8f8b173d1d5e3308757174e1a0c5d18b5506925a523abc661174e1a0c3ab8ba3321e2c9a3abc6610ef21d941af8c6b22aa1c0c9cc8cba8de719842e883050de6464c0ac8b6516e616549bb8b668de71744182875d0b2e16543798b770eae26e4a6c88bf10be2f3c5c489bd30462ef23abd8990ead1d7633085d1060a1d743e885990efa05cc22890e7068653b445b91bf0fd61b2c2698f3918f2121c63f47ebaf8234ea3f3cbf518f65bdc61347e3a9b2201c37e8c268fa32f3c5bb92f517311d7633085d1060a55a43ae85990efa05cc3e88b7316ce43145b247d18cc217442d387d11fb642bc8498f7b1f5a05ec1f798570bc91f462cc84a3090e4bd4b51477d8cc20db43bc877d16ce2c847818b648efb0db4902840b0efa1e26c6d85868efb219c43488491182536440386fd185a30a45208c3c8ef3514c1a6877f310d1d763ae86f39b021bcc55283490eae31f23aec75d13722ddc9798b988ebb5cdc0b48b770eaf102c2c393a910d22304a6c86fd27323352182c30505fd1d265b898bf165d0c1699a83048e874f4467546f5a326056455346f38cc253b445b91bf0b0e161420586cb1e7231f2182c6410e1a496418245fd800a1dac4ca9324838f071c2fe46c1974a2e5c5a5889d16310c1636081730dd22e9c5e88b9916c6134c1a483050da60d647d246e98d06192c35d8349169e05645aa46c18d821ba4414875a8ddf2c9c9cc8b9c8dd31ba45d38b7717a22e6497987052e6e2cd2374c6830c961a0c35d834306964724b9b8bed0f122c9c8b98b208dc32b7455b987115a919065368a6714f2056453d40e3a3ba001407186408da72e9c5bb8ccf16691b06b48875c8d7b2d9c5a997f117151aeea7688b721924744bd2872b18ae056462d46558e562cf2325cba5172e61c45ba46438d025ea231fc34b08bd177ec838bce8bbb6324bde8b5a8bb70dac9e9834f150208c2290c6832a9e14848b745d98c7e15367d984508a431ca459e44e79ea639740bd8f58899f2cd45e783071699128e5b98487170910ee38f98a087132d7c1b18b48866f2ddc2438b8886672e1c2438b7486471a0c3478ac4861b1b943ab42d7970e2e5c58c8b4b138e2f0a057c29f015d0a66690829880e70214039429183c2243a136d7d112f908f60528e8084630d3c1c440578286015a114c0d9120908761a78c1e82b345cc97891d082a71b4c57f40a78482029a023c0471c25048636685208203198c44740af86ce37ba039c06f182d018e1f489d680c316444c4405783c60c3200ec0f52bfd00160028e2a802712c42d24005800a01b4009806b00c60182009d5f3000a004c00e805680c30014636805500a601442ed8e271aca294c7108e1080af01cc02a80510dd21bcc2ec85db0a9a45d46b08a0f140a281c3088e2e803b015c0028021003a56fc0304057800a01cc2ec85db120623fc47a88f700ae1bf49c587210c22153ca974061802600140398503254a087202bcc6d00e6015402885d90bb623bc47f88f511ee1844648401d802601cc00283230a06007427a810104610076039805500a217642ed8c6d2afa28043be8c908027001402a805300a21ba437985db0026153400e85c11ac235b200ec0050026174427a858b2b721f8a009c073000a015402985b50b6e373c0098ddd00ae007471a8dfb04461f9caba40578b6e00142da8dcf0026377402a805304420072009cc6d00e6015402885d90bb6282c51b8a4705363242002ce31066e0184ae4815300e6003c02b83870026001411495e880c30cdc02b8153070e004c37a822905c5) (ReplayFast.packedGroup 6 0x190600291a08c4700148e34603800a5dda2ecc0052d6113f600294c2899f0014b804267800a099a244c00513291186002846084b3001412c4427800a556220bc00528210436002810c880b0014a6243d7800a52121c4c00521f5041e00281068667001488e4325800a44d20e8c0050cb905ee00286f8812b00143b5805d003616dc2d38333064a02540bd8bcd170e1c7c2a684d109a607e45cb8b3316960c1c0e8873d0d2a470c731869f082e4d045f041d1898616dc1a78209043a0a543388bef0726565c7c3833e82f7120c0bd8b7517922e1c46688c90816198c420918d084e3f9485d97630c0502560e88b9716962e1c2698729012a132a192c483095a12c42598a09064a136c9c084cf16ea2f245e68b4b1c822ccc33188172a162a12192c4b106490cce5e8805d8b160172161c66115090746002876b2595017600d85b700ba05cc161833303a21f147db816b232a2d3a0e8c05d1b0205cc00d85b71f6d00fe01f81d086670b0c02e801b0b6e120c258833307ae136ca8f84db20060e2433085d9119a217c542825520090f5e05b841b26ee1222199cd81269d0b0e02e801b0b6e0ccc2f4840505864fcc1eb440582e636044ad8b6306920d647d043338666006a08bc26d0de5017600d848300ba045c20284fd0be2188c26186411642268c5b24641a32a2e1459d86fd126e2c241b5850f261a43ba311c62316e2640c5b24623a32a2e145918b830e3e1bf41a586830a4a5dec13b835f21ed17c600d85b7115e0d34b9b96c5231639ec9f296a90a8907e600284c1098607e44ca44fd880a120c5bb8bcf0cd2102c37e84fd166a0d2cc5f88bf117a2104402884f2d6e109c1d180a5043a2d345e5829f0ef113f600284db0a22169c457899509fa130c26081f983f217761898315142910163e88765058602dc20284d326ee2e142a6c4cb06be3062202c5f116f10fc6052821c822f4fcc2f4811705860f5e68e82c58e922e0c5168b9285871984341919316ca61c45bc411789062e645bb86d3166a134c334911103061c142ee405d803616dc24185a7095a12c425984050a22136ca8f8d07099e153457485d916e21d244a8894d168e0f5c5e38b2f0cd2102c45f88bd0dfa0d2c14f8841100a213c3a582c505865adc213874d07e207ac08b80a900b917662ec87e316422dbc5b988bd0e021df438845d98cc2174445f884110be5adc54283a330462ed22e8d2fb29aa1bf4598454d803612b425984051a0e136c2db951f0a2212c42d384fd96ee25845e78bcb0097012c5e244cf800a12cc256899503f211c618983151a4d07e61a6891d072653bc09381f8880b006c2588483066610145b38b99172a2cf437e893708e22c2a202c4d3080a02dc9bb841a880b2ddc5e7866908161bf43b78a5d117e05a44208427014a05fc0c183f5069a133a199c4b3095a282200dc58b00350c1659d829f16450bfe1998b8282f72f34bd38bc881d30d2479c40b7978e4ddc5c9409586ce4fc458c401b81d210140bd80e9012a006c2ec85d114f205cc27f83a3308a13f405b8bc715660c1456c40b78b4e190453586850dc2121c2a68f431fb602dc7d6401b8bb205ec0748095074617442cc93630036611417f401b8ba216643118ab715ba2b54564801b229e6142311c6230ba21904535864b06be4814370848721420f0c53946e19556431455a464b86da481484090830786121c55846418b3229a22ecd33501d11536204801b090e20fc421845c89fb19843348ab2889f112c224844e89d7190453a44498876112c22488c923a10c8e19184eb0c6219849978ad089d7464c37a8ac4889f1a0c370444b95b22f1c57d937715a111263ce918d113e4f3c26c40e9812a61bc32082fe812b025407484058b2e1742074c0e90ba10cce5c08b8516f2144c59d428997162cfc5cf8ba10a262e8a074c0e902f60254c22859926c64d7c99a820f974a2f0c5e48333172e2e1c5e6840d110903a60bd8095041e05cc2cc936309fe4d7c14480e913510a2699a817309fa13ac27f828913521534227964b21aa0e4400893c508921b02144c00502e61da41af878d0df20a742ec8b5d17422e4c1a487a8841f192c0bd80950b3213f427584ff0ed20db49029719121e43bc202844b06da4814352820f051245a2225d71903b61b04a9c800521de51f4002890f0896101451594310f151b0646c8b068c974cd404a45f5a9b24bec5b845db96e62d7c5d18ee917290e26801835722e20e2480485f50fd512265a9832b167911c61a785db2391025604a85d0864b192c5e4409582f61b043ab809508e25f74b8a82950cfe1a64bf188610686256c2448ba516ea2ccc5b08ce9064911c60bd86c10eae025433884710bd21692238c005243e1a649318470812b1ba427f90e7135211446cf834312920d640028233068624fc2ca8333012a20a433f8783111e1c7c1d48ba2927f1d9430d864b0d0647543ae46e989fe24fc4ad85e90dd20bfa4adcb7717a22e9c5528b351b023c1a3abc6c10eae05ea199c33317910cde19b8bca8eaf13fc3ab494996ee2f445d38bcf0dfa360460649478e8e3f52360c17b02e64fc41a7986f02e613fc0b486c1121e251c73d46c189fe17a449f86d30d820bfc423894906962c9a360cbc90d061b024a4c5e90c961aec3694471a53a11c47e04405a3ce1014986444b8686)))) (q (q (ReplayFast.packedGroup 6 0x50413187e08c3721dcbd545f5a1da0db45b04431845610c22f8d1dd08ea18122edc36d12420dec1bb836f06fe17c448c98ef259a176c1a488da8bb717d42ed90dd130517d686e8a508bb708040e5868d0bb61fdc8b0895f12ae43e4b8189448be30dbc13b8919121663bc128894a814b16e42da80a48bb70e341c9835f24f5174602892b48b971d2439987370b3d0436086813a8b67006443e456d8cc65d422b4c34d27b62474081877e8a9b143c8e792c10c45148601f85ca89d70db46b7952089cf164c6bb44e386ce1cacbc044d98e6e1c3426d817a899f21a43cf88552b0a16b42d5880d23b112f6330953e88e31bdc27682e2859307cc64a42a18e0a0d1cb4b82a10591113e1b689e68537113c14d8c070c3e3022227cc0317fe300221bc20b198d10ae21b842b03a10f1606884570789106e2b4856d13c90b1601f8561016d0a262da803e816f133c25e803f0b6a11c42bb858b09e213d42b980b726f20db43d380190512279c1628a74816f153c3b684d9089e02dc20d834f1cf6448c1c7441b86be1484464879d29b253549c586fd08361bba05bc0b7174113665d38b99179e2d345bb84d30dfa4bec52e88bd02d2213cb9b8f0b1669133e25e803f0b6a11c42c584f5099e05cc3b687811ab2113a267c76d106a4de400c930105120c8c5b88bc716ba2c542978d850cd22fca25ec03f0b8215dc2b986c4893307cc170449397d235345b144718aea00fa224cb7b171639945cf4435886a5f7221dca3b24c6169221ac4cf25824b52204c4e307f65aa4948977885ff2dfcc098bb4807f163401f41f99ece114201fc03f003602940fc82ff0b6e12ec258982926f24c041f8ca7914e629945358a6914ce298c52f875f0bae1a2c10086690812454429c42ff83f2029401f801b0b6e4c049bc82ff064729e45398a6314ea29dc6e38a5e85ff21f453c8a6314ea299414cca5f0ffe29820fcc01b03f200fa0cbcf7120d50296052801b0b6e00fc0cb82992aaa05cc3d48ba4853316dc980937903f22e945e48b1916c22f0c5e685372f6a2d2a0fcc5b722c502b626d9768814b029400d85b7007e1da42419301032e02b426198290d2e46e4aaa84bb0cba0d7c0b981f90dfa1b9c191829905fe10345b38b5316160d240b584930eed0c8e5bd8b6916aa0ef458642ff83f21bf414c840d30a2219c48286c1263a139c424869321e610d214ccb6516a22c24334944083f32d245af8eb9174502b62c585b726024de40fc899d22c602b20fcd83906da02b439d84e323860fec95940ad85120bfc20680ad0dfa17d445b91bf30a21af45a98b0b16ce1b543bb40ad8ebe2f1c33080ac832f4cd401f40a5803616dc01f964725d253fc9bc930106da02945d284b10a6e2f340cb8cb517ee321c65b97b518c1065e29b8ef10a6e12c46058bc916962c64bda8b60814b00fc00d85b725d253fc2589379051200fc00d85b72c8e0db4644930106be4ba4a7f84a709624de424180a5032e07e430d8263169e2ce45b79229160d07e6644819703f2186c52c8b9083f31bf4269861b14b23cb452e4197978e19843f38661081602b2052c03f003616dcb23836d02e64c041af92e9094e12c49bc848308e2065c37e85f5117e210442f80a516ce2dc459c851316dd029637e8669319607e405288e10d5e251c2d941978036129c01f94ff032e2dca0fccb1528822d720cbc40b0cd2006c01f85b72c8e0db46449301094e4ba4a7f84b126f22f1c056cbc10bb62c5c5af85d710ce0804470886c812b5df444b403f807e02545d240a78bd22e8a04ac0a70036025401f8a6d015a12c45d385dd17462dec31f8b26815b16dc8db8ba2814f006c68e80958b16025401f8a6c812b006c04a85e9015a00fc0fc82991742120c5bd8ba3167e2da42e881970dfa22fc49b88411092217c0538b0c853300fc5d081f9015a02542f4803f17462cfc5b485f1065612620fcc01b012a17a401f93811742120c0cbcba316d229645cf40ad812a00fc00d8483193a330405685e9198502b633486fd14b24bec65f88bf2702210442f8ca72d5e26f465e40958b1602b404a803f08922b2c56c891515b253549f98a86815b025401f8ade812b025401f80ad17421aec1a593f3164d02b63ae8ba0812b00fc5d3405d949a0e4a01fc05d14f2017400d85b70b4e00fc20e84a7097a10f47f290bb1d4e053c06981970fba489405696890112030477d403f807e017400d809509d6130c2608d0719b9025653d809509620fc453b84b10982130c3868299124a23a41af83732fb2227434d83932c9e23241a18aaf1dc629c204ac44f0eb60c6418d8d27064500fe02e801b0b6e13ac26184c1012a136c0fc834f13260a5410e83932b2e07ec01f40958962120c04a8d1d08760fc45638ad309a615321f8c4d9232a235a04acab915ae19a426983f1222101762c5809500ba006c2db81730f533edc29bc16b16c100160028536873700141cd41af800a06ba277c00509dd05de00281768f1700146864527800a149a218c00508611df60028fc68ef300147ad4765800a4c923abc00514051ae600286b885ab001416a474b800a5e723a4c00514551c4600288f28df30014b9546f5800a3322374c005186d0276002809c8dc3001447c46d3800a26d2112c0050449026e002809a8d3f00144e5465d800a6392325c005305d) (ReplayFast.packedGroup 6 0x10248188449110240bc0a489090f8220cc09a9439005a1444821853d0a5a40e481e804d07d24f0c0ce91bd0192038421c8e97079659bc7044449a0625a747ca8155026a042c19d903506424f94795818114c910e622a8de320865a3429e98ea882b08d457c8f1715c91026820844908123d94028854f082a00fa204d041081240ec2db9042881310e481e83f3093a3b7420490410b4e00fc02a90390a2e530492244398872410224ec4092082013c21c803e889340f421cc5b5208510be04281dd07b20e5472344158b72410a204d0430b7241021fcc6e930b5064e2319362829f053c74380d303261f7c42d855b20721f6c3db83f90732102428893632c1a11547284409829e3a1c06981930fba48943ed87cd28e607521f8c7dd0f8651ea1c7c18f071d0f7e06d80d3019a40ec74395891db9030606480db018211ac81d41478282051c7b293e51e550f762028edc87a340ec7ca96c520810f3e6ed80eb08721972191d5bf293a0f44338839a859303d4a4182bd30b10a860b88173021e4e4a14cc4f309ca23ba12dc6870c2e3cc4bd5422582d620ec31b86d10db221a4b73863d0c6a207a0cdcb4903962c5a08bc19b0332021a078c56b0e6e49643718c670eb603c436184c1098623a2078c1170ad61d6c0fe873724b21b8c633831b007e285407841178ad61d6c1c3856b0d8616fc08b420f96b605ac53941678962600a08bc5d11a41040602292608037006c2e940f18eb60e1c2e9407b85ee1274b1640778b2e1732022c07726f20dbc03d91dd0ade176c1bd837706da0dfc13b82950526437402280f102ce04045258117217e111420a832282cf1c349bc8101022e42fc22285011cf60c8a022c28f05260a54022807726f201ec2b785db06f60db41bf827725561a4c8e5867f02ce1c5c10784090ace3d52107cbad1652375c5d7416789b61cec3b48f370c960f6c8a180831b5e4f942a3404580ee4de403d8769008a1cec20b82a905260a3c0b381350a8d059e38d8567024e3f12022c29500ee4de4885807b0ade176c1bd837706de0db41bf826d008a03c62e685770ae627ba022d1dd04ee0a4c86e81bb008a03c40808117098a3e8c1ff94531ba2288c20981732d25045e9bc868b011e2eb45878bab05922ec2080d3790032643411798f9170503c69bc89ef0c020f7c37998f900322e0a022c71b0e664d1c022887c80ef0a543c6807b04b615bc2ed837b06ee0dbc1b6837f06be045c03b80f105461674b12810081e30a8c13b801930fe27bc86e80f10b3904f601c803b12b20a8448641239daa0bcc75b40f1803200fc2e98483096e0fec1ff935f304623841078bb519421acc44d9161089243341f84077822e176c4f7837f00f61e3c3c6811706f64aac2cb835f06ee096c2b786c121da03c409180770b2642ca091c78f0f1a045c26d8563027a0dfc03d837b2556165c1af837704b615bc36080f10a221da41d7812321b64c9a09ec3cf0c09048e1b7807b23ba01641bd837f22162ed485e8efd20be3f9c84f902b216e0544066803d03c63072078c4db01e21314c868fa30c020ffc20e8549249e18149f2928b176a141c22291f4822f1e343c7807b04b615bc151837b06ee0dbc1bf835f2562437408b810121ba165c71d85670ed2059c091813c82cf159c26d871b024e0b7c9d5850b044a10bc2c941238b2e003c14c411786ee0dbc86e878d06f64ac403d825b0ade0a8c2ed836d06fe0d7c35d8019022e048c71d800f053204f65d88bcd16660c1c6af41238032437401f8123170e2e5c5d28bcd16661b2453c412382e645b414c410197924dd45d0407b8ade096c1bd837706fe0d7c22a92e9259a17d403d813d052a059c08b81230dba1c5c8f292db001e04041b7835f027646d401680271d3602fcb9f86c1176a3bf47dc86131fcd059e97482a300321aea091c5db06fe048c2cc85cc82470ddc2fa836f052a0dec35192e906da0dfc3b486e70bb20f740b381230e961af4080c10114e90f7604186a30ed24f9437897d1021a142c88a878d22ae0f74c7b8cfc8dcf0dbc1bd83770bea0a5486e837f25d2045c041836d0cfa19dc519810127ca04ec37889770a1517d614a92e9027215bc12d837706be1b04080d2e900320dfc2ed85f506de0dec2b792cd06ee0db40808b8b17362e8c7a7855321da415c83a82f31cd207d48114101a5d20dfc2ed85f506be0dbc1bd825b0ade4b3435182a306ee0db43b48277020243b439281730d7a29ac53c84d30dfa345a35ec6bd22d9040658b8baf0d0e08040808b7325ce2f348668a768d830a8c35dc6bb17411af621883f48d774dd486e8bc888134ba439d878f0d3a1a5c204808e8d27165c2b085cc8d172f1c5d78019011d15be12d836f06be18a42b78b3f16921bf4581820112ce298a2b7c37b0ade1a2c14a8b468d1700643ad456f8bb60dec2b7875a881338ec204463f96761aac5a245f5a5d216642fa4629a1da2d2a12dc36d04b62cda30dd2ab003117d600c85cc8be315ac00c425b84b60dec966425b852a096a2e6c03f0b990b26330861a84b70dfc1b6836f06ee0dec12d85f480eb165c03a425b96be2d7437e866104b64e3444c41f583ea0b2212dc277160a198430d8b5b0e721a749bc85f10d0e247c48d86b10d6a18a4313935f2e7e07d412d81f3192a00b458f8e77060e3dac8258fcb1d86)) (q (ReplayFast.packedGroup 6 0x3bd477d85bb181e1d040298123135a120c46a80470562146428d81430606347c6918059057a0aec15f82b51d9a3b9445292a710e62b34110822d0b6226cc0009223077e4512032c0551dde3bcc1f3804700a23adc77d80531daa078c036806b00ca3acc15e82bb1d9a3b941168e43295e3be4b0a8ec880cb011c02bc2b10a61011e0288eb700aa3bbc77d85171dea14440298ed500da01c402380651022015c3a085810b6a3be2032c0551dde3bcc1f3805300a2048c46a8eb71df6145c77a8ed503c6050c02c806523b63b242de89ad091a126c24b89a5136e18844d0404780a6014475b80551dde3bec28b8ef50a223b5403685bb181e1d0402b880f0f8631d475984f51df1003603680232ae500160ad80e7033a162c77c4001800a3f0c0468f65001a40f40a28049081201ec795815b182206dc9728e87019240ec01b83f3000240c41c18379205e40d44e48047025203cc048404785620b7438e4001a08610240028fc300f63cac6088e870686011c82081b701c2056c97281831f2a1404276810330b6003481e903b07e63b7406493c3011a3d940a2804902e65c1c9e985fd0efe1e3444081d30b4240bc8058e0908aa0bcc0004047881200147e1807b1e56304474381b701c23b74045800d207a056c972903b07e600dc0468f65028a29bc11a80472082030416d902f03e24112060c0051f8610240ad92e518224f0c78b807908ed01ee0028fc30812003481e808d1eca0304818812d1d0e062c537823502660aec81797c5221e0df406480e11dba022c03d900b034a34da099c11514c21fc4676855314ed04b60609031007200147e184092786003481e808d1eca01246ed80e7088e1014817838b057604b4179900b0356074c822875b06d60dbc6798cdd04de06041e8412d81ea04b40ab87ce818300147e18383011a0de48178f6501ea40d4006903d01230c3c822400d800a3f0c0468f650812058c820800d205e4b940ce903b01c2039c76e8e8709ea3cac07a8091031640c41bc90351bb21f4c3de96510266410a048c0051f8600340468f6501220de44e495bc812300147e1808d1eca058c204819d01ce3a1c0708edd25ca40ec006902f206208d415d8c6f144e39bc80589c114e9003620480051f86410427a8f2b02c602347b2819d237a111c887837d070603240708e8720623b740c5808b046a393403d831730d2402c7e488b2800b00347ca8005207a024491a8f648123001481e904109ea3cac0608e8701a60244089c3f11db103066ed840520823b740068f95000a40f40c78ddb2d8a40ec82194310222043c0898393026603043a7875102f504ce20484552d7a378a089c00d1f2a5b1481d8409012229bc821943102224e8424e80c108aa122c0898a74818300347ca96c52076001481e84090122410c278903707da588c7b2817309ea3cac0668a690182144429488ad207103062cf82730d461904a354091801a3e54002903d208213d442e84e5208500366ed809101a603340064091a082001481e84f51c9e3caa006c3dd1d0d0016006800520860f7c22484f314ed00362248409001a4104b62855a801b0034060921a801b0034099903a801b3a1c0488f2b000a112482185a9001a40dc9a0814f1ec904ce82180911e56112409993411c923d92099c4090a2263642a340918182063c0488f951b5a2a2411a4091a08211242048a6f20860f7c22481470812376c2d4903b026606440488e86832356fc19180271e2904ce002844914ee03040c7809681231ebc0c8400588121d0406090310892410c537855314d602447958e491eca0f7c7278f9502e64d04002902f05762982048c44914d6136c2048a6f208216a481d80c1071e410c0a393e50a023d940998d970f9a1f6c89e8e8701220642099d04106be10247ca96c512d205cc7438edd11de29b453d85a106ae4e4422a840b0f7103062248147081203041e78e8701a611bc53793e514ee154c7b2853f0266365c7ca962f2742272229fc1470fe511be79580c106861124821840914de29dc2a98a6b09b639247b2853f08de15f4a5580f91f2a05cc3888a6d0e2616147c68a7888df0f3c74380d30892051cb2d43cf879e0304224854f081229bc53b85a920764104adf80272c623bfa1e7c0c10892153c2048a6f14ee16a42a9903b14d60f3c11692510e2e446453840c1a08615242378091819a3b7404880c08ab740ec2d48a6e8a933a1c069846f88de13ce22484f30bd229aa279c449081229bc2d4903b1f2a410c28884f31e564f942a3cf650a2e40e4231859c89e7410c20494ab0f821edc2ce845508d6513476e446fa086153c204969109391126821854f031e10242378e871b3211240c490310a065aac24e446fa082410c2a7840909ca3e54869817d2062140c279846f207513ceadf80272c621d6a237cddb27ca3d9482184091b52144428b859f0b3a40e4351846f0ef9139620494311b5a044479581872062140c24ec70d0b9512463e187dd1db10f3e2048d9b2ada1a641e744499d0e3f0c42e8d99031258bc818443988d6026a046c409011a40ec07789b0811b10244d893e51e5611241c1902f02925a747ca848300720554204807f01c2039c21c8edd011a3a1c3df87b914de29a420e8423092a124481b8a75008e4a7c34c8de10bd63f02224d69d1f2a4f947958155031e) (q (ReplayFast.packedGroup 6 0x24ea0c8d55511b6064402a804f24fa46e41af91cd0d2e01e449589571242081c2ed86fd121621ac1de8926832363d42e891cd31de1aa402a804f126600544a589570aa6428c4958229032224ea03cc95f059a0084012806f266e54441ae82952bea0c04adf807885571a0c1d042978282370a148c65f306509fe86f878284f30814143869b257509be1b8826e84e701540288d5084df23f413f8602847b16642b842318c2e007a001c04f0006015402890a71f0242cc7da8fe308ae5162117c055009e11ec2ce422992a6478449342218d1e32a2106c5610ba1081e34b98ef009e01bc146836f041907fe342981c83bf52549d585070a861c5c47841ab8e5e3442087c10f055605ba0d2cba11746187c5ce41918aa64b7c43291bf10a621bcbb69454830f47bc3b941858772120cc3d41798cfa081c0e84157809e01542b898f703fd053e1a491ef29bd051e1178752826716e4144413190ce23344fb8582825b151479784db2ff64d72091c6a715c102460f681f10d6102361658fd280af4de49748fc4808f159400c40159682011c02b8a6f002a2ebc007808d17660cacbd38b57119a1dac15293d3110e2c3cbd58bab2a8e167a046ca6f008e0054007808d272e2d5a046ca6f008e0054007871b011a29bc5d780570cc21bf41a48f391735023699b8bb0802b2d0453798691762048c0488b57002a0a8c0464123b0d22d045d9872b14de2ec402b8bb30d06011c3c188c90f3a201c594918d12822e6c2cf918523aa1cdc0b48d6b06861c3a048c0570cc229bc2208b291e8e0db49028bab2a2e1a8c5be9105161e1ccc02b96f50a722ea45c6870b277d011e02b8a6f21da2ec40488b570692011c58788c31681011e8768bb1025a0d64bb98ba90e06011c3b4836f0245011e8768bb1025a5dcc5d4870314de02445ab8349008e015a096ca6f21da2ec40488b570692015c5948705025a0dbc023412d965243b45d8870514de02445ab834900ae2d04023910523ee529c5d781c526a22eaa091c283040a29bc8768bb101222d5c1a48057008e116c7f88405046902463b5834f01222c3c1b593d30506116cab28405046203069e184e88123015c8768bb101822ecc5a08a6f235a23243ce880727160242060cb41069e43b45d8805706da465c9ce94a7161e2ebc6e38baa81232ca41a98ba8811b43345cd4057975a015c5d9808b8d2e39e202bcbad00ae19c43c082952202022c04685a1073d02363388941052e4a74683408b8ce20a548808bab243e2e6c537986917622e340458b7d0d325e8c1cd964f16d6403c5d4821d0e062d5c1a4931c8117134c39398510996219c1af8849110e10d428e8b0e80af2eb45d7805714362d5a02bcbaf14de02341a98b290e02552c5d8834b0ee622dc864808b00ad02365d48b41011a552c5d8408d811a5f4c587408d94de02441a5808c81232ebc37f928f117a20149e98c23165102369e98b28811719ac2a6407b89f21d6a032c34d054a450202bcb0f235a2d02023cb4104f25bac5d9401596ae2d0413c8361220a2c3a006c15527ca04d415482e280131b7467a40059c06046a001c0031dc2014475b806b0046008400280b5002a002477280571d9205040c38eb31df24cb4023800c80af000c77080531daa014475b838706fa0004775826b1b1625aa004c01500063b841c180091d9100560018ee100ae3b941c180151d91015e036806f00d6001401080b50cfa000c77080551dde014c76a80511d6e008c012834300ae04a44718eb305820adc76692a7138a240c1a388e71e1e23948ce82f711ee3bac2fc91f306d6297a02bc0031dc2014c76a80511d6e0ac447282f71dd60dec1be80011d9203640a0800d1d6603d4b2e400d8562000c77080551dde014c76a82db001a077c7664047887a3b7a004c0531daa00140018ee100a23adc01196311d6604fc036807100de01ac1138001052205e47758ebd065e351a002c0051d92390c0018ee100a63b540288eb700da008c00481291d66061447180151dca0b0476692a721f2240c1a388e70d4223941bd82f71dd500560018ee100a63b540288eb706ea0e047758229000100267218005047a3b240018ee100a23adc158800905b23acc07a81852cb900260018ee1062e0ac40288eb7000a3b240a08e43047a014c76a8ee50312239447f82f705f23bac1bd800103c208d40d881c105b623d4759896f28ea48f2002ce4300063b8401180051d664cb416d82d9070e08d2002c0031dc2014c1c1838706fa3b94000826b0316362c46f40038012000c75980511d6e011c02981231862050c76a81e31bfd000e02b804700a601440918ed503c63adc0a180551dde01ac0108059016a003420e80650faa20bc0988003002a1e941d380051dda3b24b3d8ede80cb0024029805102463b540f18eb702861fb202bc00900a601440918ed503c63adc02a8eef004201647218037001a015cb6f80d500020e141bf8ee511ca060c1508ebc80af00dc004805300a2048c76a81e31d6e050c02c823d2c2500361f283e91dda13e477a400980da008c158800d1d9a00241168ee5057655ba004c00d1d9a011c029805102463b540f18eb7028601547778e43006e015c7598c3105761f4c7728221000203540048efc801b0ac4006404780da008c02382b12ade01b4288806500a23adc02a8eef0a2e) (ReplayFast.packedGroup 6 0x29cc64d83c3316a42ac441888707c221ec45188b10e36262c530410f94d2015c8768a790dba1ccc39d873914ee29ac53983c3021e299c9278a71193626ec855855307c200542dc80b6821f43b453c873314ee1bf439d8a6b25e629b202bd37914e6015c535810f0e661c34918814722b629a2087c05714d64de4539810f14ea0bdc53483c32152430c8ab82dc85ef43b453c810f14ea5e8c5338a7700ae29ac17ad2f514d90b767a58c9a821f29dc9bc8a730c2e430a02bd37914e643b453c92e92a0a4c0c02b8a6914ea297c00a86610916298c1cf825b14ed015ea828a7525d21cec26d937914e643b453c91c30ac24f94bb488c500ae0ee453b871b0fde2984441879d29a9000e001810e8267000c099428980060a22166c0030b99045e00181168597000c29040a58006029203bc00300ed0b1600182c48583000c21b42bf8006177215ac003083502de00180b6807f000c01f414b8006052a14dc00309410a060018c6884f3000c75d427380061d5a137c003097109ae0018cb084ab000c2f6423d8006349a117c0031a4108a60018a34841b000c4e141cd800659c20d7c0030d89068e0018a1e830b000c50e41778006285a0b7c0031429055e0018a1282a7000cb0f40ff800627fa043c00313f501e600189f880e3000c4f7406f800627aa036c003082501ae00189e280ab000c0434053800623a2028c70509a61444979805116e21a5c59c829f0e6226043b983472dc62d3a028d4d5116e46fc44a84070e0a12f49798b650d4623043cf90f5117a214c2d3875f00a62dcc02897fd030a5152029c4eb220a5c145a78a3f160d01468df88950c720ac426985a7001e2dcc2a989710e46133a027c6290eda014459e859b009d01463b6804f00a22d2437e86610ede23043cf88b7237e22f442788530e4611542cc8015167e48dc2a98c53112a561430b86270b5a1d3407f840f1286054a028d1051606198435195172e0a4ba459b835f00325bdc43e8b1c809f2d2c3af8913122e1a8c9bc8b45004a4c245a440258dfa19843b788bd109e22fc42f88870bae1a0430b89ab31f61c846719755004602443578151080e5b6c43687ab0486068c0e640238d02185c321952b0d5d0086001912b07a610da00bc2550535000e027805502ae000c23c892b0006055c0bb4003802e000c2cf8017002a63bc4a58021004a24aa010c8db002e055c0108055009e258ca0398690a05008600b8015004663bc4a5802512561a8c0104025800624cc03c895302ae015421040238006005c2cf40218042005c0018157045e164a010c003002e01e44a9893302ae183400c8272802f000c0ab807911b601b4035806f00e2005c4a988d312665924c77823d129624ec49580b9124209bc11440178006055c03c8055009e254c49986830e52005c495893b0f0661c4466892710fe635c2c597271ab647141d1894b128a5374381870712be0d6c488401780061e0422a85a4800701e402a80510006254c00b854521da09e200bc5610007253c0ab807911b601540118021004a013c00185030502174400b98f913e9000e288865321ba014c0ab88db004600844af801502de2484001834908a213d49624053a1ba06bc38d807900da01ac02a80530046014403780710ed60a94106968f09b61a7c4a9895f12ae252c48c96490cc21bf445089ab05ee469a106c65311b64a9422841af82ae236c02a80230042009402781af050224ba0c8c5a10a89055e8768157056a08341358279032263bc2cc82288323055c15a820d04f209ac485819100a6013c6c582c084f3257c330806d00d601bc03885970b2a592449d9193125509ae106895f056a055c036806b00de01c449d826b0b2e1654b249903125509ae01088db00460644027805304d609dc0b8893b02ae08342dd85b712660b0413c826f02d62482106c95f056a01b4037806b00e20afcb24868302ae24ecc81892b094e249cc38820d12650b06036806f00d601c4b2489330e520ad44af866109060aaa15fc1912a5a63bc0c8964725fe08a215ac07912a5055e03c895300f201ac03884cd056a055c0c8848311b601b4029804f00de257cb2489210cc21a0c1a482f50a4a634c485415780f2236c0ab859b12a6257c490893b12661984ac3914d29bd0ade3518640856b0d3c32988db03f206440368023271204a20fcc1f91895064695282b500da01ac0ce82b500aa01442df85c70b8a15140c842038d0a080a15ac2b500da008c15f812912220adc490835d11b60d1403c895306be01b4035806f00e2257c38286612dee242c1b79649311e246215fc8db06b245b446d8359004256fc1fa42b791b61ed48b6843d2b710ad61b6835f00f2236c036806b004601bc03889532c921a0c48c872b22de23243ce82b506ee5cdc0948450856b5cdc03c895311b6244415a880712bd0ad6036806f30d20d448d4427980aa01447d78fa90a2e3d42103c5bd0b8642fa0c8c273126505de02a804f31f101e60bb806d00d601bc0389649123201e446d8279121646b4464879d27824e2c4888255128905de10382b50322236c036806b033a05da103c69700f2236c944835f040e29542ed890b12322484b2782010546290c4a242b5832263bc46d8055004600842cb859902e254ec4a589331256248449d83c302d63eaa114c919129624cc495890b1a36))))) (q (q (q (ReplayFast.packedGroup 6 0x5b483e41e5a0f6034c081985b01b241f4b3c877e81b3034c06c8ecb03ca616c38d935d191e034c0ad81e501b23b2cc2d871b26ba07a46d684db02060674070907d02e60fe43bf836d281e14ec2d0859312c65dc20f4c5c525c9079683e80d303ca3e940f4906d20f614ec29a80ab1ee603ec06c90671d9641d41f7851101a6056c6fe84ef0e360b540ea83331ff21f4c167904b290603240db41e99f4a0364833839701563dcc07d8ecb20ea0fbc0a2851103aa0ed43e787d70f5a20f41d5855d0c2241fa0f2c5b920f5034e0698ecb20e9034e069906701b313fc83d40d39fa241f40e783a301b240c412c80d3209641fc0f581e51ff2405c16d8f1e81a7034c0f482231ff103667e880d904c209662a780d304b202ac7b98fd1028201246fe95f90fa60054962907b2d8a3e9419180fb07f65864836426183de41fa069c26120f613d414392c509fe419c83a8e9504b241f44b48ee5073216740698042873302ac7b984632d360e62069cfd1015641f483d84f509fe41d42808e9501a600dc12c8f73009237f41e4906d0666370482592ab001e0ac4679907e879341d405580691ee50e6622a84632ca23854836428784b20052130c3f50085096683e828920f5064e0c9906681bf036c06f906e8457034c2038e94843317e480b40df81b2034c066821920623a5477284a701bd08666fe80d901a603348188e951dca592cad7842d087e0962055c0ab20f906d69008fa483430c8c90041098b8641ea055c8fb036a02ac0848e950196035c06a8ee520de40c423582610b7e0dfc21985a0815702ac74a8109836a086483d40ab8212412c83a8151050e08ac7d281b502aa02ac836853d03425a34ab4802f01e63cf4a36906f07a6108c83383f103e25762055c2871f4a00dc084904b20ea08ac1cc89bf0f6202aa1ccc10903e10a1eb4e81b4821306d46fe86e10dca0df4021822b0212394a115c1b527ca3cf47d28f5d2402086607389ae836b06d402141cf81b6034c066906f1d2a562477241b5a7ca11446aa8e7a83430fcc1cc946d20dd01a60a2851720ce41fc1f580370092068481881cf11ba55c4413882310660f243a285f70bf2187422a9017036a01a20e7c04920fe419c28b8145034240c42a783eb006e073c41988570aba5e1c312879b01a60e1c7e841cf834240c41f5803707921d142fb85f90c22185422a9017284206d6afd80cb1dc906861f5803701aa07bc3d1879b28421eb441988dd0c220f2206fc0df1bfa088c10c822b1ff21184ad78241050e097483f8a45116a405c833906d034206d4a3381ce880f036c066907b20de570477241f1a09607c483f43f1809a0164afe906c87bf1644c0043ddaca23b921ccc3e907de41b41cc906687a71c24a3743d18626610c17043cf8a66105a1dfc73b2385077e26d81de876b5864a54851707910e8638686e125550e7e0e68fe10a110e6e99f8392871f618c2d7437ba2f626f21bbc43108d211121b8c317260d0d7632f898c86b707bca10435189b604b42a081de865f171401f40f981f203dc2c4410d821a324c9f2949485571254155430f88221b4a09dd569192604ec09c86f10a12141c017808327590c065ea8a5e85f32c7c1958b1c843f087c1eb42f78a82470a142c6a705090bd6105841903a10b766198b3085a716542a142cb8da2160a163c56b0595095607286f4845302dc2e9410f8b2e152a080c735266501ee1b593d30506116c2028414808743b453c8043116e432402b8a7b00f629949018a6280f743b453c805714f6010c45b90c900f6297c8d68a6280f71dac8768a7900ae29ec02188b72192298c8bf889114ea0d7c21a40438202010c533866912aa4f3c97d877514e229dc382834325a2298418b807b13a9010ebd1810f271629c4534822914ee010c38592d1217e2704a83914305a229ca114c05714f6043c9c58a7131e6232c4059429052a0d0c02b8a7b217e60f43c58a612f96297c53980af14c505662ba8735151e08a4c40410f821e040653a810100ae29ec536815914ce53541da939914c1043e0808057021e29dc21d82d30b3e1cdc12a410f82021bf497d924f14cd04069c58a7080af015c0808a6080af043c02b80750b3629ac2cc8a630e6200548768a7914da1c14028829f18a61dc433097a314e9043e03a86a321da29e40808a61068e5b8c53241018202043c53341478dfa22aa087c05700ea166c5358599002a43b453c97a3249e29d45388019271621f445e8a77109e2232080c05700ea166c5358a6d21da29e496f886911824f3c53b8733125101d653490ed14f2043c03a8a67020229ac0a38a770e1a4cd43a980150a9e00649708a750e06068c5384147a1da0bd453c4101a1da29e403a8a670cd229a402b85970bd200542c98a6d14ee60dc9e792d921821bf42a788bf117a13143a395351082201436c983b07463d2c9ae850714e21c6c08a85e3058e298203ac10f14d2015c8768a79249e29c403a8a6b0b2e17a400a8a77271622fc42f974d14ea1a5c080984c80eb015c288807514ee4cd42ce40758a22015c2ce851121da29e49278a710cca1c0c08780570ebe162c53684d3028e1a749af973f2a7a4d8c53a861f05ba298400c871b240a162c6d284dd00ea12dc2e9837d21fa0de424c42dda1da29e42ea875f1152298a0a3c7230e82144453885d514d2) (ReplayFast.packedGroup 6 0x39ca044c1830062056c070854102523e0401380f3070602fc82d824105e2050c6c1836880d33a740c1907080cf396c0c18f6e807314dc5d2401d800600141158fd0800b000c6fe80051dca034406580cf20de3a54818907d0b7e41ec21886b706ed00166fe840500063a5406b906f1bfa41f423585bf237a026a001c07f003a41f42d380ab1ee600c479e80f5027e00e408d811d0562003c3ad801d00fe000c96285a701563dcc0188f3d01ea04fc01c811b023a0ac483e800f000a14441be8d6e807301fc83a80ab1ee6000c83783f300623cf409f803900921f1c8ed81f101563dcc02480311e7a00e409f807f20ea000c83783f30f8e476c00e80d32589001603f907501563dcc0188f3d01ea019c00287c080cf02ac7b980311e7a04fc07a807f20ea00742d3800320de0fcc83e811b023a0ac400787410aba215c002c7cd03a9000e83e80ab1ee600c479e80f5027e000c7e881f90191000e00e85a70006001483683fb00fe41d40558f7300623cf407a813f009237f407784e1098e19bc20e80670a2215449b183d92dae44bc83383950d2a10bc72383a703a2015441181610f96412c08e81ed250e085c8184067803a169c077807f20ea02ac7b980311e7a03d409f804901b2036cbe281f0800b000c00e85a700fe41d40558f7300623cf407a813f00920fa428b907d01b601a4077806720ce0014044841d08fe1b7c3d682b110b2003c3a0855c811303bc8de84c6800b01fc83a80ab1ee6145c1f480311e7a03d409f923f000a189483f406980623cf40558f7303f23922001c003015601fc83a8f7300d241b428b84551dca00c479e80891159036e01c94210e82047a044c07f20ea0fa4836806988c641f2001c00320f9019e1ff80de800700742d3807f20ea37f400183e307e610e48374003803a01fc033906d00d241bc96280890132556c0b9918b00064caa044c0e100fe41d40558f730a2e00c479e813f007201246fe8fa5021211549078e9502260214044907f017e00a406d879b1066074c10c83ca81b7036c0f8411380623cf40558f7301be03d409f804902fe5762084c07f20ea02ac7b98517011250da06fc1dd03e2058402a4089848202ac7b980311e7a03d409f8039009241fc28a9031070e097c12e81f1093e4192034c07f20ea02ac7b985a71bfa11aca3084391d2a0ffc0344067803a00c479e80ab1ee6019c724806708ea169c03f907501563dcc0188f3d01ea04fc28895fd20ce046c3e387b3105a037c83792c52cfa5e2474a80892ca9037e07283fb2cfe131c1ca841d04f9019e03f8113026e4b1200ec07f20ea00c40558f731bfa007406f907d0a2e41b40338109025e04de0188f3d2cfa31640da4113806207e4b6585bf07f6044a033c07f20ea02ac7b9851720da41f428883f307de019a084c0311e7a02ac7b9813f1dca007403f907d026e042482582c91ff241d401c8049002a04cc3968223000207b4bc39216826f00c46258289002904260558f7320fa00c479e813f007200542df906f06fa41941c3907f00021ab40f78bf081bf01fc83a80ab1ee600c479e80f5248a036603f907507ee41fa00ec01d01563dcc0188e491e79007603f907501563dcc0188f3d01ea04fc024851120fa145c836811b0f8e007457895f900cf064c837401d81563dcc0188f3d01ea04fc08d87cb107a01fc83a80670abe00747e880d92b79036e0f7838720610366184904b01a70e1c06c401d81563dcc018801d1e7901fe0558f7300623cf407a807f0b4e034c7e880df2bfe01fc0698031189604cc83e40d984c20002069c10900ff41f403f906f01563dcc0188f3d027e00e409b816d01a6058caad8ee520f65854b7e93c301da0004278906707da074c3fa901681a701fc837816d006237f4069841f1896101477280d902e6167c2ce82990d46082446840d380fe41bc7e880db01a505b603f906f00623cf47d2816d1fa2036c727416d9f4a00c479e81630086335c9004137808604dc0188f3d02da3e947ae920101ce04620b6c13702c601fc837819d01c205b209bc07f20de00c479e8fd101b6393c7d2813702db3b9406c8173276e167a09bc0ab1ee600c479e8fd101b603d409f80c9006237f4097c405083d047e01c95d923b6003c3e3967281b302ac7b980311e7a03d409f85110a5204bc83687d307ce0f1203fc07f19c23f4203fc07f1f4a100c6fe907b06463a5408980ab1ee600c479e80f5027e046c08f87c1083a1edc06c95430b25044e7d280311e7a37f40d08f5c80ff338403f851101563dcc0188f3d01ea04fc09787cd0fb63f4408999051d29044eb62907a81b3100c74884c512fe3a5422a83dc80ff00c4089807f026e036483e4137880661a4a47411399c207e206cc0ab1ee600c479e80f5027e3f440e780c880ff41f46898fd100fe41ea069c0ab1ee600c40898f3c8193124408d407f80623cf4b6285931d2a107409b88ea8063034c018906f01de05b2018c0d903ca3e940f580c901a603b400080e11dca039c74a80371d9641d41f9825908aa01fc22b906d07b200c403e82871c8a589c12081d3202d0a1e06981eb01ce3a5406c81e51f4a0324076800101c23b9401b8ecb20ea0fcc12c845508ae41b49b19067084601fc1ec83950f7620ac13e425981563dcca2687bb04c25b420b6c16d20f507ae83d80d302db)) (q (ReplayFast.packedGroup 6 0xd641c980c913a208bc045824106e62474152815b067e4b9472b40ed852a0d3404b40df810a03ca06ec7011335036e39781c681b31dac7cf407380fa01ca06bc5c1065d03261c58005071902ee41882b281570d2469e401f8af215ec02a400586fe036490283850156007c07683872786001454a80bb2aca4edc0978a5f03ae482454c829504622d1a002c0d9003e0e141c3837f000a4ee409780c9001d00160b980d9003e0dfc07681b7070a001405594270176035c87680dc81af0e141bf80d9240a0014055838705be0b8c3769261044607045a38b431ca902ee06c801f06fe0e1c076819d02aa06dc1c28005015643b405d80d71ae6042206cc0db01be03d4064838506fe559406d80d9000a02ac00f8387050643bc700985b184a0426827810905763cfa07ac0db01b20e14055801f070e0dfc07a8283056200140fa810909262cdc1b28b02821303b48278f77203a050c0f1830b101e1f0c63781b71e7d03d606d8385000a02ac06b40dd96962c741a38b3681b70e14002801f01da0dfc0db810901ba0a0c07a817301b5037608480ed003e06dc1c2800501560e1c1bf899905064e4c877811d01ba42240858c770696306a085cbed06962d2a084c38521b9037ea0780ab153a037c14195f681bf02acc348a99070a43e4549827729b60a5454b40d795222a0c1a38a9a81930dfc9c440ab8156056c00f94028187421c32c905a817f19e422940bb86fe4814141910881570e141c3837f017602acab280bf08a60a0c70040bfad3a0422055c2830176030c00f838501da0e1c1bf80ab30d2067466f8155266e1c6c08d80d7166243ac74540ab81760e1c1bf904f070a007405d80c3070a0e1c1bf80ab01be0aec58f40ab81860aec05580bb06fe0a8c05f811f019207140f98e011ff600b40cf939f1eee042c3e387e90365032615d8149203a03240f1969d1f4e24243e4881306220cac59a411fa40a442480e81cb1659042e15d8277121231bc919834910360a547738c42817f02ec1c2838706fe037a055c0bb070a0e1c1bf80bf21da02ac18080df83ea003406440bf81760e1c1bf904e81770e14076838706fe037c14180bb003a047cb4e939f004e042c05f833b20223e6c7708321049e2c1208fc37f070e0e1406f82830176047a097d3bb0739047e7c78f6a817738048849565240a02ec249411d8dca274a06fc2830186037c15d80aa81bf0bbc1788385070e0dfc06f891d2aca2fb47008b35284e5a747b140df870a0e1c1bf811d06c232649028b012212037a08ec385070e0dfc58f81f501bf00348cd40c38186036600f80ed1361030e1bf80c31e7d035e87c986905d2037a061cf01070e030a068c0930541032606b8f76803f0dfc06880c930b60e140cc8129020a0cec141828f005a074c2a081170ae658941c3930701e6007c002804302ba036408dd04f210a1d1c84540f38e2e0eccb3196d8803f0dfc9028387260e0dfc06880c930b60e140cc8129020a0cec0768283004e02fc147802d03a658940028043052a007c61040c9851e045c2b983852c4a0344141838706fe0324983811b076603cc4f3920523ba442408e8005151a010c00fcbb5003e2f5208ed1b924c204cca4a40f381920e14b1280d105060dfc0b980f28237032414781170ae6141c0b9813306fe0f1c3ca83852c4a034414180f381e6010a089c6e515cd0326147838506fe045c2b980d1070e4c1c9c986e50dee47042858133076651e406440df81be2cc2084c33b055a4e7a079c01d02ba036a06fc2b91a51036e7d381811e7d03460218387070a034406f81252c4a1c6c141837f01e6036c099877f310e001484480f5240a46e429793991496208207ac49319d202ec1a48b3681b70e141bf80f301a236945f28117070e1c6c28280df024a1dfc07f82e100120a0c0fa9625000a0a549cc81bb0446036c2df82811bca06545ba40db8b921e541fd860b01b503ce0cc857300e1037e38d82e30dee30142e1850a81a30e14b12828303320e1c1bf8071051e4e242b980d105c60b7c17286ed05524704111939f02661e540b980431bf21d6c002852b1caa1d1c06c40d1833201c42b983ff075e0dfc9c48295070a589427f804327ca0e14141838703ea1d6c1bf800501be2f1c06880d91ebe279c25140df870e11f206dc75b200a430206cc0d10bde114a06bc2f320390346639834918a1032682e91b7065a2cc2055c3850039008633e80208137098c0214089a1da2d82034c597077d00c60188e2d0809019e2b0812c80633ed410d8031013e0df41bc8cb900ce02ac070815b06f202241bf81b706fa50dcbc4836f04d200ac013809d02521c6c03485bd013501a6034809b9d42060c83b406980d216fc2d292ab26ba17cc7499133055d019e018837d013e0de465c93e500ce0324068806901ae11d404d83e90a2e03840db85a70bc9035e01880e1013e0de4034808927ca019c1be8cb9036e1724233846d0a8a026c12a85170c920cfc034875b1d261d1c2398cae81a736145d040d181c2056c1bc81b70b8e16f405593e500ce0dfc757913324562d1a064c37901120dfc37286ed0dee38fc3bc40ab81c2056c0db8265286e02fc0148027025202ac37682a525b60dca055c3793185026e83481831d31022668181831be900c6843809f04363a940c1803101120ac416c93e5070a) (q (ReplayFast.packedGroup 6 0x1c6c3b5815f022203b427a811300aa05bc07780eb187213e40928325079e149caa38117067e4f4c1538ea120ee3f7c0c48006822f196c10a821304d5044e15294cb07a10446088820c81db532c076411183fa2f72082d3e52065040e0818b31022205cc01981050b1a3ed2082c10516610446a078bcd0e0a0d2c1d493730f422e145ca91e927022f02081cb31001e040c082cbcd0e0a0d2c1d493730f4247a45c28b9523e22f02081d40f02e600cc7db40ff827e293a070d0cd0085037e308814681b3136c34f40d188161254212813080fb058403e409d827e1d6a049c211013a099c13840819e4602fc581407d86fa0e0c04080d100f9005e002801680fb01f4040838306fa00140498172814316fc9724093aaca13a2040c0930102028403e8383088e001406c838301ce111c1be90ef01bd024e03e838321f2024a06fc01d151a037cacb913281bf2a34803818117f9036607381e902ee02d401381291eb9028604084470706001436197df02de07eca2e40938102111c07383830b1e028480c80b48103020406f838306fa001408180d9046a01840f98bd50126038479140818126038403e831d0706020406f837d000a0074a1e8bd5046a2be40f9970502ba2092049c07d063a0e0c04080df06fa001402a809301fe036457c943d2e0a057469940ffa65a39c4aa640938706001411a407d81fe01f40fd93c3012602861c180050ece037c2c780a1016903fe1c1801d03ee4f0c0fd807d07060df464f89d9000a5e84b2184050b1e082410280fe81270c640fb838306fa001433d90ef0126575c00e80ff9e462f5206fc38330d2327c18e40d987060072049c38306fa00140fd81f707bd0206002837d00c3081411d86450829005e00b820900c2020404980e72c865e8406c95652712032488b83b100a5036600b820900c2020404997a106fa36b4b558e7e81270cf419f837d06190206030801701ce08243b580812e6e0cfc37286ed0ef2024c05a802b01b2021407f81bf01bd03fe0428209067e5c2433b80df876e044a06cc01701ce024c05a802b00c20824040833f0dda5cdc3b586e50ef2503c19e837d29720364b84970b0cee044cabc8d3881b31bdc37281c301be045c1cf409380c20824040833f0dda5cdc3b586e50ef21bdcaa280168103005c07382092c86036404081bd19ae616c00b97a100c2005c04988032685036600b80e70412590c06c97a100c236b448e80ff005a04447cc81c281ff50c400b40d982c20df40fd93890639018600b80e70412018406c837d287a4e247a0964281b301840b1801701ce082406c970b06823e248c49643004e0cf4094836d19a2046466f91331eba15842258afc81b3058c00b80e704121dac06c9737067e046437286ed0eca3d7402140d98192005cbd0816319ae5f7c073811919a20dac0f9969d0cae2d1c060cf7f204a0bcc82c40618aea336c00b4007a04a40fc7508d2503c23bdc12b8006802f005c03086a101fe08d200bc01700c25c1c060401781b215d400b40ff87265c1c88b40d981b20824350823503520ce41be82090d4208d406c81a903260cfa06cc75b002d018600b96a1062e3b1c3ad4017832a0e4c350820923fe5e3c082819500c21bb419f80ff133203649e98235036a4f940a28af92ab6000470480170e7e06148d98ea71f0640a477d909d006e050c12587f517be0e945f1401785621cf400b814323664494408880103162134814418b80b2390c77e861918c905168d98b46802f3e1441c801681b3065407f899927ca08d40de820900c21bb419f91ff01b24f4c0da83932ab6416c27a8593022e0f8c0008e8f20223dac7709057006e05143fa40ff84120184376833f032a06dc07f40079efe3a8484c8fdf2162050400340ff84120184376833f265606541c9955b2f1e47fc78b8af901fe03bc0ce84811a8a035c396804281ff082403086ed067e06541c982350d420ba4995955b000203fc00e810523fe2be40c5818527be42fc0cf8837078d062e35082092f1e06cc02191830316401a0cfc5c32e0e462c0e19919078d0676104978f23fe1324042970709d103fe7479011033e34947704061833a01840ca82090d4208d407f81b7b0b60e4a07fd4b9067e03fc0e186e5010217f20dad3d303e50676244806109da42fa030c2350d422be4104978f032a2664174860700c2417c0ce819f803a3a3c0c58f3480c308d43508209032a266417491ff00c206544cc86a104125e3c082823505d22be43038043033e06ce5e38b471b1e3114acf8c3b1b6a2f5a0cfc195133208d43508af904125e3c174860701b2067c36b82dd03430d2c00e419f803a3aa40c58f4c80c30dac030419d87fa562c5e341939116064a0cac2350d4208240d48339067e222c1be81939cf6010a0c2c8f10c11041657c836d0f324e4a081d121265a041419d406d8cde5bf44ec810309fe51a40368427089905fe0bf8507237a4f0c0e6872d0f22027a0bfc50702db16f485f413f845e04dc26184c100a504de01f85d2803715d400d40b7816e173a097c73b2811047e1b182a30e5624f2058c72919f101ae38d84dd0cfa1c6c9c1806b04160b04092829a80d719f49c18237047606f405880b300d6061208dc7332571042e00286c2821319c48a588b90b4903d674f909707ca4292062c0c50d320e22079c317052a) (ReplayFast.packedGroup 6 0x5cc01f805718960cc404c40a7933a006401f92052ad236b40b9971900ae029c641962f03b602fc08c862881970334a1b803e816b2c2c58983c3161101de0068076813f154c0a3857e81330db4a05406d8dfa5364bdb938e80c75f6c0368d3080b3101404c9775024a05c201dc033008500dec60833d0676194410a82ad07a900c60a78042800700ac7da80311df200ec75281830196000c01e80311df23a940658fb50306000c01b8005006242e482d815100b200040f690c10eb60fdc3a392170b4e140c85f403d85b201f201dc02b004e3042015cf5d2066027c11380e72c9600041168233016a0164015817f1c5a3ed47a48ef920021be407b80cf03ce00ec01e81631fee13dc20081530bc2582c0dc905b0fd20524c2c403d9e9242e456083e307e60fa49d783b72166429c371968b08c900ee15882bd00fa416a013c027006b029485f4027a17e55a47c0802701a6002eb258ef9044e000406785a7001603ac2dd80b5217208b401590012cd200ec0f38063214d002e7f182270002592c02c85a72166174c00d84f9213600f41f6800b20b60b6401a8e6081a7039c0ad84a50169009e7da916d01ce056c05080b5000a009c09481092e6e44cc06941a780fa010a0cfc0eb0806014a0cec0a50b91066e9c594d91965006e876801a807343b401c413da1da04f20cad0ed05ad064e8768e68832343b4638418ba1da39020c4d0ed31490616876895c830343b44ac417da1da2e5a0bdd0ed170d05de8768b1882ab43b45e64141a1da2f4209ad0ed178504468768bc8815b43b45994085a1da2dd2034d0ed17750106395945e805f083c5cf402da1da164c2b0803e801b01a42cb937925d215840569143309600141bc837d022200349f2802f005a009c28383db0b160214b2f8f11008103b68769730806703b44ce836d014a03b485f80d7216a26741af93792e1e60a42d381731f6e034c243803302d6162c5a74033a1da00e42888939126a2d545868b9f069225d41018b2727de00ca076d0ed014a04d40b98fb7007236040768b550692047a076d0ed02d600e48ca9193169e199498880ec826b02942b0801682072cbc1a98bb680bb0d3402e40cda5d650dc2e940a7868613ec62a40a5814a05cc2cb8595019a2e9c5bd80a721da2e9422f98f306962324593879d06a603ee9c58b9c819b43b4052817302d2165c2ca80cd17a22e1c2f48221179903362cb859510ea03348c2884710d223049e0938b01f60d4c5978b2301e263cc08140fb8b2a2edc5bf80f131e62ee2066cb89081a161c43488c127824e2c59a8353177902968768135014a3e040aa90ed0a22029409a8f811f6a03ec0188ef90b4e3f8c06695950282599a0aacfb501f614442d385bf0b7a42cc85c83f3248904d687680a5020a14b409a93d100fa1d6a09ad0ed014a04142cb85bf02aa14f42ca93e5026a42cc7ae802706f25e248538ef908ae43bc3e2416faa3a4d320b2d4d9117e217c4248661091654d488986d512e5050e34d97dd07ae4ffa08fd0ed174a2e9c5aa811f167d041e083963f02f503f6346820104820c7c3af8b470a5e25344a88b2f0546072c3978705068e503440481d904a2206c40c814303da1fe444393dd04a647b40d580fd019e14641f5976e81a3198c06840958d06025435740938d724bac049823e82c30d2c021415f8d4e2c0a0a3d0ed179a043c021815f001e140c0a3810f0086057c281800f21da2f343308bcf003a0d245af938906a60d7c1ab8dcd1771057e8768bcd008619840af8bcf16920d5c8bf89dd11921c0c382879d17722cc4a6f835316bd057e3b4804321da2f34330810f175e057c66286a506de0a0c00882050e723fc42028bc1046a2b3c61a868106860d645b98dbf166212545da8cd282bf2d2458b814f16be4e5c1b6834f27262cc4a53916b06962f040cd9014828f00741a49894821f051c598815f021e2f3c38a8bcd27a62d24c6f954f11921e741a9938b1771057e5af814716621c545e6815d818a010a0a3c2b1021e2f3c02181031745043e5d1876300ae43b45e6866102ba2cc43828807069622f445b91bf02be051c9bc8bc1169250ac08784d31729051e2cb814682bf015c5e68b310e0a2e8c0558b5e82bb015c8768bcd272e2d7c062c3490189051e5ca8599190a2e120a2c893240e555a00bc34f002d04be2c584a7300904b63b987750d961b3431981a706510466330804f167e2cf46428b3a822f158400c4113a7ca077c09d4111a73e0e6a049c69b012503be843824d1df103b65ce816b16b103161ac801c80db15842d2405d800e61ba02ac76b2582039431180c4800f03b402a8013054a001c19f805d000a642a02ec01d1fca3edc0be8042800f044407680550e361dec1528113000e0c5413784e6800f0444076805500261c6c3bd8007133236b46668d7700ba01b40774113a7860f42088c0ed00aa004c0038017802e0b32009c0130b3d015607682a506da55540648be52abe0c5415f8055095e1672077c2cd236103b6097800704120a9419f80ef098612d425f835501da4a2c2d08593025903be07682a504120cfc945800701de0c4c1e8899917f24b940f484b1025903be07682a504120cfc945800702de01541fd84af032103b618a891d02b64862003c403054a001c171816505ce07ec02a80ef03f2010a003c403054a)))) (q (q (ReplayFast.packedGroup 6 0x5f4075810501c902ee07580f7028205f407280bb020b4b4c4668887025204d4c498101a49e01a205dc0ad083a05f43948761030a1aa4014870131e62334465887f10be493c034865f0c3e21e4a2280bb150a21442f383ef0aae135424781e71c8d03de07580e50d0a1aa4080858b023203dc08281252f4a2334464879d025200a492794d50cc25a541a1885f10fe2cac30f88792e1a0b0c42883a30362120c13b94868253162c0ac41258cc22c9432a870502c25502082c0f7023203ac08086a901ca049408288b72192374cbd38028820b04a496988c9231a61442c5810482534e2c5c74125a1b6040207bc11901ca03dc080924f0232039496988c9231a2334443812530a22e72092c70331261984a9f8b9e82332e64080866101ca1aa408c8bbd174e492c862802882331c0c330953f174d04160ac875c82030394082810100862e9cc2888691182043e40394ed27162cd41a48bbd06a62d8a082c10101ca4b4c464918d30a204145b4410d964246545934105a5a623243ce88cd10be21244208661090e53ec33988630ada4bec1dd83c103de5abc9c586fd075622243154101973203945b39195171503ae07285a301d605f45cc80f78cc2464c5c540eb81ca03ac07b801501ca122c35487032a460404969924f1779040633088c9017e493c5ce40f781ca03ac25e8cfb174d03ae0a0986d3029039607b80c581fe039407584ab00324cc402180eb018a12ac1b6827301fe2de400a80e50d52027c5c2817b001e63eca538b8081b31dac38d82a509b203643ae40ff81ee039407f817b29b222fc44380eb06da2cec07780d316122e04bd585e9170903de07280ff02f6536445b90c9171245fc59d40e581ee17a40bd8b8301d654ec5c480e5008503de5c18b7901fe03ac0bd953b01ee2e2207fc0eb02f61c0c3828b7f06a62c8a075cb5102f62cec0758b8901eb36f402140eb96762d440bd80ef16120d840758975164503ae0778b09167605ec07580f50e061bf45bf8b8503460c5c43e861b170503d65a8818702f503ae5a880a302f503160bd8043018a2e24001800d01d20dbc5bc8b5116f62c241938b3a818b03ac07f80f5018903fe5bc817b16461c1407bd37316f503ae07a87810bd22e1406280f70b1603ac5b240c5818a2e0a07bc043014a019c2b080f5170605ec59183510a82201c9888507117e5c945bf40f581ee03d45b240f781ee15cc2bb84bb035d03de07a8b650976042c69840eb971205ec5c286fd01d503d60bd80f7170a1bf407a8b8901d72cec3e280eb06d624dc58440f581ea000a07bca3101e22d945bc810101962e045c4868930e22dea07ac35f16760db45a882a302f603845bd40ef86de1a9402b40c5808603bc06298aa81df05ec59d80ef06ce60645c240c5818a05ea077c17b01e62e0c33080ef16a2364402140ef82f609043c083170ed60a941a680652d422cec0f993e5235a23243ce837109b2168c9c580c10e322dfa075d389170a03a45c4817b16762c8c182830701d62c248d6836711962324405879d05f602bca0581c517021bb492d94d5170503ae07480ef01d62e0a077c76b086903ae5918b3b17121cacc3394d502f503a61b6800281cb2e144ed8b830f022cec3e280e51612143ca30821c81cb1bf438f8937235a0d9c5b288c922aa1e7433293c116fe436c59140d38d3a015a066c2cd273a0df43ad400d8006165c2b0800d0599032e2ba80fe81874dcc5b340bfa31a1e743f292d681731dcc3ba86c726dd02d60b598a3014f45340964093840a050a043c85f110e1a8c2cd91f116b6008e390802280d7162c08b806a81031ff497d4045808a000a03ad18d0f3a1932039c0e90085016e0148f0b2dfe027c5c7405980b22e443558b7880b3016459d8513170101662a986610dfa54fc9a98b9e80af000c21987968053051c5e3400380ae000c97f920513ce1da4146805b0d8616fc049823f02ea1644014956a80af000c97f80810b7a15cc2bb8057010e01640398f1c80b3000c97f80810b7a04cc4f3876928c201d44bd8059043501d64f380748103020400880028103000cc4286eb25fe04cc36e85050d4a279c3b4808107fe08fc07284c9042210aa040c9e700064bfc099988501022d1c36e899d0ed2043409b9789000a00a41089657018502064ce8003310a279c90284ab0d4a5c140a380810b4e2e44498817d16f224b45a9820301470d2402140818006621497f81330dba267400c89e7240a0f843b4810d1aa1015e04383908007020493086dd237204cc4ce89e7240a0f84001829507224f140518f23016a429a001c08124c246e42de84ab02661a5c002805702e621ac0014081814e02045d040a7810248144ce89e7162a2efc5c18b931eae220c29c8b4681474bac3614081933a006402b80a701020b3401f80a3043502064f3899d0032032c9028057000a02e4b8c93892872076c03e808081730014000805713ce267400c80cb240a02e479181c5017e00e401780ef135604cc9ce810e817f3e9c1268ebc81732c145858b13161a241c05c8b08814f029c4f3899d0032032c02b8173017e4e2403e40bf800a26746b492052dfa076c04040a3933a006405181370266001489940a3933a00642df80a7133a4814b6b80eb13ce028c07a85bf0266169c02b810521723ed47c08d510bc9029e4ce8019014e) (q (ReplayFast.packedGroup 6 0x394c148039174e1a3c5d1871f302a19a437e8b9d0baa010438d8b2700de035c3b78043117e0d2c4bc8295007e4d9a037c039083a158402180a506a1010601c8b9d30522e9c5d1871f302a1bf42ea80e5305210745d3868f00ce4bec06b802d117e22dc4bc90c922de001401fc001048a5f745864039b02a2da401c803f0976010416285d3056a5f7a020c4bb021500fe25d866f007e5e8c07285a526c638cc05b98f901c63124a1b403f807e162c254403f8976169408580b68073611c5b4402181ca54045ad401f8082007c14a8671220204d490f806f007200640be8021010a5e8c0498194804300640a0835f234a23248c692df3029007e01f801500720d7c010854f00320504088801f1aae021200fc02100de00fc03f801f0af615e40388043068a022410491ff0166014c66f839280df00e41af801902820d3c021806f0111007e0568359015a00840418097051e0a4c00f4083807e02b4041817701e6044418b871b002a00e41af8021000a058c8de8cdf25ca00040738235038201a432f808d0c1e1ab408e8eab0eaa04d470f87372901023678b80190282267c7f484950109020e00c81410482062401c835f008601be112981480c30c5c2b44039803200e4020803f0b3e422201cc0390c521dac00c814106ce05dc21a8111007218a400c814106ce05dc010804100de018404182790aea337c1c840838632007a037c0190121018614580bd024501062b28020807300842b28061008205dc01c8303011218a4151801902820d8c395978d1196202c17d81c501da3c4c2d1908880c301040bb8039062e02b40108319011218a400c8141034e01bc03083431b190186395866c808300842ba8041004200e418b80890032050431483632fc20a0c0308111033e28f2020c0390042022400c81410c520d8c1c085652fc2044451e840300a603ac05e97fe80730224314802101920d0c01c8177007e0a0c1c88cdf02c646f49e181531aba053201fc575004100e6151801900820502010c039003205043148363011200843b584d90e6e1b943a940218072008400c8141007e0234a94862906c60d9c044817701064cac0d6859f1af5020e3148019028200e41b1834f011100fe01c8019028200fc18680830c510236314830d007200640a0808386c60d9c04a8088807f0c5c18c831b027e04440d38019026e08f4048403980725a443ad8317008601f43868083026e00fcb704083804218a43ad8317015a0a7c00c8141060604d4021807d0bd205f48d288cb10160bec07681c5119a217c01c80830272005404785a3013202341b583751f9a022204cc48307fe12bc235811104ea0a4492a8068811f023c84483fb06d60dd40448345032d02567118176807318a43ad8317015a0a7c02983030032050401081350e4e025438587530e6e05f401c811122e2232c40582fb038a03b41428090812b0c5c056829f060600640a08021026a1a24393876100d21c1c2f4817d007204448b8860f119a232c443880b285617ec28c82fc8073014c18d8021026a00640a0809d035e005425f84b5010a03948d2884b118d008639a933080330414443808b022202a40bb86290032008409a97ab2dea06ac0aa806907721ccc3858755278a0b42010d379003318a404a80150116044401c810d0d3a034cb82859b02aa60540be80190e4a154c3b184d3004201a455f829d0546026404440218116044400a81550a1a0214208869d0e721da433a82b7004205e417a84df21b61c5c0a5810721b104363148105110e022c08880a902ee04d4bd596f502aa01a4023811a807302a41b680890c5205dc0218039112620744349815300e561c07292e902f900e61b68038812b041444380a902ee03a40448629021a5404a8180e502fa6054206809502890436314808b022202a40bb81352f565bd40aa80690be2046a082d815020a0224433810d010a49940b48442821b6054082808910ce0db415b90ef192e0392082c31f103602a40bb80430072224c31440a981520dbc00140a981524be40be40a9b02a041425593fb0152010c882800e820b022405480ad220a055439187010c76010a054c01501160444288801900864f4c01c817310fa027c7d840958072010a02fc00d00be04445d08b71232a2f2a02fc00d0176025438d805e812b003405d86610d0a11542b085a70a22025419b8b77174e019c06b8043215e043c45f884110be5adcc65984f0d5e1ad41d180a904ee07bc9288a4927ca474a04ac00d01760254c81810516d1025600680bb012a640c5b44095a32a1d7202fc6e50df61c3438b80290226043404a805f16d9025601486610d0a121c8ca81a5012a334c1af940b0325044e5bb8bbd06f64bea05dc085022602ea033c5612756010c05293e500cd044e03c80e5010a0416243811280f34aac2b084db0e6e0b4c1e68595189e041403c82c6822700ec07285610b2a313c85a8105894e035c08940bb8d5200a40a098f3119a217c424856109b619cc2b683b903161cf42a180a500850246072868501ee05040be8091010a61c4c0a409181ee05040be87290ec206040c280eb01ca1a14354841d0b1602ec158871b020a00a4c7988cd119621fc42f8853109e493c03485d50cbe1bfc30f8879288a603c5ed8a850aae15542688091091e25b4b0988a505da148a082c0f70282) (ReplayFast.packedGroup 6 0x2c0400f80331656493c590941d116e43248d68b1c80670004330870309c62c7200fc001163a46b4464879d251e5074595807f1641006617c8001285222dc8648067163a46b458040058002001403140018002007c0234001800202140808019007a02b4019831f031218a40008085006a2334443801f02aa01c404a9703026a01ec030403d8c5200040428019006a232c427880b003e05540388095007a0a7c3808307102e493c04c8069002a1844672813502fa01ec0448061038a015417d809106ce05da01ac071007a1cac8d68177061e5e44072401980020214314803d003e055401a97a7015a232c4278018806b0004042801f02aa0c7c01e86290e560a940c4834d249e0d9ca17835d00d10066b7f810080030004331803d0d0618a43958185030260542058019002a125409880d1006a45fc13f8c3f1082217c46783ef2eb253dc3cf80d5071d0066c0a803d00021a0c03e806f00320dac87740198002107400c80770176039203bc03d0c5205dc0378595069e082419f91f1053a1bb437b812b026901be0b48067007a18a4395817706ce00f43679814800300042059814800301bc034866700ee01bc03485d5012a000401e86290e561d8404b81770d220d9ca17834f041208ecb8488cd2bae07cc436824704863b52037c01f02aa025401e86290e5601bc0418097026a05dc1b3942f06a6232c056880b015d01f6c38817c805b025403e808e802f00b400b405f8d52017a013c027002d001600280168027004c00b40ab8d52066a02dc6a900b5027e354809e80c7018c00b40a9a9d6005a02ec05d002d00ce0198016800f001c00b405580aa005a053d811002d027607980168117022c00b40999462005a04bc54d002d025614a80168127395c00b40918a1e005a047c86b002d0236bd8801681133ca400b4083af96005a03fd4f5002d01f634c801680f71a5400b40778ce2005a038c66f002d01be335801680c31afc00b40518d86005a026c6fd0e0a2cc2024c04901d24e5c8b1800f008500d633182aa805300d40144047832200f201bc077000500ce1a68006802f00cc01b8ba102221d7c0728047002e0034227950129fe2e4c5ae8b47177e2f1c26982a30dfa5d0cc4540478066039401b81110cd219945b891c5176d005e088803301ca00dc00b91c5176e1c0c0978b9317964dcc5d04017974204440238b5d179600cc0728037009a2f1c9bb8b930ac2165400b404d82222dc43348ba1008e2d745e5803301ca00dc03c8b9325be21a446088cf00864d645978dd300c24f4c1af8814808f2f2c01980e5006e2e840888047238a04bc5db8e891725011e18f8bcb174204445b88b47182a1cac9f64033974200dc088803316ba011c5e5800306be2d1c15180e0808f00cc5ae8ba102223df40214033806e03a45e58b470e562e843b58043009a2c54019836711da2e4a01fd17700ea22dc46491bf05961e0a01bc111174200dc03a88c9007e01443b988b7237e011c5e58787230a0d7c0b490ef1829011e0888ba10ee622dc8df804716ba0db4b0e80ff081a1e22023c11117421dcc45b91bf008d00de01f805100de22dc01b8bcb022201c40518b5c80e304449cb8161165d01be088938b25f601ba01bc34302222e848df90c9230a1e1c8f4816906420d7c5df803716b9014601f8ba102221bf43828703178e2cbc5db8565062e493c43e875916e22f2c2428bbe807f2e4c01f804316ba04445d08d85069201c201fc11117422e4c01f8bcb26e61c143818102807f2e4c00a804317420444024939706da2f1c0078b2f294e0144927803e80e3029cac3406f96e2493c5db40678ed601361a7807a80930db402040478156010a01ac03502a90106020873300065e62020c781007a000c94487330f261a8c0208049009a2d7433f8661002a03145aa840d091602fc422804702dd01363999885251248143c0804d007a2c545df93ef01f901360268733310a1e0401e8b0d0cc24fbc5938785167d013603380490a221ccc3c986a30cfe1e043a093ef007a031409e8661081a122c05f884510e2226422c845d0b5616bc64681ff009a0fa4067854f052e0d6a033c003002901269ce8769074101061a7873327764efa01fc01500322e4c5d08bbf01be2eda01ec019028100e618b807c804f004c0168b77217e4bd40528b98800b001401386470c9e44dc85f4027804e00e462f8043007a0d2410e8b4e807b004c01c8b730dfa05b4016801d06f2000c5bb937307522d9c0b380e4804f05b40028043007a12ec6978027005500f62e4819d021100e601e816d007100f620e8005008600f439697a11eb900f620e803d1d4a5e84013403d803a060c7da817330b6001c3614039802600b485c80050002063c3548343283a22fc46088410fb210a4c278039022a010c9f28f81007a0634024827b20b60354a1f4039802600b485c85a70816507445b91bf1e9203e445f8841309e107493292df02d200acb08401381e2032c0094035802600e401a80428027004c01cc0d702160b12009c295217e004c084402d805a6044072402d805a00e4c0a8ba30dfa2e2c01f80412f722e9a020cb550dfa000c1af836f161a0ef4021403f974600e4c0a802d007e54ec5d3403f97161bf4bdc402d8072107401f84b1005a601201fc039083a00fc38b8067005b035c085802c807f))) (q (ReplayFast.packedGroup 6 0x1e49c0804b0051001600780070002162c0028009023200441d185fe8023010c0028001001e001c004810f117e21fc08c91c5177a1c0ca7194dd179e04a45e24009800a001c2c58043001e000498880a5177a043c45f887f00120e8ca7185e9179d00262b0935d0012141c38d82f6800b001c0168004801f001c0008011001e039407b805f000e162c0008011001e03dc02180a5002a1d0c45340158002004400780e532061d72007c007001e162c2538015300a005a00ac0430002001c0088015100e2c9c1b8875c802f001c00791c50022000400b97a511921e74021880727164ddc59583711771005e003800f238a00440008b8f0e0602ac0218015800e003c2538011120200a42ba801b00721d6a007c007002e000400a800f16ce4ddc5b4400f802a248c00380110b2a4e0403c8b6f001e00a200ac007002a005e0148007002e010c01c9306802f006c25684b300a64c1a00ac0110e3e000437e986725f5004600380a70002001c00980290dfa005c0729195000a00ec0614005800e162c002400f8e3e000466588b7219245c445f885f110e19843af988900da5d5c67180250492057a003c0070092008c00a8001003e01340218263001e022c0a38ccb117a00c4008802f294e0d7c36d8b37318a2c0a017c1470002332c45e884f100a00bc027863e805f051c06e881719ca5bfc0d88fd9005d00460a38001199622f4427876901de0dbc008820505063fc44f6804f080a08e433b805a8063000466588bf110e012458e8b1f030e2c041b791f7294e0714bab8b2c805f0004330804916b20bfc3c2845501de2c4200fc001000e022c39980410092008c0218263003a0eb41ba987e8033098c00e40078046001c59a8b4d053e00043828ba7003e0d0c1a78b631b0200643b9401f8002001c011801f1669008e003802f00622d8c011805c80630574000402f8116008e00a8001005e051c0198023006200d40278058806b008c0178147006231740198001002a00d404f8ccb009200040a386fd117a213c317861716b60a8c6298b9e806b051c3b480010dfa19845c886811b8e185c585808101de13f45b34031804600cc0248001005e051c37e80150cc21a74a6c8031006a015c027803d00e62d4a01ac0330062000401781470dfa5364011801506de010c45b91bf009200d459b9587167900d602480010cc200f401a8b52807b051c39288bd109e214c00086fd013e04846294035829e2c2a018c02300660124000802f028e1bf400a866116aa536459f8b8b117a1c9404f884f0086546c0a78b9d2ee62c32011c033009200bc0008661004600c434e946306de2d545868043029e2cfa018c049028e000401a80ef00622cfa01ac0490002051c4f6804f006300c46e38b0c804700cc0248001005e051c37e875f29b222f445b884f237e008c96b80e513da013c8f88f3b006300043308b1300622d6a011c0330e76000401781470dfa0054011869d23e2181407283b91b89008e38d803309a21a7c000802f028e1bf4a6c88bf002a00d4011804e806b000437e80e501de1aac0b28b128047217c4438049028e000433086a30b3627b40ab8087004600c45894033800200bc0a386fd002a1984003875f169a25944b0875d06ae332c45f88bd110e217c42780330a2200d45e285df018e26ac355975531f61fbc06d86af0392054417585590936441ca0284d70f4500d60178007169a00043ae83570066051c66586fd0cc21cf401a898109a212240398b62806b00bc0038b4d00021d741ab8033054622bc5b14033828e00540008ccb117a213c42986fd000e2e6404f84d318a6339c176851e805f4fbc2d98007005e2d8c5cc80010086043c45b91bf2b0e2e9a017c00727de16cc5a693d300ca07ccb50834d04da16cc00393d316362e6418b80010e36167c060812708e213d402185fd021e1cd445f8bc5110e072c0d58f610a2e408200cc8b7237e43d49eb40078066001c00c8001006a02c41d48075005e232445b878723d246fc1af918502d2621c3fd8b52806b00045aa8b3f27a62c348d688c90f3a4a3c01e4033800200cc07a8b3e8067001c02a8000800f000405180190002001c01980351ef22d64381937327de2d4a01ac033003200049e9803f16061cac01a403f8032001c0198001013a626442340338032001c18b834300021e045aa8b3f054a4f4cb508065161a4f940f991ad013a23243ce80d90b3e4e2c06087191739001e1a1801900021e040198b55167e1d745d193d3000e025458691ad11921e7401f8b9f011a03ea01fc00127a62c348d682a5131e00f61a98b9c80670d0c00c8001006600f45af937716a500f6000878106ae4f4c01e816927ce4f6437e98de807b00fc00382a5012a024c19f40338f020d5c0008033006b5cdc9c4816906be4f62019c03f06862cdc5af8095000202a45ac86651176464c3fd402f80ea232405c40198f0200cc00c8193023d006600c8033008e0004382803d0ede22dc86491e9237e461401a80e526e6010c01780b523e22d4a01fc03f0001015605a8042808f0584000403f93b6051a01ec0010c5a18c40b0803e806b00040b083a880670d3c0008019003f06840214019964e00643c083350002505c3c38b2111921e749c5924f1655006600c800100ce026a00cc0191662000458e801f01ea2c7a00fc0670002) (q (ReplayFast.packedGroup 3 0xc0068043006e00041148379001219840248147003a1bf41a48b53166e2d54a9f8513004100360048007022e0012005c483000200243308005000e000c1b780490016081c0cc83790142010c00e9379019a0d240a38b5b166e096c582400b800e035c0078043000a001c006813b0012045c166804902e63e048b6821b001600aa007c005000e000c0048117059a1e3c06b804500921da4000804302e6086c10f801d00d6098a004c08b000b003c00480070002001402180130052009c06b809500a100260008043001e00145bb810f116e46fc0048b9925be2e9a004c001001e00145bb8961000e169c288805f01ca) (ReplayFast.packedGroup 1 0xb000e0014001800d006e0004004804904520de4021800f0b660062007c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36320 : (runProg 6 (evenMask 217) (s36320,get4 s36320 0) p36320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36320 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u53 Z1038 53),Z4596,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5299,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,(R Z6586 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z171 68),Z3784,(R (R Z7781 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4783 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2029,(R Z5534 u109 109),Z2029,Z2029⟩,⟨(R u53 Z2807 53),Z6809,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4042 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,(R (R Z4921 u15 15) u79 79),Z1367,Z1367⟩,⟨(R u106 Z2181 106),(R Z6014 u46 46),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2950 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z658,Z4246,Z658,Z658⟩,⟨(R u96 Z1643 96),(R (R Z5007 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2293,Z6294,Z2293,Z2293⟩,⟨Z3211,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3611,(R Z7624 u47 47),(R u65 Z24 65)⟩,⟨(R u86 Z1113 86),(R Z4646 u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1931,Z5336,Z1931,Z1931⟩,⟨Z2678,(R Z6674 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R (R Z7822 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R Z4820 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,Z5696,Z2055,Z2055⟩,⟨(R u117 Z2845 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z469,(R (R Z4068 u15 15) u79 79),Z469,Z469⟩,⟨Z1450,(R (R Z4940 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2213,(R (R Z6098 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u57 Z3001 57),(R (R Z7094 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4324 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R (R (R Z5032 u15 15) u79 79) u109 109),Z1706,Z1706⟩,⟨(R (R Z2451 u79 79) u109 109),Z6350,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3341,(R Z7359 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,Z4690,Z1129,Z1129⟩,⟨Z1967,Z5412,Z1967,Z1967⟩,⟨(R u117 Z2737 117),Z6725,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3878,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),(R Z329 u79 79)⟩,⟨Z1305,(R Z4853 u78 78),Z1305,Z1305⟩,⟨Z2073,(R Z5834 u109 109),Z2073,Z2073⟩,⟨(R Z2909 u128 128),Z6934,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4096 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1499,Z1499⟩,⟨Z2235,(R Z6154 u46 46),Z2235,Z2235⟩,⟨Z3052,(R (R Z7151 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u86 Z908 86),Z4374,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1776,(R (R Z5048 u15 15) u79 79),Z1776,Z1776⟩,⟨Z2491,Z6426,Z2491,Z2491⟩,⟨Z3412,Z7428,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,Z7736,(R u4 Z153 4)⟩,⟨Z1165,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1165,Z1165⟩,⟨Z2007,(R Z5479 u91 91),Z2007,Z2007⟩,⟨(R u53 Z2755 53),Z6764,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3986 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R Z4883 u78 78),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z5868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4117 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1564,(R (R Z4977 u15 15) u79 79),Z1564,Z1564⟩,⟨(R u106 Z2269 106),(R Z6222 u47 47),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7224 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4494,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,(R Z5215 u91 91),Z1817,Z1817⟩,⟨Z2560,Z6506,Z2560,Z2560⟩,⟨Z3472,(R (R Z7484 u46 46) u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z7576 u116 116),(R u1 Z9 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4606,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u53 Z1874 53),Z5304,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2662 u116 116),Z6630,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z175,Z3794,(R (R (R Z7795 u47 47) u64 64) u128 128),Z175⟩,⟨(R u96 Z1213 96),(R Z4792 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2036,(R Z5564 u109 109),Z2036,Z2036⟩,⟨(R u53 Z2817 53),Z6829,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4054 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1403,(R (R Z4926 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u106 Z2185 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2973 121),(R Z7064 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z666,Z4258,Z666,Z666⟩,⟨(R u96 Z1653 96),(R (R Z5011 u15 15) u79 79),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2320 u46 46),Z6310,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7297,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u86 Z1117 86),Z4656,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z1949 u46 46),Z5370,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2684,(R (R Z6690 u46 46) u47 47),Z2684,Z2684⟩⟩,⟨⟨Z243,Z3858,(R (R (R Z7831 u47 47) u64 64) u128 128),Z243⟩,⟨(R u121 Z1271 121),(R Z4840 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,Z5738,Z2059,Z2059⟩,⟨Z2859,(R (R (R Z6883 u64 64) u116 116) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4078 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1472,(R (R Z4945 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2220,Z6106,Z2220,Z2220⟩,⟨(R u57 Z3011 57),Z7109,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4338 u91 91) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R (R Z5036 u15 15) u79 79),Z1735,Z1735⟩,⟨Z2472,Z6374,Z2472,Z2472⟩,⟨Z3355,(R Z7379 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,(R Z7693 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,Z4697,Z1134,Z1134⟩,⟨Z1971,Z5416,Z1971,Z1971⟩,⟨(R u117 Z2741 117),Z6734,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨Z1313,(R Z4857 u78 78),Z1313,Z1313⟩,⟨Z2079,Z5854,Z2079,Z2079⟩,⟨(R u57 Z2916 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4103 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1510,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1510,Z1510⟩,⟨Z2239,(R (R Z6166 u64 64) u128 128),Z2239,Z2239⟩,⟨(R Z3073 u64 64),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z932,Z4394,Z932,Z932⟩,⟨Z1789,(R (R Z5052 u15 15) u79 79),Z1789,Z1789⟩,⟨(R Z2501 u128 128),(R Z6442 u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3418,(R Z7441 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,(R Z7750 u46 46),(R u4 Z158 4)⟩,⟨Z1175,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1175,Z1175⟩,⟨Z2011,(R Z5500 u91 91),Z2011,Z2011⟩,⟨(R u53 Z2761 53),(R Z6775 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4002 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1340,(R Z4887 u78 78),Z1340,Z1340⟩,⟨(R u106 Z2166 106),Z5958,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2936 121),(R Z7007 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,Z4190,Z599,Z599⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z4994 u15 15) u79 79) u109 109),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2273,Z6242,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7242,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z984 4),Z4510,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R Z5221 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,(R (R Z6530 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3493,Z7495,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,(R (R Z7587 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u117 Z1065 117),Z4614,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),Z5311,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,(R (R Z6650 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R Z7806 u116 116),(R u65 Z202 65)⟩,⟨(R u86 Z1221 86),(R (R Z4799 u78 78) u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2041,Z5576,Z2041,Z2041⟩,⟨(R u53 Z2821 53),Z6839,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4060 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),(R (R Z4931 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨(R u121 Z2977 121),Z7072,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4291,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5024 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u106 Z2391 106),Z6326,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3258 u128 128),Z7323,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R (R Z7651 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u86 Z1121 86),Z4674,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1957,Z5401,Z1957,Z1957⟩,⟨(R u53 Z2724 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3862,(R (R Z7837 u46 46) u47 47),(R u86 Z264 86)⟩,⟨Z1288,(R Z4844 u78 78),Z1288,Z1288⟩,⟨Z2064,Z5802,Z2064,Z2064⟩,⟨(R Z2881 u64 64),(R Z6899 u116 116),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z517,(R (R Z4087 u15 15) u79 79),Z517,Z517⟩,⟨Z1479,(R (R Z4949 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2224,Z6122,Z2224,Z2224⟩,⟨(R u57 Z3015 57),Z7123,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z864,(R Z4350 u91 91),Z864,Z864⟩,⟨Z1750,(R (R Z5040 u15 15) u79 79),Z1750,Z1750⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6394 u116 116),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3375,(R (R Z7391 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3716,(R (R Z7711 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,Z4704,Z1151,Z1151⟩,⟨Z1975,(R Z5428 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2745 117),Z6740,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3886,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1319,(R Z4872 u78 78),Z1319,Z1319⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R Z6967 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4107 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1530 96),(R (R Z4968 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2247,Z6178,Z2247,Z2247⟩,⟨Z3094,(R Z7184 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z941,Z4414,Z941,Z941⟩,⟨Z1802,(R (R Z5056 u15 15) u79 79),Z1802,Z1802⟩,⟨(R Z2505 u128 128),Z6458,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3425,(R (R Z7452 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,(R Z7759 u46 46),(R u68 Z163 68)⟩,⟨Z1179,(R (R (R Z4745 u15 15) u78 78) u79 79),Z1179,Z1179⟩,⟨Z2018,(R Z5505 u91 91),Z2018,Z2018⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6783,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4023 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1347,(R Z4892 u78 78),Z1347,Z1347⟩,⟨(R u106 Z2173 106),Z5974,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2940 121),(R Z7024 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4210,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1594,(R (R Z4998 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2278,Z6270,Z2278,Z2278⟩,⟨(R Z3180 u64 64),(R Z7254 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z990 4),Z4534,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z5233,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2609 u116 116),Z6550,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3501,Z7513,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7599,(R u65 Z20 65)⟩,⟨(R u86 Z1105 86),(R Z4628 u109 109),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1913 117),(R Z5324 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2672,(R Z6666 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R (R Z7812 u46 46) u47 47),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),(R (R Z4810 u78 78) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2046,Z5585,Z2046,Z2046⟩,⟨(R u117 Z2835 117),(R Z6865 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z461,(R (R (R Z4064 u15 15) u79 79) u91 91),Z461,Z461⟩,⟨(R u96 Z1438 96),(R (R Z4935 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2204,Z6078,Z2204,Z2204⟩,⟨(R u121 Z2981 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4306,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1689 65),(R (R Z5028 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,(R Z6338 u47 47),Z2435,Z2435⟩,⟨Z3263,(R Z7349 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R (R Z7672 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1125 86),Z4681,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1963,Z5407,Z1963,Z1963⟩,⟨(R u53 Z2731 53),Z6718,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3874,(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1299,(R Z4848 u78 78),Z1299,Z1299⟩,⟨Z2068,(R Z5823 u109 109),Z2068,Z2068⟩,⟨Z2901,Z6919,Z2901,Z2901⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4091 u15 15) u79 79) u109 109),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1495,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1495,Z1495⟩,⟨Z2230,Z6140,Z2230,Z2230⟩,⟨(R u121 Z3036 121),(R Z7133 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z890 u22 22),(R Z4358 u91 91),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1765,(R (R Z5044 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2484,Z6410,Z2484,Z2484⟩,⟨Z3384,(R (R (R Z7397 u64 64) u116 116) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3726,(R (R Z7727 u46 46) u47 47),(R u4 Z145 4)⟩,⟨Z1158,Z4722,Z1158,Z1158⟩,⟨(R Z1998 u47 47),(R Z5462 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2750 117),Z6749,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3963,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1326,(R (R Z4879 u78 78) u109 109),Z1326,Z1326⟩,⟨(R u57 Z2102 57),Z5864,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),(R Z6978 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4113 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z4973 u15 15) u79 79),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2259,Z6206,Z2259,Z2259⟩,⟨(R Z3102 u116 116),(R Z7199 u47 47),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4482 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1813,Z5205,Z1813,Z1813⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3456,(R Z7477 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3775,(R (R Z7764 u46 46) u116 116),(R u68 Z167 68)⟩,⟨Z1189,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1189,Z1189⟩,⟨Z2025,Z5523,Z2025,Z2025⟩,⟨(R u117 Z2787 117),(R Z6789 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4034 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1361,(R Z4898 u78 78),Z1361,Z1361⟩,⟨(R u106 Z2177 106),Z5994,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2945 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z653,Z4230,Z653,Z653⟩,⟨(R u96 Z1635 96),(R (R Z5003 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u106 Z2282 106),(R Z6282 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3205 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z1008 68),Z4546,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z5291 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,(R Z6562 u116 116),Z2623,Z2623⟩,⟨Z3540,(R (R Z7530 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u53 Z1043 53),Z4598,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1862 68),Z5300,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2659,(R (R Z6598 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z172 68),Z3786,(R (R Z7786 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z4784 u78 78) u91 91),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2030,Z5540,Z2030,Z2030⟩,⟨(R u53 Z2808 53),Z6820,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4044 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1394,Z1394⟩,⟨(R u106 Z2182 106),(R Z6016 u46 46),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2951 57),Z7053,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z660,Z4248,Z660,Z660⟩,⟨(R u96 Z1644 96),(R (R Z5008 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6298,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7626 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u86 Z1114 86),Z4649,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1937,Z5337,Z1937,Z1937⟩,⟨Z2679,(R Z6678 u47 47),Z2679,Z2679⟩⟩,⟨⟨Z225,Z3835,(R Z7824 u47 47),Z225⟩,⟨(R u57 Z1248 57),(R Z4822 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2056,Z5698,Z2056,Z2056⟩,⟨(R u117 Z2846 117),(R (R Z6879 u46 46) u116 116),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4073 u15 15) u79 79),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1469,(R (R Z4941 u15 15) u79 79),Z1469,Z1469⟩,⟨(R Z2215 u47 47),(R (R Z6099 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3002 57),Z7097,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4326 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R (R Z5033 u15 15) u79 79) u109 109),Z1712,Z1712⟩,⟨(R Z2452 u79 79),Z6354,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3351,(R Z7360 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3680,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1130,Z4692,Z1130,Z1130⟩,⟨Z1968,Z5413,Z1968,Z1968⟩,⟨(R u117 Z2738 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z330,Z3879,(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),Z330⟩,⟨Z1310,(R Z4854 u78 78),Z1310,Z1310⟩,⟨Z2076,(R Z5836 u109 109),Z2076,Z2076⟩,⟨(R (R Z2910 u116 116) u128 128),Z6935,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4098 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1500,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1500,Z1500⟩,⟨Z2236,(R Z6156 u46 46),Z2236,Z2236⟩,⟨Z3061,(R (R Z7162 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z914,Z4378,Z914,Z914⟩,⟨Z1782,(R (R Z5049 u15 15) u79 79),Z1782,Z1782⟩,⟨Z2493,Z6430,Z2493,Z2493⟩,⟨Z3413,(R (R Z7433 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R Z7739 u116 116),(R u4 Z154 4)⟩,⟨Z1169,(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),Z1169,Z1169⟩,⟨Z2008,(R Z5493 u91 91),Z2008,Z2008⟩,⟨(R u53 Z2756 53),Z6768,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3988 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1337,(R Z4884 u78 78),Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z5869,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R Z6999 u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4118 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,(R (R Z4978 u15 15) u79 79),Z1566,Z1566⟩,⟨(R u106 Z2270 106),(R Z6226 u116 116),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7226 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4498,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R Z5216 u91 91),Z1818,Z1818⟩,⟨Z2576,Z6510,Z2576,Z2576⟩,⟨Z3488,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R (R Z7577 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4608,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u53 Z1879 53),Z5305,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2663 u116 116),Z6634,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z176 1),Z3797,(R (R (R Z7796 u64 64) u116 116) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),(R Z4793 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2038,(R Z5565 u109 109),Z2038,Z2038⟩,⟨(R u53 Z2818 53),(R Z6835 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4056 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1415 u32 32),(R (R Z4928 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2186 106),(R (R Z6028 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2974 121),(R Z7066 u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z669,Z4266,Z669,Z669⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5021 u15 15) u79 79) u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u106 Z2385 106),Z6314,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3254,Z7302,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R (R (R Z7632 u64 64) u116 116) u128 128),(R u65 Z30 65)⟩,⟨(R u86 Z1118 86),Z4658,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1951,Z5371,Z1951,Z1951⟩,⟨Z2690,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R Z249 u22 22),Z3859,(R (R (R Z7832 u64 64) u116 116) u128 128),(R Z249 u22 22)⟩,⟨(R u121 Z1279 121),(R (R Z4841 u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2060,Z5740,Z2060,Z2060⟩,⟨Z2871,Z6888,Z2871,Z2871⟩⟩,⟨⟨Z493,(R (R Z4080 u15 15) u79 79),Z493,Z493⟩,⟨Z1473,(R (R Z4946 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2221,Z6110,Z2221,Z2221⟩,⟨(R u57 Z3012 57),(R (R Z7117 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4342 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),(R (R Z5037 u15 15) u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6378,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3357,(R (R Z7382 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3686,(R (R Z7696 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z4698,Z1135,Z1135⟩,⟨Z1972,Z5417,Z1972,Z1972⟩,⟨(R u117 Z2742 117),Z6737,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1315,(R (R Z4868 u78 78) u109 109),Z1315,Z1315⟩,⟨Z2080,Z5855,Z2080,Z2080⟩,⟨(R u57 Z2917 57),(R Z6957 u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4104 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1519,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1519,Z1519⟩,⟨Z2240,(R (R Z6168 u64 64) u128 128),Z2240,Z2240⟩,⟨(R Z3074 u64 64),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z935,Z4398,Z935,Z935⟩,⟨Z1790,(R (R Z5053 u15 15) u79 79),Z1790,Z1790⟩,⟨Z2502,(R (R Z6446 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3420,(R (R Z7443 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R Z7751 u47 47),(R u68 Z160 68)⟩,⟨Z1176,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1176,Z1176⟩,⟨Z2012,(R Z5501 u91 91),Z2012,Z2012⟩,⟨(R u117 Z2780 117),(R Z6777 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4008 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1343,(R Z4889 u78 78),Z1343,Z1343⟩,⟨(R u106 Z2167 106),Z5962,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2937 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z609,(R Z4196 u91 91),Z609,Z609⟩,⟨(R u96 Z1581 96),(R (R Z4995 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2274,Z6250,Z2274,Z2274⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z986 4),Z4526,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R Z5227 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2605,Z6534,Z2605,Z2605⟩,⟨Z3495,(R (R Z7500 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,Z7588,(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),Z4618,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z5312,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2669,Z6654,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z206 65),Z3809,(R (R Z7807 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z4807 u78 78) u91 91),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2042,Z5582,Z2042,Z2042⟩,⟨(R u53 Z2822 53),(R Z6844 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,(R (R (R Z4061 u15 15) u79 79) u91 91),Z436,Z436⟩,⟨(R u96 Z1431 96),(R (R Z4932 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2191,Z6062,Z2191,Z2191⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7073,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4298,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5025 u15 15) u79 79),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6330,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3259 u128 128),Z7334,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7656 u46 46),(R u65 Z34 65)⟩,⟨(R u86 Z1122 86),Z4676,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1959,Z5403,Z1959,Z1959⟩,⟨(R u53 Z2725 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u86 Z270 86),Z3866,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u86 Z270 86)⟩,⟨Z1290,(R Z4845 u78 78),Z1290,Z1290⟩,⟨Z2065,Z5803,Z2065,Z2065⟩,⟨Z2882,(R (R Z6900 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4088 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1481,(R (R Z4950 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2225,Z6126,Z2225,Z2225⟩,⟨(R u121 Z3026 121),(R Z7125 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4352 u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1752 106),(R (R Z5041 u15 15) u79 79),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6398 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3376,(R (R Z7393 u46 46) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3719,(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨Z1976,(R Z5429 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2747 117),(R Z6744 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3898 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1320,(R Z4873 u78 78),Z1320,Z1320⟩,⟨(R u57 Z2095 57),Z5860,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R Z6969 u116 116),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4108 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 Z1531 86),(R (R Z4970 u15 15) u79 79),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2248,Z6182,Z2248,Z2248⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z7185 u47 47),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R Z964 u91 91),Z4418,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1803,(R Z5193 u91 91),Z1803,Z1803⟩,⟨(R Z2506 u128 128),Z6470,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3427,(R (R Z7460 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3760,(R Z7760 u47 47),(R u68 Z164 68)⟩,⟨Z1180,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1180,Z1180⟩,⟨Z2020,(R Z5506 u91 91),Z2020,Z2020⟩,⟨(R u117 Z2784 117),Z6784,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z387,(R Z4026 u78 78),Z387,Z387⟩,⟨Z1349,(R Z4894 u78 78),Z1349,Z1349⟩,⟨(R u106 Z2174 106),Z5978,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2942 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4218,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z4999 u15 15) u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u106 Z2279 106),Z6274,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7256 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z999 68),Z4538,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z5234,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2610 u116 116),(R Z6554 u46 46),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3503,(R Z7520 u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7601 u46 46),(R u65 Z21 65)⟩,⟨(R u86 Z1107 86),(R Z4630 u109 109),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1919 u109 109),(R Z5326 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2673,(R (R Z6669 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R (R Z4811 u78 78) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2050,Z5586,Z2050,Z2050⟩,⟨(R u117 Z2836 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4065 u15 15) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1439 96),(R (R Z4936 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2209,Z6082,Z2209,Z2209⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7086,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4309,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1692 65),(R (R (R Z5029 u15 15) u79 79) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,(R Z6342 u116 116),Z2444,Z2444⟩,⟨Z3319,(R (R Z7352 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,(R (R Z7677 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1126 86),Z4682,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1964,Z5408,Z1964,Z1964⟩,⟨(R u53 Z2732 53),Z6719,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3875,(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1300,(R Z4850 u78 78),Z1300,Z1300⟩,⟨Z2070,(R Z5825 u109 109),Z2070,Z2070⟩,⟨(R (R Z2906 u116 116) u128 128),Z6923,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4092 u15 15) u79 79) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1496,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1496,Z1496⟩,⟨Z2232,Z6142,Z2232,Z2232⟩,⟨(R u121 Z3037 121),(R Z7135 u116 116),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u86 Z895 86),(R Z4362 u91 91),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1770,(R (R Z5045 u15 15) u79 79),Z1770,Z1770⟩,⟨Z2485,Z6418,Z2485,Z2485⟩,⟨Z3385,Z7399,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3727,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1160,Z4726,Z1160,Z1160⟩,⟨Z2000,(R (R Z5473 u91 91) u109 109),Z2000,Z2000⟩,⟨(R u117 Z2751 117),(R Z6760 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,(R (R Z4880 u78 78) u109 109),Z1328,Z1328⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5865,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),(R Z6980 u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4114 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1539 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2264 u42 42),Z6210,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z7201 u64 64) u128 128),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R Z969 u91 91),Z4486,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1814,Z5206,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R (R Z7478 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3776,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1192,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1192,Z1192⟩,⟨Z2026,Z5529,Z2026,Z2026⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6792 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4038 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,(R Z4899 u78 78),Z1363,Z1363⟩,⟨(R u106 Z2178 106),Z6002,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2946,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z654,Z4234,Z654,Z654⟩,⟨(R u96 Z1637 96),(R (R (R Z5004 u15 15) u79 79) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u106 Z2284 106),(R Z6286 u116 116),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3206 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z1010 68),Z4550,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5294,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,(R (R Z6566 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3545,(R (R Z7538 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R (R (R Z7566 u64 64) u116 116) u128 128),(R u1 Z7 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4600,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1865 u116 116),Z5302,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2660 u116 116),Z6602,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u68 Z173 68),Z3787,(R (R Z7790 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u86 Z1211 86),(R Z4787 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2032,Z5556,Z2032,Z2032⟩,⟨(R u53 Z2809 53),Z6823,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4046 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1396,(R (R Z4923 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u106 Z2183 106),(R Z6018 u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2953 57),Z7057,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z663,Z4250,Z663,Z663⟩,⟨(R u96 Z1646 96),(R (R Z5009 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6302,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3233 u64 64),(R (R (R Z7292 u64 64) u116 116) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R (R Z7627 u46 46) u47 47),(R u65 Z26 65)⟩,⟨(R u86 Z1115 86),Z4652,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1945 u46 46),Z5339,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2681,(R Z6682 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z228,Z3837,(R (R Z7826 u64 64) u128 128),Z228⟩,⟨(R u121 Z1268 121),(R Z4825 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2057,Z5699,Z2057,Z2057⟩,⟨(R u117 Z2847 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4074 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1470,(R (R Z4943 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2216,(R (R Z6100 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u57 Z3003 57),Z7098,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4328 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,(R (R (R Z5034 u15 15) u79 79) u109 109),Z1724,Z1724⟩,⟨(R (R Z2453 u79 79) u109 109),Z6358,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3352,(R (R Z7361 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R (R (R Z7687 u64 64) u116 116) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1131,Z4694,Z1131,Z1131⟩,⟨Z1969,Z5414,Z1969,Z1969⟩,⟨(R u117 Z2739 117),Z6732,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3880,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1311,(R Z4855 u78 78),Z1311,Z1311⟩,⟨Z2077,(R Z5837 u109 109),Z2077,Z2077⟩,⟨(R (R Z2911 u116 116) u128 128),Z6936,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4100 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1506,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1506,Z1506⟩,⟨Z2237,(R Z6158 u47 47),Z2237,Z2237⟩,⟨Z3066,(R (R Z7166 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z917,Z4386,Z917,Z917⟩,⟨Z1787,(R (R Z5050 u15 15) u79 79),Z1787,Z1787⟩,⟨Z2495,(R Z6434 u46 46),Z2495,Z2495⟩,⟨Z3415,Z7434,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3737,(R (R Z7740 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1172,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1172,Z1172⟩,⟨Z2009,(R Z5496 u91 91),Z2009,Z2009⟩,⟨(R u53 Z2758 53),Z6769,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3992 u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,(R Z4885 u78 78),Z1338,Z1338⟩,⟨(R u106 Z2163 106),Z5872,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2934 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4119 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R (R Z4991 u15 15) u79 79),Z1568,Z1568⟩,⟨(R u106 Z2271 106),(R (R Z6230 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7237 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z980 4),Z4502,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R Z5219 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2581,Z6514,Z2581,Z2581⟩,⟨Z3489,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3577,Z7578,(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),Z4610,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z5306,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2665,(R Z6642 u47 47),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3801,(R (R Z7802 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u96 Z1217 96),(R Z4795 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2039,Z5570,Z2039,Z2039⟩,⟨(R u53 Z2819 53),(R Z6836 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4057 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1418,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1418,Z1418⟩,⟨(R u106 Z2187 106),Z6030,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4278,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5022 u15 15) u79 79),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u106 Z2386 106),Z6318,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3256,(R Z7303 u46 46),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7641 u116 116),(R u65 Z31 65)⟩,⟨(R u86 Z1119 86),Z4666,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1954,Z5387,Z1954,Z1954⟩,⟨(R u53 Z2721 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z250,Z3860,(R Z7835 u116 116),Z250⟩,⟨(R u121 Z1280 121),(R Z4842 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2061,Z5744,Z2061,Z2061⟩,⟨Z2878,Z6891,Z2878,Z2878⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4085 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1474,(R (R Z4947 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2222,Z6114,Z2222,Z2222⟩,⟨(R u57 Z3013 57),Z7118,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4344 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1743 106),(R (R Z5038 u15 15) u79 79),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6386 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3359,(R (R Z7387 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,Z7699,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,Z4699,Z1137,Z1137⟩,⟨Z1973,(R (R Z5423 u91 91) u109 109),Z1973,Z1973⟩,⟨(R u117 Z2743 117),Z6738,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1316,(R Z4870 u78 78),Z1316,Z1316⟩,⟨Z2081,Z5856,Z2081,Z2081⟩,⟨(R u57 Z2918 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4105 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1527 96),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2241,Z6170,Z2241,Z2241⟩,⟨(R Z3075 u64 64),(R (R (R Z7172 u64 64) u116 116) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z938,Z4406,Z938,Z938⟩,⟨Z1796,(R (R Z5054 u15 15) u79 79),Z1796,Z1796⟩,⟨(R Z2503 u128 128),Z6450,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3422,Z7444,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R (R Z7753 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1177,(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),Z1177,Z1177⟩,⟨Z2013,(R Z5502 u91 91),Z2013,Z2013⟩,⟨(R u117 Z2781 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4014 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1344,(R Z4890 u78 78),Z1344,Z1344⟩,⟨(R u106 Z2169 106),Z5966,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2938 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z619,Z4198,Z619,Z619⟩,⟨(R u96 Z1583 96),(R (R Z4996 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2275,Z6254,Z2275,Z2275⟩,⟨Z3158,Z7248,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z987 4),Z4529,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z5228,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2607 u116 116),Z6542,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3498,Z7501,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R Z7594 u47 47),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R Z4622 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R Z5313 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2670,(R Z6658 u46 46),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R Z7810 u116 116),(R u65 Z207 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4808 u78 78) u91 91),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2044,Z5583,Z2044,Z2044⟩,⟨(R u117 Z2833 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,(R (R (R Z4062 u15 15) u79 79) u91 91),Z440,Z440⟩,⟨(R u96 Z1432 96),(R (R Z4933 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2197,Z6074,Z2197,Z2197⟩,⟨(R u121 Z2979 121),Z7077,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4302,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1659,(R (R Z5026 u15 15) u79 79),Z1659,Z1659⟩,⟨Z2432,(R Z6334 u46 46),Z2432,Z2432⟩,⟨(R Z3260 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R (R Z7659 u64 64) u128 128),Z35⟩,⟨(R u86 Z1123 86),Z4678,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1961,Z5404,Z1961,Z1961⟩,⟨(R u53 Z2728 53),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3868,(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1291,(R Z4846 u78 78),Z1291,Z1291⟩,⟨Z2066,Z5809,Z2066,Z2066⟩,⟨(R Z2883 u64 64),Z6904,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4089 u15 15) u79 79) u109 109),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1485,(R (R Z4951 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2226,Z6130,Z2226,Z2226⟩,⟨(R u121 Z3027 121),(R (R Z7127 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4354 u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1755 106),(R (R Z5042 u15 15) u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2481,Z6402,Z2481,Z2481⟩,⟨Z3380,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3722,(R Z7723 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1156,Z4714,Z1156,Z1156⟩,⟨Z1977,(R Z5430 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2748 117),(R Z6746 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3914 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1322,(R Z4874 u78 78),Z1322,Z1322⟩,⟨(R u57 Z2097 57),Z5861,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2926 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4110 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1533,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1533,Z1533⟩,⟨Z2250,Z6190,Z2250,Z2250⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7186 u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z966,Z4470,Z966,Z966⟩,⟨Z1805,Z5194,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6482 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,(R (R Z7467 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3762,(R (R Z7762 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1181,(R (R (R Z4747 u15 15) u78 78) u79 79),Z1181,Z1181⟩,⟨Z2021,(R Z5507 u91 91),Z2021,Z2021⟩,⟨(R u117 Z2785 117),Z6787,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4028 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R Z4895 u78 78),Z1353,Z1353⟩,⟨(R u106 Z2175 106),Z5986,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2943 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4222 u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1633 96),(R (R Z5000 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u106 Z2280 106),(R Z6278 u46 46),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7259,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z1002 68),Z4540,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z5255,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,(R Z6556 u46 46),Z2611,Z2611⟩,⟨Z3505,(R (R Z7521 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7604 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u86 Z1108 86),(R Z4634 u109 109),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1924,Z5329,Z1924,Z1924⟩,⟨Z2675,(R (R Z6670 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1235,(R (R Z4812 u78 78) u91 91),Z1235,Z1235⟩,⟨Z2052,(R Z5686 u109 109),Z2052,Z2052⟩,⟨(R u117 Z2843 117),(R Z6874 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4066 u15 15) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1444 u91 91),(R (R (R Z4937 u15 15) u79 79) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2210 u47 47),(R Z6086 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2999,Z7087,Z2999,Z2999⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4314 u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R (R (R Z5030 u15 15) u79 79) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6346 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3331,Z7353,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1127 86),Z4683,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1965,Z5409,Z1965,Z1965⟩,⟨(R u53 Z2735 53),Z6721,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,Z3876,(R (R (R Z7848 u64 64) u116 116) u128 128),Z317⟩,⟨Z1302,(R (R Z4851 u78 78) u109 109),Z1302,Z1302⟩,⟨Z2071,(R Z5827 u109 109),Z2071,Z2071⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z6931 u64 64) u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨Z546,(R (R Z4094 u15 15) u79 79),Z546,Z546⟩,⟨Z1497,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1497,Z1497⟩,⟨Z2233,Z6146,Z2233,Z2233⟩,⟨(R u121 Z3039 121),(R (R Z7136 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4366 u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1771,(R (R Z5046 u15 15) u79 79),Z1771,Z1771⟩,⟨Z2487,Z6422,Z2487,Z2487⟩,⟨Z3386,Z7413,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3729,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1161,Z4730,Z1161,Z1161⟩,⟨(R Z2001 u47 47),(R Z5476 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2752 117),(R Z6761 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3982 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,(R (R Z4881 u78 78) u109 109),Z1331,Z1331⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5866,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2930 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4115 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z4975 u15 15) u79 79),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R Z2266 u42 42),Z6214,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3104 u116 116) u128 128),Z7217,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨Z970,Z4489,Z970,Z970⟩,⟨Z1815,Z5207,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6494,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R (R Z7482 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3778,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4781 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2027,Z5531,Z2027,Z2027⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6796,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4039 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1364,(R Z4900 u78 78),Z1364,Z1364⟩,⟨(R u106 Z2179 106),Z6006,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2947 57),(R (R (R Z7036 u64 64) u116 116) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z655,Z4238,Z655,Z655⟩,⟨(R u96 Z1638 96),(R (R Z5005 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2285,(R (R Z6290 u64 64) u128 128),Z2285,Z2285⟩,⟨(R Z3208 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4590 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5297,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,(R (R Z6568 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3546,(R Z7542 u46 46),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R Z7574 u46 46),(R u1 Z8 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4604,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1871,Z5303,Z1871,Z1871⟩,⟨(R Z2661 u116 116),(R (R Z6626 u64 64) u128 128),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u68 Z174 68),Z3789,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u86 Z1212 86),(R (R Z4791 u78 78) u109 109),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2033,Z5557,Z2033,Z2033⟩,⟨(R u53 Z2810 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4053 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1398,(R (R Z4925 u15 15) u79 79),Z1398,Z1398⟩,⟨(R u106 Z2184 106),(R Z6022 u116 116),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2955 57),Z7058,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z664,Z4252,Z664,Z664⟩,⟨(R u96 Z1649 96),(R (R Z5010 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6306,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7296,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u86 Z1116 86),Z4654,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1948 u46 46),Z5360,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2683,(R (R Z6686 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨Z237,Z3854,(R (R (R Z7829 u46 46) u64 64) u128 128),Z237⟩,⟨(R u121 Z1270 121),(R Z4838 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,(R Z5731 u109 109),Z2058,Z2058⟩,⟨(R u117 Z2848 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4076 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1471,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1471,Z1471⟩,⟨Z2217,Z6102,Z2217,Z2217⟩,⟨(R u57 Z3010 57),(R (R Z7106 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4334 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),(R (R (R Z5035 u15 15) u79 79) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2454,Z6362,Z2454,Z2454⟩,⟨Z3353,(R (R Z7369 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3683,Z7688,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1132,Z4696,Z1132,Z1132⟩,⟨Z1970,Z5415,Z1970,Z1970⟩,⟨(R u117 Z2740 117),Z6733,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3881,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1312,(R Z4856 u78 78),Z1312,Z1312⟩,⟨Z2078,Z5838,Z2078,Z2078⟩,⟨(R u57 Z2914 57),Z6940,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4102 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1507,Z1507⟩,⟨Z2238,(R Z6162 u116 116),Z2238,Z2238⟩,⟨Z3072,(R (R Z7168 u46 46) u116 116),Z3072,Z3072⟩⟩,⟨⟨Z926,(R Z4390 u109 109),Z926,Z926⟩,⟨Z1788,(R (R Z5051 u15 15) u79 79),Z1788,Z1788⟩,⟨Z2498,(R Z6438 u47 47),Z2498,Z2498⟩,⟨Z3417,Z7439,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3738,(R (R Z7747 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1174,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1174,Z1174⟩,⟨Z2010,(R Z5498 u91 91),Z2010,Z2010⟩,⟨(R u53 Z2759 53),Z6774,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3996 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,(R Z4886 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2164 106),Z5954,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2935 121),(R Z7005 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z595,(R (R Z4120 u15 15) u79 79),Z595,Z595⟩,⟨Z1571,(R (R Z4993 u15 15) u79 79),Z1571,Z1571⟩,⟨(R u106 Z2272 106),Z6234,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7238,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z982 4),Z4506,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R Z5220 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2582,(R Z6526 u116 116),Z2582,Z2582⟩,⟨Z3491,(R (R (R Z7488 u64 64) u116 116) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3582,Z7582,(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),Z4612,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),Z5309,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2667,(R Z6646 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),Z3803,Z7803,(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4798 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2040,Z5571,Z2040,Z2040⟩,⟨(R u53 Z2820 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4058 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1419 u32 32),(R (R Z4930 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2188 106),Z6042,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2976 121),Z7071,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z758,Z4290,Z758,Z758⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5023 u15 15) u79 79),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2388,Z6322,Z2388,Z2388⟩,⟨Z3257,(R (R Z7306 u64 64) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R (R Z7642 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u86 Z1120 86),Z4670,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1955,(R Z5394 u109 109),Z1955,Z1955⟩,⟨(R u53 Z2722 53),(R (R Z6702 u47 47) u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z251 u22 22),Z3861,(R (R Z7836 u64 64) u128 128),(R Z251 u22 22)⟩,⟨(R Z1282 u91 91),(R Z4843 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2062,(R Z5793 u109 109),Z2062,Z2062⟩,⟨(R Z2880 u64 64),Z6892,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4086 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1476,(R (R Z4948 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2223,Z6118,Z2223,Z2223⟩,⟨(R u57 Z3014 57),Z7119,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z859,(R Z4346 u91 91),Z859,Z859⟩,⟨(R u106 Z1749 106),(R (R Z5039 u15 15) u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6390 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3373,(R Z7388 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3696,(R (R Z7704 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,Z4702,Z1146,Z1146⟩,⟨Z1974,(R Z5424 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2744 117),Z6739,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3885,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1317,(R Z4871 u78 78),Z1317,Z1317⟩,⟨Z2082,Z5858,Z2082,Z2082⟩,⟨(R u57 Z2920 57),Z6965,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4106 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z4967 u15 15) u79 79),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2242,Z6174,Z2242,Z2242⟩,⟨Z3088,Z7173,Z3088,Z3088⟩⟩,⟨⟨Z940,Z4410,Z940,Z940⟩,⟨Z1799,(R (R Z5055 u15 15) u79 79),Z1799,Z1799⟩,⟨(R Z2504 u128 128),Z6454,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3424,(R Z7449 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R (R Z7758 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1178,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1178,Z1178⟩,⟨Z2014,(R Z5504 u91 91),Z2014,Z2014⟩,⟨(R u117 Z2782 117),Z6781,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4016 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1346,(R Z4891 u78 78),Z1346,Z1346⟩,⟨(R u106 Z2171 106),Z5970,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2939 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4206,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1588 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2276,Z6266,Z2276,Z2276⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7253 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z989 4),Z4530,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z5232,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2608 u116 116),Z6546,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3500,(R (R Z7511 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R (R Z7596 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u86 Z1103 86),(R Z4626 u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1909 117),(R Z5322 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2671,(R Z6662 u47 47),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R (R Z7811 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u86 Z1224 86),(R (R Z4809 u78 78) u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2045,Z5584,Z2045,Z2045⟩,⟨(R u117 Z2834 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z452,(R (R (R Z4063 u15 15) u79 79) u91 91),Z452,Z452⟩,⟨(R u96 Z1433 96),(R (R Z4934 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2198,Z6077,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7078 u46 46),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4303,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1663 1),(R (R Z5027 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2433,(R Z6336 u46 46),Z2433,Z2433⟩,⟨(R Z3261 u128 128),Z7343,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1124 86),Z4680,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1962,Z5405,Z1962,Z1962⟩,⟨(R u53 Z2729 53),Z6716,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,Z3873,(R (R (R Z7842 u64 64) u116 116) u128 128),Z281⟩,⟨Z1294,(R Z4847 u78 78),Z1294,Z1294⟩,⟨Z2067,Z5812,Z2067,Z2067⟩,⟨Z2895,(R (R Z6916 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4090 u15 15) u79 79) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1487,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1487,Z1487⟩,⟨Z2228,Z6138,Z2228,Z2228⟩,⟨(R u121 Z3028 121),Z7128,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z888,(R Z4356 u91 91),Z888,Z888⟩,⟨Z1761,(R (R Z5043 u15 15) u79 79),Z1761,Z1761⟩,⟨Z2482,Z6406,Z2482,Z2482⟩,⟨Z3382,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3725,(R (R Z7726 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1157,Z4718,Z1157,Z1157⟩,⟨Z1984,(R Z5445 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2749 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3943 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1325,(R Z4875 u78 78),Z1325,Z1325⟩,⟨(R u57 Z2100 57),Z5862,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z6976,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4112 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 Z1535 86),(R (R Z4972 u15 15) u79 79),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2252,Z6194,Z2252,Z2252⟩,⟨(R Z3101 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z967 u91 91),Z4478,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1808,Z5204,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6486 u116 116),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,(R (R Z7473 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,(R (R Z7763 u46 46) u47 47),(R u68 Z166 68)⟩,⟨Z1182,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1182,Z1182⟩,⟨Z2024,(R Z5508 u91 91),Z2024,Z2024⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6788,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4032 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z4897 u78 78),Z1358,Z1358⟩,⟨(R u106 Z2176 106),Z5990,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2944 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4226,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1634 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u106 Z2281 106),(R Z6280 u46 46),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3183 u46 46),(R (R Z7264 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z1004 68),Z4542,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z5283,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,(R Z6558 u47 47),Z2613,Z2613⟩,⟨Z3539,Z7522,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R (R Z7622 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u86 Z1110 86),(R Z4638 u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1925,Z5333,Z1925,Z1925⟩,⟨Z2677,(R (R Z6672 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R (R (R Z7817 u64 64) u116 116) u128 128),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),(R Z4819 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,Z5693,Z2053,Z2053⟩,⟨(R u117 Z2844 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4067 u15 15) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1447,(R (R Z4938 u15 15) u79 79),Z1447,Z1447⟩,⟨(R Z2212 u47 47),(R (R Z6097 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3000 57),(R Z7091 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z811,(R Z4322 u91 91),Z811,Z811⟩,⟨(R u65 Z1700 65),(R (R (R Z5031 u15 15) u79 79) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6348 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3337,(R Z7358 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,(R (R Z7682 u46 46) u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1128 86),Z4686,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1966,Z5411,Z1966,Z1966⟩,⟨(R u53 Z2736 53),Z6722,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3877,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1304,(R Z4852 u78 78),Z1304,Z1304⟩,⟨Z2072,(R Z5831 u109 109),Z2072,Z2072⟩,⟨(R Z2908 u116 116),Z6933,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4095 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1498,(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109),Z1498,Z1498⟩,⟨Z2234,Z6150,Z2234,Z2234⟩,⟨(R Z3050 u91 91),(R (R Z7144 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4368 u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1773,(R (R Z5047 u15 15) u79 79),Z1773,Z1773⟩,⟨Z2489,Z6425,Z2489,Z2489⟩,⟨Z3390,(R (R Z7422 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3732,(R (R (R Z7732 u64 64) u116 116) u128 128),(R u4 Z152 4)⟩,⟨Z1163,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1163,Z1163⟩,⟨(R Z2003 u47 47),(R Z5478 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2754 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3984 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,(R (R Z4882 u78 78) u109 109),Z1335,Z1335⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5867,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2931 121),(R Z6990 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4116 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,(R (R Z4976 u15 15) u79 79),Z1553,Z1553⟩,⟨(R Z2268 u42 42),(R Z6218 u46 46),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7221,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4490,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,(R Z5210 u91 91),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6498,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R (R Z7483 u46 46) u47 47),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3780,(R (R (R Z7768 u64 64) u116 116) u128 128),(R u68 Z170 68)⟩,⟨(R Z1207 u32 32),(R Z4782 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2028,Z5533,Z2028,Z2028⟩,⟨Z2806,Z6808,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z404 1),(R Z4040 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1365,(R Z4903 u78 78),Z1365,Z1365⟩,⟨(R u106 Z2180 106),Z6010,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2948 57),Z7038,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z657,Z4242,Z657,Z657⟩,⟨(R u96 Z1640 96),(R (R Z5006 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2287,(R (R Z6292 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3209,(R (R Z7287 u46 46) u47 47),Z3209,Z3209⟩⟩,⟨⟨Z1023,Z4594,Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z5298,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,Z6578,Z2639,Z2639⟩,⟨Z3547,(R (R Z7556 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36320 ok36320)
