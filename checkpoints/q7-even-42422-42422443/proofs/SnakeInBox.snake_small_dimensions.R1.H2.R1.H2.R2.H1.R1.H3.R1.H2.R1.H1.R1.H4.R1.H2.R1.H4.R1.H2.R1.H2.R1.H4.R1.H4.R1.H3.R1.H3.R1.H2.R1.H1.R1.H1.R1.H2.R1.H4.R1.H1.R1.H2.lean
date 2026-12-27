import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s26546 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95666572099630) (lf 90119) (lf 90119)) (node (lf 97318524510351) (lf 1135026961187029070) (lf 97318524510351) (lf 97318524510351)) (node (lf 134154915823812) (lf 8560009904213916385294) (lf 134154915823812) (lf 134154915823812)) (node (lf 17114783959) (lf 1153025970828460092) (lf 17114783959) (lf 17114783959))) (node (node (lf 13758505101) (lf 125353386082382) (lf 13758505101) (lf 13758505101)) (node (lf 105015642742935) (lf 124809469149206) (lf 105015642742935) (lf 105015642742935)) (node (lf 139652943790294) (lf 999890386807996438) (lf 139652943790294) (lf 139652943790294)) (lf 140204310257855)) (node (node (lf 2214813719) (lf 125356003328046) (lf 2214813719) (lf 2214813719)) (node (lf 105015911309487) (lf 1022420481854636088) (lf 105015911309487) (lf 105015911309487)) (node (lf 1007725) (lf 999913476820959258) (lf 1007725) (lf 1007725)) (lf 3473719)) (node (node (lf 3825541157) (lf 981886979388588090) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 7674485122781442850828) (lf 6107537483) (lf 6107537483)) (node (lf 15638077617) (lf 999900283486535718) (lf 15638077617) (lf 15638077617)) (lf 3359079))) (node (node (node (lf 188423) (lf 100064618610742) (lf 188423) (lf 188423)) (node (lf 11215841098488869093392) (lf 1022405085738827788) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631447) (lf 7010609502809062080526) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456441) (lf 999907981678657598) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5435957263) (lf 125353386082400) (lf 5435957263) (lf 5435957263)) (node (lf 66524279119897) (lf 1022413883174158368) (lf 66524279119897) (lf 66524279119897)) (node (lf 1859747) (lf 1153024868766679062) (lf 1859747) (lf 1859747)) (lf 3547567)) (node (node (lf 1297089471455625232) (lf 639028) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161633475) (lf 124809469460540) (lf 14161633475) (lf 14161633475)) (node (lf 2056431) (lf 7674692299359418548256) (lf 2056431) (lf 2056431)) (lf 3227973)) (node (node (lf 3154485291) (lf 126457528238156) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 7674638245168773726220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811059) (lf 140752387883046) (lf 811059) (lf 811059)) (lf 3424627))) (node (node (node (lf 79791760605869320014184452) (lf 1105998) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550856883) (lf 1022399588314824718) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 936826793993306126) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854496202495295672) (lf 122058944774212) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1812127763) (lf 8043618180232095678508) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 1022418281489170468) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563297027211302) (lf 999917874599100438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162391)) (node (node (lf 125905692565667) (lf 1117019159478976564) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 1022435875957178438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2072813) (lf 1153030366995988512) (lf 2072813) (lf 2072813)) (lf 3211601)) (node (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (node (lf 12322785372643846045710) (lf 1153029266142167052) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1859763) (lf 1153035865627951152) (lf 1859763) (lf 1859763)) (lf 3441021))) (node (node (node (lf 13624254603) (lf 16912449543) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 140747018625038) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066907) (lf 999883789738131478) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050138345532) (lf 122060286951512) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6107389979) (lf 9150503889449974857772) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 1022425978204897318) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196222757367775272) (lf 999895884634652698) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3457325)) (node (node (lf 127005875314855) (lf 1135007169977630774) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973352521) (lf 138003609223256) (lf 5973352521) (lf 5973352521)) (node (lf 2089199) (lf 1153024869706203172) (lf 2089199) (lf 2089199)) (lf 3473755)) (node (node (lf 8707709976289488486564) (lf 138553766936676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 999881590177972238) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 882806688208945208) (lf 2023543) (lf 2023543)) (lf 11543085063)))) (node (node (node (node (lf 1138823) (lf 1105972) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 1026940568519573594) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 6936723447322287325198) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 936852082760745020) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 981902375571374166) (lf 5301739535) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 1022405086678351898) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555800609) (lf 1153018271696814102) (lf 53332555800609) (lf 53332555800609)) (lf 9445881521099197104318)) (node (node (lf 4228128791) (lf 139649654702126) (lf 4228128791) (lf 4228128791)) (node (lf 105015844192430) (lf 1022435875017654328) (lf 105015844192430) (lf 105015844192430)) (node (lf 909387) (lf 999889287967440928) (lf 909387) (lf 909387)) (lf 3309881)) (node (node (lf 7046897705) (lf 1144016568389845050) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 7674521151578461880332) (lf 13758980235) (lf 13758980235)) (node (lf 1071986469257216176) (lf 999902482509824038) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 3211625))) (node (node (node (lf 1237127) (lf 12482723847) (lf 1237127) (lf 1237127)) (node (lf 11879702701) (lf 1022418279878557708) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 7674701296663068655630) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956283577) (lf 1153035866567475262) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3288604689) (lf 1117018059967332359) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297257) (lf 1022424878290599968) (lf 136901614297257) (lf 136901614297257)) (node (lf 107598678076773038304280612) (lf 999903580947726358) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227913)) (node (node (lf 11208532131) (lf 15301640244) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 140754334220348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859755) (lf 8560136014899087638560) (lf 1859755) (lf 1859755)) (lf 3211591)) (node (node (lf 3959808043) (lf 14362001486) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 6936804511016068513804) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 7010609521500759752752) (lf 2056437) (lf 2056437)) (lf 3375481))) (node (node (node (lf 1384593) (lf 14630469637) (lf 1384593) (lf 1384593)) (node (lf 33538930286643) (lf 1022408384407977998) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564384969) (lf 1153040261392826382) (lf 14564384969) (lf 14564384969)) (node (lf 1007707) (lf 999917877820325958) (lf 1007707) (lf 1007707))) (node (node (lf 12215050374) (lf 112161729380396) (lf 12215050374) (lf 12215050374)) (node (lf 105015911276715) (lf 1022425978070679588) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805189808295) (lf 140747555438614) (lf 135805189808295) (lf 135805189808295)) (lf 3490079)) (node (node (lf 125355869642914) (lf 837769592691966006) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035937878814244998) (lf 1044959921408114758) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 999917875270189088) (lf 15906676941) (lf 15906676941)) (lf 3359063)) (node (node (lf 33538124849165) (lf 125358956118106) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412365) (lf 999917873928011788) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389599349) (lf 140749300269104) (lf 8389599349) (lf 8389599349)) (lf 3359103))) (node (node (node (lf 11476885643) (lf 17046757502) (lf 11476885643) (lf 11476885643)) (node (lf 93696104703966975552176150) (lf 1022401787874983958) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126021967331803290) (lf 7010483406417541988374) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445872513900345131196) (lf 127558247841884) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119859250946186) (lf 1144008871808450604) (lf 119859250946186) (lf 119859250946186)) (node (lf 138551150198956) (lf 122056931565606) (lf 138551150198956) (lf 138551150198956)) (node (lf 16712016103) (lf 999900282681229338) (lf 16712016103) (lf 16712016103)) (lf 3522863)) (node (node (lf 127005875364007) (lf 1144014369366736950) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 140754334449752) (lf 14027399367) (lf 14027399367)) (node (lf 17114718383) (lf 999913477492047908) (lf 17114718383) (lf 17114718383)) (lf 3277149)) (node (node (lf 8707709976289488437388) (lf 139653412798566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794259) (lf 6789095451536813932558) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 999917876880801848) (lf 8121147447) (lf 8121147447)) (lf 94567060324396)))) (node (node (node (node (lf 1597579) (lf 119855827861556) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 9298276025712291807322) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104419557713690646) (lf 6936768483318561112078) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872496543863466164312) (lf 972880879779774524) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 783705509597364358) (lf 1117010364392734806) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651826838) (lf 1022425977399590938) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401323098144) (lf 7969822184643240591382) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 17249067257)) (node (node (lf 4228079631) (lf 12214255668) (lf 4228079631) (lf 4228079631)) (node (lf 139650796011694) (lf 1044959920468590648) (lf 139650796011694) (lf 139650796011694)) (node (lf 614443) (lf 6936804522011184791584) (lf 614443) (lf 614443)) (lf 3440955)) (node (node (lf 15637749927) (lf 9298140900131284402234) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 7674566187574735667212) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 999903582021468198) (lf 974965) (lf 974965)) (lf 3359083))) (node (node (node (lf 204807) (lf 963872583899070522) (lf 204807) (lf 204807)) (node (lf 11879686289) (lf 1022425976460066828) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 1153025967741452302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 1153040264614051902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805715087) (lf 8043564137036567134252) (lf 10805715087) (lf 10805715087)) (node (lf 136351858475176) (lf 124805307924512) (lf 136351858475176) (lf 136351858475176)) (node (lf 9003074085041039229092) (lf 882787996511272982) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178765)) (node (node (lf 12013854883) (lf 17046683700) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 140754334236734) (lf 15369543875) (lf 15369543875)) (node (lf 9224444023323630321834) (lf 855771896305139744) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3440973)) (node (node (lf 12550774955) (lf 15435874382) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 7010609501709550452748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 1153025970023153712) (lf 2056439) (lf 2056439)) (lf 3473785))) (node (node (node (lf 1138699) (lf 1106016) (lf 1138699) (lf 1138699)) (node (lf 64325255864357) (lf 1022424877082640398) (lf 64325255864357) (lf 64325255864357)) (node (lf 136354006221000) (lf 1153049057485979662) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056411) (lf 1044957172629045318) (lf 2056411) (lf 2056411))) (node (node (lf 3825410071) (lf 11543511084) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 124809469263908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870067985174806694) (lf 6936696432321592819738) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277089)) (node (node (lf 30239724199971) (lf 119858981978166) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 124808529150032) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 140748226527264) (lf 15906480301) (lf 15906480301)) (lf 3490135)) (node (node (lf 103915460059277) (lf 139652607492186) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395921) (lf 5682272792713718054926) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 7674692312553558081592) (lf 8389566517) (lf 8389566517)) (lf 3473791))) (node (node (node (lf 9887652990688889487364) (lf 112159246516300) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107957911) (lf 1022413882503069718) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 999887088273063958) (lf 68725987057755) (lf 68725987057755)) (lf 1720444884832141422)) (node (node (lf 1269901) (lf 100067235512366) (lf 1269901) (lf 1269901)) (node (lf 69823216705591) (lf 1022418282294476848) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241449) (lf 1153024869035114522) (lf 15638241449) (lf 15638241449)) (lf 3326257)) (node (node (lf 8486322024707362447494) (lf 119859250413626) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270277) (lf 17181728860) (lf 14564270277) (lf 14564270277)) (node (lf 16040730801) (lf 6789194543922755797030) (lf 16040730801) (lf 16040730801)) (lf 3440993)) (node (node (lf 26941189316623) (lf 981896874993238092) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 1153006176531857422) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 140749837140024) (lf 7986798679) (lf 7986798679)) (lf 1116987273641295879)))) (node (node (node (node (lf 303109) (lf 12214919222) (lf 303109) (lf 303109)) (node (lf 8781505959783715651726) (lf 9150621013826612281444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804653084887) (lf 7010591488410552565774) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956300009) (lf 140750105575484) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1187857) (lf 1035947770123173978) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 138003608715290) (lf 66524279136309) (lf 66524279136309)) (node (lf 843875) (lf 1153022669743390742) (lf 843875) (lf 843875)) (lf 3195139)) (node (node (lf 1288063580033433614) (lf 102259816349748) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 13356277955) (lf 1130512370738184252) (lf 13356277955) (lf 13356277955)) (node (lf 2056429) (lf 999900283083882528) (lf 2056429) (lf 2056429)) (lf 3350935)) (node (node (lf 12416589993) (lf 117661435084876) (lf 12416589993) (lf 12416589993)) (node (lf 59929625468997) (lf 999889286625263628) (lf 59929625468997) (lf 59929625468997)) (node (lf 974947) (lf 999913477626265638) (lf 974947) (lf 974947)) (lf 3285391))) (node (node (node (lf 335889) (lf 13690830853) (lf 335889) (lf 335889)) (node (lf 3959857203) (lf 124809469067276) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 7674737325460087685134) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360888) (lf 140752388079678) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14026940557) (lf 94564442865708) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665770) (lf 140752723378208) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731273252903) (lf 1153030366324899862) (lf 57731273252903) (lf 57731273252903)) (lf 3293453)) (node (node (lf 29140078338083) (lf 1135019264605519924) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 124809469526084) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 7674728328156437577760) (lf 8389501005) (lf 8389501005)) (lf 3440975)) (node (node (lf 11745452171) (lf 119861129461846) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 7969876222341210996748) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056419) (lf 999907980739133488) (lf 2056419) (lf 2056419)) (lf 3219847))) (node (node (node (lf 5033271307) (lf 15436144742) (lf 5033271307) (lf 5033271307)) (node (lf 11363716799950764785700) (lf 1022435872199081998) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12765696388745191374874) (lf 7010456384819777716246) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68726792364093) (lf 122059750080592) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5973155865) (lf 138550008840236) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 1022413883576811558) (lf 1548349) (lf 1548349)) (node (lf 66527500754985) (lf 720660608948895770) (lf 66527500754985) (lf 66527500754985)) (lf 3227943)) (node (node (lf 88859811120682653817520134) (lf 136351656640566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 140752723771472) (lf 7047028807) (lf 7047028807)) (node (lf 8523735119) (lf 6936804524210208047140) (lf 8523735119) (lf 8523735119)) (lf 3293529)) (node (node (lf 130304007577741) (lf 16912449632) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432137) (lf 7010438366023221690382) (lf 14027432137) (lf 14027432137)) (node (lf 2040053) (lf 855785090444673080) (lf 2040053) (lf 2040053)) (lf 1105925))) (node (node (node (lf 11610988683) (lf 1135019265344110668) (lf 11610988683) (lf 11610988683)) (node (lf 101717107859607) (lf 1022425977131155478) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067596) (lf 6936723451720333836310) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 14093884496544902529086)) (node (node (lf 1548449) (lf 11677581358) (lf 1548449) (lf 1548449)) (node (lf 4228309039) (lf 1022435874480783408) (lf 4228309039) (lf 4228309039)) (node (lf 16712016041) (lf 999903581216161818) (lf 16712016041) (lf 16712016041)) (lf 3473717)) (node (node (lf 3288670247) (lf 136351925076026) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 17181925598) (lf 15638143177) (lf 15638143177)) (node (lf 17248919729) (lf 1153018272770555942) (lf 17248919729) (lf 17248919729)) (lf 3391845)) (node (node (lf 34637770711055) (lf 1026932871938179148) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449541) (lf 7674566188674247294990) (lf 16443449541) (lf 16443449541)) (node (lf 16712130791) (lf 7674701321951836094524) (lf 16712130791) (lf 16712130791)) (lf 11678048302))))) (node (node (node (node (node (lf 548871) (lf 100064618266676) (lf 548871) (lf 548871)) (node (lf 97318524477583) (lf 1135032458745249870) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 1153009475066789902) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 1153029269363392572) (lf 17114783927) (lf 17114783927))) (node (node (lf 13758734477) (lf 126452897726542) (lf 13758734477) (lf 13758734477)) (node (lf 135802505322663) (lf 138003608682518) (lf 135802505322663) (lf 135802505322663)) (node (lf 17047478490) (lf 1153012774138593302) (lf 17047478490) (lf 17047478490)) (lf 9445881521099734106334)) (node (node (lf 2214813711) (lf 126455514972206) (lf 2214813711) (lf 2214813711)) (node (lf 140200551866551) (lf 1022421581366280248) (lf 140200551866551) (lf 140200551866551)) (node (lf 893003) (lf 122056126201882) (lf 893003) (lf 893003)) (lf 3522871)) (node (node (lf 7046766629) (lf 1026922976333381690) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 7969633027961332547596) (lf 6107553867) (lf 6107553867)) (node (lf 17248690353) (lf 8560118003799113007142) (lf 17248690353) (lf 17248690353)) (lf 3408231))) (node (node (node (lf 319495) (lf 1135007170716205110) (lf 319495) (lf 319495)) (node (lf 1369121227842846736) (lf 1022407284762116108) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 118211661586583) (lf 846754801445732366) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 7969930293024530235454) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 126452897726560) (lf 2214731789) (lf 2214731789)) (node (lf 11511025036863824265240) (lf 1022418281220735008) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876069) (lf 7674701301061115166742) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 1319056) (lf 14362001460) (lf 1319056) (lf 1319056)) (node (lf 8338874188302428700867) (lf 1044959920737026108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958091) (lf 7969840204539308245024) (lf 1958091) (lf 1958091)) (lf 3260741)) (node (node (lf 3020251171) (lf 136353133035596) (lf 3020251171) (lf 3020251171)) (node (lf 100344827939107644646129676) (lf 792710506405560332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 679987) (lf 999900284157624368) (lf 679987) (lf 679987)) (lf 3506547))) (node (node (node (lf 1187975) (lf 14362001413) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1022401787338113038) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438467608) (lf 999913476015652878) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056315) (lf 140750642446404) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 837764095133827116) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 1022420480512458788) (lf 105016045559987) (lf 105016045559987)) (node (lf 131407277777063) (lf 8560262110191096102934) (lf 131407277777063) (lf 131407277777063)) (lf 3211543)) (node (node (lf 94569275629730) (lf 102266795671606) (lf 94569275629730) (lf 94569275629730)) (node (lf 118210990497987) (lf 124807858061382) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941709) (lf 936836689597956128) (lf 1941709) (lf 1941709)) (lf 3244369)) (node (node (lf 33538393350181) (lf 138552827412566) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758551566) (lf 999907978323214348) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1728691) (lf 999917876343930928) (lf 1728691) (lf 1728691)) (lf 3473789))) (node (node (node (lf 10403045515) (lf 16912539772) (lf 10403045515) (lf 10403045515)) (node (lf 34638307581975) (lf 140752723230734) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1153006177068728342) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852565098911132447113276) (lf 140751984623704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627467) (lf 9298077842039919706156) (lf 12550627467) (lf 12550627467)) (node (lf 12685107373) (lf 1022431475763118118) (lf 12685107373) (lf 12685107373)) (node (lf 13282196222757233557544) (lf 1153018271965249562) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3408175)) (node (node (lf 100617059360931) (lf 981884780768084022) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047094345) (lf 1044959922616074328) (lf 7047094345) (lf 7047094345)) (node (lf 1958063) (lf 855774095328395300) (lf 1958063) (lf 1958063)) (lf 3490139)) (node (node (lf 8707655931444491223180) (lf 139653278580836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 8559964868217642598414) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 999907981276004408) (lf 8523817079) (lf 8523817079)) (lf 11543830572)))) (node (node (node (node (lf 1335431) (lf 112159246352436) (lf 1335431) (lf 1335431)) (node (lf 105015105904783) (lf 9298185953719744233562) (lf 105015105904783) (lf 105015105904783)) (node (lf 65426780905495) (lf 7674593210272011567118) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 999913479102660668) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 117656804655190) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 1022407285701640218) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555735073) (lf 6936804516513626652694) (lf 53332555735073) (lf 53332555735073)) (lf 9408965512754617893054)) (node (node (lf 4228128783) (lf 1035923578652573742) (lf 4228128783) (lf 4228128783)) (node (lf 1144019321196298414) (lf 124806918537272) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 909355) (lf 999890387479085088) (lf 909355) (lf 909355)) (lf 3326265)) (node (node (lf 11342766245) (lf 981886979791339578) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 675616916093714444) (lf 14698504387) (lf 14698504387)) (node (lf 1153052362329948336) (lf 8560136018197622521894) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 3260777))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (node (lf 11879702697) (lf 1022420478901846028) (lf 11879702697) (lf 11879702697)) (node (lf 135804116066455) (lf 7969849201842958352398) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 972881979291402302) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5436088337) (lf 1135033558995271782) (lf 5436088337) (lf 5436088337)) (node (lf 12416630952) (lf 1022425977802244128) (lf 12416630952) (lf 12416630952)) (node (lf 107598678076771388835266596) (lf 8560145016600784257046) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260681)) (node (node (lf 11476967587) (lf 15435874356) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 1022425979815510078) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056395) (lf 1153024869437767712) (lf 2056395) (lf 2056395)) (lf 3227975)) (node (node (lf 3154468875) (lf 14630469710) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323533) (lf 7231952416195958210572) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1153024870511509552) (lf 2007267) (lf 2007267)) (lf 3408249))) (node (node (node (lf 1646737) (lf 14630469639) (lf 1646737) (lf 1646737)) (node (lf 31339638579237) (lf 1022413881966198798) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885015) (lf 122055320895502) (lf 16711885015) (lf 16711885015)) (node (lf 1007675) (lf 1153040265150922822) (lf 1007675) (lf 1007675))) (node (node (lf 14362534022) (lf 11543363628) (lf 14362534022) (lf 14362534022)) (node (lf 105015911276699) (lf 1022431475628900388) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870068535266394310) (lf 1044957169407819798) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522847)) (node (node (lf 125355869667493) (lf 112162400469046) (lf 125355869667493) (lf 125355869667493)) (node (lf 8486466154191170060422) (lf 140752723689542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676909) (lf 8560262115688654241824) (lf 15906676909) (lf 15906676909)) (lf 3408215)) (node (node (lf 90673421238059478307651620) (lf 126458467762266) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412361) (lf 122055186677772) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121131109) (lf 140752387964976) (lf 8121131109) (lf 8121131109)) (lf 3383707))) (node (node (node (lf 13624369291) (lf 112159246368844) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730988573316399126) (lf 1022405086409916438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020317460381850) (lf 7674566193072293806102) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975676) (lf 17181687900) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319067) (lf 9298140892434703007788) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 1044959919260631078) (lf 1564735) (lf 1564735)) (node (lf 15638257833) (lf 1153022670011826202) (lf 15638257833) (lf 15638257833)) (lf 3211569)) (node (node (lf 6715398561535624495238) (lf 112162668904506) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270279) (lf 15235530844) (lf 14564270279) (lf 14564270279)) (node (lf 16040927409) (lf 999917875538624548) (lf 16040927409) (lf 16040927409)) (lf 3318163)) (node (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 7010456380421731205134) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 1153040264211398712) (lf 8523800679) (lf 8523800679)) (lf 963864887317676076)))) (node (node (node (node (lf 1597603) (lf 9060483124) (lf 1597603) (lf 1597603)) (node (lf 7010555477762724118670) (lf 9372081016405773746266) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419007622332438) (lf 999895883829346318) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164280) (lf 999917877149237308) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 79174434898054) (lf 1135024762902249558) (lf 79174434898054) (lf 79174434898054)) (node (lf 9076653868811560468630) (lf 1022431474957811738) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401323032608) (lf 828744800982728726) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 17249050873)) (node (node (lf 4228046863) (lf 100062001020980) (lf 4228046863) (lf 4228046863)) (node (lf 1144019321196298414) (lf 140752723574840) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 109412288176133264657432618) (lf 7010591498306157215776) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473723)) (node (node (lf 11879653541) (lf 9371927876426256826426) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 999887087601975308) (lf 51132727140421) (lf 51132727140421)) (node (lf 958563) (lf 1153025969352065062) (lf 958563) (lf 958563)) (lf 3391851))) (node (node (node (lf 335879) (lf 1035930177937129530) (lf 335879) (lf 335879)) (node (lf 797232803100295312) (lf 1022431474018287628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 7674728318260832927758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956054201) (lf 122058542121022) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11879456911) (lf 11543150636) (lf 11879456911) (lf 11879456911)) (node (lf 16644513960) (lf 124809469231136) (lf 16644513960) (lf 16644513960)) (node (lf 9003056068993060733092) (lf 999906879482658838) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195149)) (node (node (lf 12013887651) (lf 112155421147188) (lf 12013887651) (lf 12013887651)) (node (lf 13758963909) (lf 1022425980218163268) (lf 13758963909) (lf 13758963909)) (node (lf 8389501029) (lf 999903581618815008) (lf 8389501029) (lf 8389501029)) (lf 3457357)) (node (node (lf 11611234443) (lf 16643981390) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697804) (lf 1153024868095590412) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 7674728336952530599984) (lf 2023651) (lf 2023651)) (lf 3506553))) (node (node (node (lf 1006739467) (lf 15301640197) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 1022425976594284558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 5903651740395191353366) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 140752388145222) (lf 2056379) (lf 2056379))) (node (node (lf 5972893719) (lf 125355869110316) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 1044959919126413348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908841) (lf 7010483408616565243930) (lf 1908841) (lf 1908841)) (lf 3195173)) (node (node (lf 56628540203047) (lf 12214599734) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 124809469624400) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 140752387833888) (lf 8523735143) (lf 8523735143)) (lf 3178841)) (node (node (lf 103915728511141) (lf 15301640288) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 5903633721598635327502) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564533) (lf 846777891189915704) (lf 7852564533) (lf 7852564533)) (lf 3506559))) (node (node (node (lf 9887797105876965343236) (lf 1026932871938015239) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091751) (lf 1022418280549646358) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725718605901) (lf 8560009908611962896406) (lf 68725718605901) (lf 68725718605901)) (lf 14093884496544902529086)) (node (node (lf 1548443) (lf 819750794927980590) (lf 1548443) (lf 1548443)) (node (lf 4228341807) (lf 1022420481317765168) (lf 4228341807) (lf 4228341807)) (node (lf 136904835899593) (lf 7674701303260138422298) (lf 136904835899593) (lf 136904835899593)) (lf 3375413)) (node (node (lf 8486322024707295297670) (lf 12483035194) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 17181925468) (lf 15638012101) (lf 15638012101)) (node (lf 15906709713) (lf 6936768496512700645414) (lf 15906709713) (lf 15906709713)) (lf 3490145)) (node (node (lf 34637904994319) (lf 963882476886474828) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564352197) (lf 6789122473134578204686) (lf 14564352197) (lf 14564352197)) (node (lf 7986798647) (lf 1044957171689521208) (lf 7986798647) (lf 7986798647)) (lf 1116987274648551468)))) (node (node (node (node (lf 565253) (lf 918834388602028086) (lf 565253) (lf 565253)) (node (lf 8781505959783715618958) (lf 1022395190134030348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881943) (lf 999900281875922958) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956299993) (lf 140752388063292) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1140973581) (lf 1117012563415990362) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136297) (lf 1044959918455324698) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876195) (lf 7010609507207108591638) (lf 1876195) (lf 1876195)) (lf 3227907)) (node (node (lf 1318945) (lf 102261024309300) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1022431477239513148) (lf 13624713411) (lf 13624713411)) (node (lf 1941707) (lf 8560118000500578123808) (lf 1941707) (lf 1941707)) (lf 3547567)) (node (node (lf 15637815465) (lf 119860458373196) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 1153011673955860492) (lf 51132458639373) (lf 51132458639373)) (node (lf 974931) (lf 999917875672842278) (lf 974931) (lf 974931)) (lf 3482023))) (node (node (node (lf 335897) (lf 13691314252) (lf 335897) (lf 335897)) (node (lf 3557187619) (lf 1044959917515800588) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348809) (lf 999907978457432078) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812229816) (lf 999913479639531588) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11879587985) (lf 100067101294636) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665754) (lf 140754333990944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65427854647335) (lf 936831192039817238) (lf 65427854647335) (lf 65427854647335)) (lf 3326221)) (node (node (lf 55528894341157) (lf 119852807864372) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 1044959921273897028) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389500973) (lf 882793494069411872) (lf 8389500973) (lf 8389500973)) (lf 3457359)) (node (node (lf 12550758563) (lf 14362083414) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 882782498953134092) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056403) (lf 1153030368069730352) (lf 2056403) (lf 2056403)) (lf 3375485))) (node (node (node (lf 1812062219) (lf 16643981317) (lf 1812062219) (lf 1812062219)) (node (lf 1499191) (lf 78071970103310) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191309338) (lf 7674539171474529533974) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020088513050675347548) (lf 140751447752784) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 1022418281623388198) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500738633) (lf 999887088541499418) (lf 66527500738633) (lf 66527500738633)) (lf 3309863)) (node (node (lf 88859811120685952419553286) (lf 138550679928886) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 140754334384208) (lf 5436416069) (lf 5436416069)) (node (lf 8523735087) (lf 828752497564123172) (lf 8523735087) (lf 8523735087)) (lf 3359067)) (node (node (lf 103915460010125) (lf 17046683744) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 7674521152677973508110) (lf 14027432081) (lf 14027432081)) (node (lf 16980549861) (lf 999903583229427768) (lf 16980549861) (lf 16980549861)) (lf 94567060111404))) (node (node (node (lf 13758472331) (lf 117656804573262) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669463) (lf 1022431474689376278) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202699612375) (lf 7010510428015306260502) (lf 140202699612375) (lf 140202699612375)) (lf 141304358953183)) (node (node (lf 12684894349) (lf 117659421818926) (lf 12684894349) (lf 12684894349)) (node (lf 69823216672815) (lf 124806381666352) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150634525732254580904) (lf 1153025968546758682) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522869)) (node (node (lf 3825541159) (lf 138550948364346) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 140753059471464) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906513073) (lf 6936804525309719674918) (lf 15906513073) (lf 15906513073)) (lf 3424613)) (node (node (lf 91277957943850287122169870) (lf 1035940071327137868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1777861) (lf 7969714093854136991758) (lf 1777861) (lf 1777861)) (node (lf 16712130775) (lf 7969849227131725791292) (lf 16712130775) (lf 16712130775)) (lf 95666571952174))))) (node (node (node (node (node (lf 548875) (lf 425989) (lf 548875) (lf 548875)) (node (lf 105015240155279) (lf 1144039658134208590) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106587207) (lf 999889286759481358) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 1153030368875036732) (lf 16577781975) (lf 16577781975))) (node (node (lf 918828891648401546) (lf 136348502523982) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135802505322647) (lf 1044959918186889238) (lf 135802505322647) (lf 135802505322647)) (node (lf 17047478486) (lf 7674638250666331865110) (lf 17047478486) (lf 17047478486)) (lf 9445881521099734106302)) (node (node (lf 4228128795) (lf 136351119769646) (lf 4228128795) (lf 4228128795)) (node (lf 140200551866543) (lf 1022425979412856888) (lf 140200551866543) (lf 140200551866543)) (node (lf 892971) (lf 1044957169676255258) (lf 892971) (lf 892971)) (lf 3227961)) (node (node (lf 3825606697) (lf 1116994970222968890) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 639588119074684940) (lf 13758980291) (lf 13758980291)) (node (lf 1153052362330144976) (lf 1153022670817132582) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 3424615))) (node (node (node (lf 581639) (lf 1144014369970962486) (lf 581639) (lf 581639)) (node (lf 1369121227708629008) (lf 1022408384273760268) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804653068487) (lf 999902480899211278) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956283625) (lf 936853182272372798) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3288473613) (lf 138547525812320) (lf 3288473613) (lf 3288473613)) (node (lf 94300641405253634983526424) (lf 1022420480244023328) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 57731139018789) (lf 7969849206241004863510) (lf 57731139018789) (lf 57731139018789)) (lf 3178761)) (node (node (lf 2617548835) (lf 14630469684) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1130531062436134972) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 846764697050382368) (lf 1958059) (lf 1958059)) (lf 3293509)) (node (node (lf 3959791659) (lf 138552156323916) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 999895883695128588) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 8560118009296671146032) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539315))) (node (node (node (lf 1384583) (lf 14362001415) (lf 1384583) (lf 1384583)) (node (lf 12550824099) (lf 1022405085873045518) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 1153035863346249742) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1024123) (lf 999913479773749318) (lf 1024123) (lf 1024123))) (node (node (lf 5838921751) (lf 9150422824656682041388) (lf 5838921751) (lf 5838921751)) (node (lf 105016045559963) (lf 1130506871569350692) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108608413863) (lf 1153040261929697302) (lf 128108608413863) (lf 128108608413863)) (lf 3359007)) (node (node (lf 1026915284316102818) (lf 837769591484006454) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 127008023044291) (lf 124809469542470) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941677) (lf 999913477223612448) (lf 1941677) (lf 1941677)) (lf 3260753)) (node (node (lf 26941055082509) (lf 139652339056726) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920480632667160590) (lf 999913475881435148) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9224480056518695862450) (lf 1153040263674527792) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3506557))) (node (node (node (lf 11476787339) (lf 17046683653) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 140747018821646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868874) (lf 6789122477532624715798) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224653501) (lf 140752388292696) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 981879282807193644) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 1022435873809694758) (lf 16980091067) (lf 16980091067)) (node (lf 15638257893) (lf 6936804518712649908250) (lf 15638257893) (lf 15638257893)) (lf 3440943)) (node (node (lf 127005338427555) (lf 9150566945342316298294) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 140751984681048) (lf 7047159881) (lf 7047159881)) (node (lf 17114718439) (lf 999903581887250468) (lf 17114718439) (lf 17114718439)) (lf 3539291)) (node (node (lf 8707709976289488486540) (lf 136354877866086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586579) (lf 1153003977508569102) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 936849883737489464) (lf 8121147495) (lf 8121147495)) (lf 918828887084204039)))) (node (node (node (node (lf 1597575) (lf 9060335668) (lf 1597575) (lf 1597575)) (node (lf 105015105872015) (lf 9150621008329054142554) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419557713788998) (lf 999890386271125518) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528305946681) (lf 8560226102284798001212) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 81605370723237347941498886) (lf 1026938371845161046) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653869361651925142) (lf 1022418280818081818) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287299617) (lf 7010591492808599076886) (lf 53332287299617) (lf 53332287299617)) (lf 141304359002361)) (node (node (lf 1812127759) (lf 1135002771931119662) (lf 1812127759) (lf 1812127759)) (node (lf 139650796044470) (lf 122058139525176) (lf 139650796044470) (lf 139650796044470)) (node (lf 811083) (lf 999895885037305888) (lf 811083) (lf 811083)) (lf 3359035)) (node (node (lf 11879653543) (lf 8412697184591615311930) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 999881590043754508) (lf 14698504331) (lf 14698504331)) (node (lf 1153052362061512880) (lf 1153024869840420902) (lf 1153052362061512880) (lf 1153052362061512880)) (lf 3309929))) (node (node (node (lf 1630343) (lf 918836587625283642) (lf 1630343) (lf 1630343)) (node (lf 11879702673) (lf 1022421578413490188) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 855762000700489742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 999917877283455038) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5436219409) (lf 1144052852877934716) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 1022431475360464928) (lf 16644513974) (lf 16644513974)) (node (lf 128108474179749) (lf 1153025968278323222) (lf 128108474179749) (lf 128108474179749)) (lf 3293449)) (node (node (lf 12013838499) (lf 16643981364) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512800755716) (lf 1022435875420307518) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2056363) (lf 7674701306558673305632) (lf 2056363) (lf 2056363)) (lf 3342663)) (node (node (lf 11745468587) (lf 786510) (lf 11745468587) (lf 11745468587)) (node (lf 1062963875027697860) (lf 7674674273965792755724) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007251) (lf 855780692398161968) (lf 2007251) (lf 2007251)) (lf 3424633))) (node (node (node (lf 1646761) (lf 14630838362) (lf 1646761) (lf 1646761)) (node (lf 33538930286629) (lf 1022418280012775438) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043081) (lf 140747018567694) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072827) (lf 122059078991942) (lf 2072827) (lf 2072827))) (node (node (lf 117659959222406) (lf 117659287601196) (lf 117659959222406) (lf 117659959222406)) (node (lf 105015911211163) (lf 1022435873675477028) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394278) (lf 140752387751958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211553)) (node (node (lf 1368103) (lf 12214452278) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 140754334302278) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980484301) (lf 1153040262600785952) (lf 16980484301) (lf 16980484301)) (lf 3424599)) (node (node (lf 90673421238057828838834188) (lf 136354072559706) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412305) (lf 140746884349964) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131061) (lf 1153049059767681072) (lf 8121131061) (lf 8121131061)) (lf 3408255))) (node (node (node (lf 7453250302387237781643) (lf 981896878013235276) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091763) (lf 1022407285433204758) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956382669815962) (lf 7969714098252183502870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 140753058463836) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805797005) (lf 1135001672419639340) (lf 10805797005) (lf 10805797005)) (node (lf 34638576148527) (lf 140752723427366) (lf 34638576148527) (lf 34638576148527)) (node (lf 16712016101) (lf 7010609509406131847194) (lf 16712016101) (lf 16712016101)) (lf 3244337)) (node (node (lf 8486285992611741450374) (lf 12482887738) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 16846143580) (lf 15638012103) (lf 15638012103)) (node (lf 17248936145) (lf 122056797290532) (lf 17248936145) (lf 17248936145)) (lf 3375457)) (node (node (lf 34637904994347) (lf 139654620758136) (lf 34637904994347) (lf 34637904994347)) (node (lf 14698602707) (lf 693632414114856974) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 122058139467832) (lf 8523800663) (lf 8523800663)) (lf 94567060471852)))) (node (node (node (node (lf 106663500660870) (lf 126452897726516) (lf 106663500660870) (lf 106663500660870)) (node (lf 8781505959783715651750) (lf 1135032458745249888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748119) (lf 1153018271159943182) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466033208) (lf 1153040264479834172) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 95667176464518) (lf 119855827910746) (lf 95667176464518) (lf 95667176464518)) (node (lf 1515577) (lf 1022435873004388378) (lf 1515577) (lf 1515577)) (node (lf 1585320401054597152) (lf 999900282412793878) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 141304291885304)) (node (node (lf 1288063580436119566) (lf 1135007169977434164) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 4765294659) (lf 140754334187576) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 7969822190140798730272) (lf 1958125) (lf 1958125)) (lf 3506491)) (node (node (lf 12416524453) (lf 1135009369001033786) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 7674584201973245181964) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 999906880556400678) (lf 958547) (lf 958547)) (lf 3457387))) (node (node (node (lf 598023) (lf 1135009369739460666) (lf 598023) (lf 598023)) (node (lf 1466419) (lf 1022435872064864268) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 882783598464761870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 140750239793214) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14026940559) (lf 918828887084269612) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 138003608764448) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 7674737329858134196246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244301)) (node (node (lf 8338730055520019054755) (lf 981896874993221684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 1022431477776384068) (lf 15369609413) (lf 15369609413)) (node (lf 7315693645) (lf 8560145022098342395936) (lf 7315693645) (lf 7315693645)) (lf 3359055)) (node (node (lf 11745452195) (lf 16912449614) (lf 11745452195) (lf 11745452195)) (node (lf 1062962225558880396) (lf 855760901188861964) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 882802290162434096) (lf 2023635) (lf 2023635)) (lf 3539321))) (node (node (node (lf 1812045835) (lf 15301927012) (lf 1812045835) (lf 1812045835)) (node (lf 11363716799950966136882) (lf 936826794463068174) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033349713947) (lf 6789095455934860443670) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 999917878491414608) (lf 2072701) (lf 2072701))) (node (node (lf 3825475609) (lf 126455380754476) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 140752723410980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66527500755045) (lf 7674566195271317061658) (lf 66527500755045) (lf 66527500755045)) (lf 3227941)) (node (node (lf 88858040197222780681601030) (lf 125356540198966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 138003609157712) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 999895885305741348) (lf 7449927759) (lf 7449927759)) (lf 3227993)) (node (node (lf 97318390243469) (lf 15435874400) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 6789077437138304417806) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980582645) (lf 999902483717783608) (lf 16980582645) (lf 16980582645)) (lf 3539327))) (node (node (node (lf 9887797121270128132100) (lf 1035940073541779532) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091735) (lf 1022420479572934678) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725987057741) (lf 1153009475603660822) (lf 68725987057741) (lf 68725987057741)) (lf 1720444884832141374)) (node (node (lf 12684845197) (lf 102266258800686) (lf 12684845197) (lf 12684845197)) (node (lf 69823216705583) (lf 1022424879364341808) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835899561) (lf 7969849208440028119066) (lf 136904835899561) (lf 136904835899561)) (lf 3391797)) (node (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 127558584352872) (lf 14564335817) (lf 14564335817)) (node (lf 15906709681) (lf 999895885439959078) (lf 15906709681) (lf 15906709681)) (lf 3514795)) (node (node (lf 61027123601455) (lf 981896875395989580) (lf 61027123601455) (lf 61027123601455)) (node (lf 1777875) (lf 6936696425724523053070) (lf 1777875) (lf 1777875)) (node (lf 7986667575) (lf 7231979464182001549372) (lf 7986667575) (lf 7986667575)) (lf 95666571739182)))) (node (node (node (node (lf 1105927) (lf 100064618463286) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 1022399588180606988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 8560117990604973473806) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956299961) (lf 1153049060572987452) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214731791) (lf 1135026961925505114) (lf 2214731791) (lf 2214731791)) (node (lf 66524279136281) (lf 1022407286104293408) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892579) (lf 846759199492243478) (lf 1892579) (lf 1892579)) (lf 3416479)) (node (node (lf 6509830169) (lf 1135009369000722484) (lf 6509830169) (lf 6509830169)) (node (lf 13624729795) (lf 103360737542204) (lf 13624729795) (lf 13624729795)) (node (lf 1941675) (lf 1153022670414479392) (lf 1941675) (lf 1941675)) (lf 3178821)) (node (node (lf 15637881001) (lf 13690994764) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 999890386136907788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974899) (lf 1153040263003439142) (lf 974899) (lf 974899)) (lf 3359091))) (node (node (node (lf 598041) (lf 638981) (lf 598041) (lf 598041)) (node (lf 3959873587) (lf 140752723214348) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 8560181040999756775438) (lf 66526963769431) (lf 66526963769431)) (node (lf 9187586568371679461560) (lf 1153035866970128452) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14027071633) (lf 102266124582956) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550600218) (lf 1022408385884373028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108203214782563847118798918) (lf 999913476552523798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 138546787237940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151012419) (lf 140752723673156) (lf 56630151012419) (lf 56630151012419)) (node (lf 7315497005) (lf 891800693324169248) (lf 7315497005) (lf 7315497005)) (lf 3490127)) (node (node (lf 12550758539) (lf 125358687682646) (lf 12550758539) (lf 12550758539)) (node (lf 61028197523471) (lf 999906878811570188) (lf 61028197523471) (lf 61028197523471)) (node (lf 2056371) (lf 936845485690978352) (lf 2056371) (lf 2056371)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 16644104312) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930791) (lf 124804099964942) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584816600607743361050) (lf 7969687076654419230742) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347516) (lf 1044957173300133968) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6107127827) (lf 8043699245025388494892) (lf 6107127827) (lf 6107127827)) (node (lf 68723570860085) (lf 1130506871703568422) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500738601) (lf 1153009475872096282) (lf 66527500738601) (lf 66527500738601)) (lf 3326247)) (node (node (lf 88859811120685952352403462) (lf 139650191573046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286981) (lf 124809066020952) (lf 5973286981) (lf 5973286981)) (node (lf 7449731119) (lf 7010609514903689986084) (lf 7449731119) (lf 7449731119)) (lf 3391835)) (node (node (lf 130304812884133) (lf 126459138850916) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912656949392) (lf 7969669057857863204878) (lf 114912656949392) (lf 114912656949392)) (node (lf 2072821) (lf 1153025970560024632) (lf 2072821) (lf 2072821)) (lf 837764097751072812))) (node (node (node (lf 112711552835723) (lf 119855827861582) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015642841239) (lf 1022435872735952918) (lf 105015642841239) (lf 105015642841239)) (node (lf 139652943790294) (lf 7674593214670058078230) (lf 139652943790294) (lf 139652943790294)) (lf 141304358953151)) (node (node (lf 1548429) (lf 119858445107246) (lf 1548429) (lf 1548429)) (node (lf 8523341879) (lf 1044959919931719728) (lf 8523341879) (lf 8523341879)) (node (lf 909421) (lf 999906879751094298) (lf 909421) (lf 909421)) (lf 3408183)) (node (node (lf 7046766631) (lf 139650460008506) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 140754334580840) (lf 1663051) (lf 1663051)) (node (lf 17248886993) (lf 7010591501604692099110) (lf 17248886993) (lf 17248886993)) (lf 3457381)) (node (node (lf 91277957943850287122137102) (lf 1135019264605683788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 2007257) (lf 720654011879129102) (lf 2007257) (lf 2007257)) (node (lf 16712130743) (lf 999903583497863228) (lf 16712130743) (lf 16712130743)) (lf 963865986829303854))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 425991) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 1135043453861691470) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 1153011674090078222) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 7969930291925018607676) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 138547525812302) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 140754333909014) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555800657) (lf 999895884366217238) (lf 53332555800657) (lf 53332555800657)) (lf 9445881521099733975230)) (node (node (lf 2214780943) (lf 138550143057966) (lf 2214780943) (lf 2214780943)) (node (lf 140200551833775) (lf 1022431476971077688) (lf 140200551833775) (lf 140200551833775)) (node (lf 909411) (lf 140752387784730) (lf 909411) (lf 909411)) (lf 3277113)) (node (node (lf 7046832169) (lf 1135009369000886330) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 1152999579327774732) (lf 14698520779) (lf 14698520779)) (node (lf 1153052362330144944) (lf 7010609516003201613862) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 3457383))) (node (node (node (lf 1171591) (lf 12482723845) (lf 1171591) (lf 1171591)) (node (lf 97318524526737) (lf 1022413881831981068) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976533143) (lf 1153024868229808142) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956283609) (lf 999913479236878398) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5435957261) (lf 1035953267681312868) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289750265880) (lf 1022421579755667488) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 107598678076773038304280644) (lf 855766398747000854) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211529)) (node (node (lf 2886000675) (lf 786484) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 140752723607612) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859787) (lf 999902482107170848) (lf 1859787) (lf 1859787)) (lf 3342661)) (node (node (lf 3154468899) (lf 139651667968076) (lf 3154468899) (lf 3154468899)) (node (lf 112713566560397) (lf 1153018271025725452) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 1153022671488221232) (lf 2023669) (lf 2023669)) (lf 3252619))) (node (node (node (lf 1646727) (lf 14362402902) (lf 1646727) (lf 1646727)) (node (lf 102266796662946) (lf 1022407284896333838) (lf 102266796662946) (lf 102266796662946)) (node (lf 12691900407449987383320) (lf 999917874062229518) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1040507) (lf 1153035867104346182) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 9371783753541599313964) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916399648923) (lf 1022424878559035428) (lf 103916399648923) (lf 103916399648923)) (node (lf 131407143297191) (lf 122055857766422) (lf 131407143297191) (lf 131407143297191)) (lf 3408159)) (node (node (lf 125355601207458) (lf 8043618185729653817398) (lf 125355601207458) (lf 125355601207458)) (node (lf 963880284776317062) (lf 138003609075782) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980484325) (lf 1153035864554209312) (lf 16980484325) (lf 16980484325)) (lf 3342673)) (node (node (lf 33538393350157) (lf 14630518874) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 1153035863212032012) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 122057602596912) (lf 2007157) (lf 2007157)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 17046683655) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 140754333843470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868826) (lf 6936696430122569564182) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975724) (lf 1153049062452035672) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 1026915279751987244) (lf 14698373275) (lf 14698373275)) (node (lf 16980091053) (lf 124805710577702) (lf 16980091053) (lf 16980091053)) (node (lf 136904835916005) (lf 7010591495007622332442) (lf 136904835916005) (lf 136904835916005)) (lf 3457327)) (node (node (lf 127005875298467) (lf 1135007169977778230) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 140752723837016) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 999907979933827108) (lf 16040911023) (lf 16040911023)) (lf 3244381)) (node (node (lf 8707709974640019669132) (lf 138553901154406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761491) (lf 5903651735997144842254) (lf 1761491) (lf 1761491)) (node (lf 8121147479) (lf 999913478834225208) (lf 8121147479) (lf 8121147479)) (lf 918828891043889196)))) (node (node (node (node (lf 1335435) (lf 117656804573236) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 9298194960918998990938) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419557713788950) (lf 1153012773601722382) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66527500640313) (lf 1153035866433257532) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 96216999387275) (lf 1035945571099918422) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076626847213796245654) (lf 1022424877887946778) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401323098192) (lf 7674674279463350894614) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 17249067261)) (node (node (lf 4228079639) (lf 9150566940944269787182) (lf 4228079639) (lf 4228079639)) (node (lf 139650796044462) (lf 124809469427768) (lf 139650796044462) (lf 139650796044462)) (node (lf 811051) (lf 1153018272367902752) (lf 811051) (lf 811051)) (lf 3391803)) (node (node (lf 12416524455) (lf 9150566947541339553850) (lf 12416524455) (lf 12416524455)) (node (lf 981896882577490058) (lf 999883789067042828) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1153051262549885104) (lf 855775194840023078) (lf 1153051262549885104) (lf 1153051262549885104)) (lf 3342697))) (node (node (node (lf 139271) (lf 102263641718842) (lf 139271) (lf 139271)) (node (lf 11879686313) (lf 1022424876948422668) (lf 11879686313) (lf 11879686313)) (node (lf 8191327264458147414166) (lf 999903580410855438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 8560262132181328658494) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731956877) (lf 95669054717996) (lf 9731956877) (lf 9731956877)) (node (lf 136351858475176) (lf 1022435873407041568) (lf 136351858475176) (lf 136351858475176)) (node (lf 9003074085041039229124) (lf 7674728322658879438870) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326217)) (node (node (lf 11476983971) (lf 16912449588) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 138003609010238) (lf 13758931139) (lf 13758931139)) (node (lf 1663147) (lf 7969849211738563002400) (lf 1663147) (lf 1663147)) (lf 3375437)) (node (node (lf 11611234467) (lf 15301640270) (lf 11611234467) (lf 11611234467)) (node (lf 936861435992506508) (lf 828739303424589836) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 999903582692556848) (lf 2007219) (lf 2007219)) (lf 3449251))) (node (node (node (lf 109962438246534) (lf 786437) (lf 109962438246534) (lf 109962438246534)) (node (lf 64325524332597) (lf 1022420479036063758) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711885001) (lf 140752387686414) (lf 16711885001) (lf 16711885001)) (node (lf 2089211) (lf 140750776664134) (lf 2089211) (lf 2089211))) (node (node (lf 2214797335) (lf 119858310889516) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 124805576359972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076843046387410583718) (lf 6789122479731647971354) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244321)) (node (node (lf 30239724216359) (lf 117659958689846) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1022435876628267088) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484269) (lf 122056528855072) (lf 16980484269) (lf 16980484269)) (lf 3473751)) (node (node (lf 103915460059301) (lf 138553095848026) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 140752387670028) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566565) (lf 7010609525898806263864) (lf 8389566565) (lf 8389566565)) (lf 3441023))) (node (node (node (lf 1155085) (lf 112156629106695) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1022408384944848918) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817037) (lf 720658409925640214) (lf 53332555817037) (lf 53332555817037)) (lf 2089087)) (node (node (lf 12684894363) (lf 11677368366) (lf 12684894363) (lf 12684894363)) (node (lf 4228341815) (lf 140754334040102) (lf 4228341815) (lf 4228341815)) (node (lf 15638241481) (lf 999902481704517658) (lf 15638241481) (lf 15638241481)) (lf 3309873)) (node (node (lf 8486322021408760414342) (lf 117660227125306) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 127558583386204) (lf 14027399365) (lf 14027399365)) (node (lf 17248936113) (lf 1044925280483508260) (lf 17248936113) (lf 17248936113)) (lf 3408225)) (node (node (lf 34637904994343) (lf 139654889193596) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 999883789201260558) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 1044936275599786040) (lf 8523800631) (lf 8523800631)) (lf 1026915279751708679)))) (node (node (node (node (lf 106501) (lf 136347495333895) (lf 106501) (lf 106501)) (node (lf 8781442908838841073806) (lf 1144052852273938528) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881991) (lf 6936804512115580141582) (lf 122610110881991) (lf 122610110881991)) (node (lf 113643491687329514818043960) (lf 122058407903292) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 95667109314694) (lf 1026940570868416602) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772813337) (lf 124804905271322) (lf 31339772813337) (lf 31339772813337)) (node (lf 827491) (lf 8560117995003019984918) (lf 827491) (lf 827491)) (lf 3162371)) (node (node (lf 1288063580436086798) (lf 12482723892) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 5570617411) (lf 1022424880169648188) (lf 5570617411) (lf 5570617411)) (node (lf 1941731) (lf 828750298540867616) (lf 1941731) (lf 1941731)) (lf 3522875)) (node (node (lf 15637749925) (lf 13690847308) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 738667310877016076) (lf 51132727140365) (lf 51132727140365)) (node (lf 958515) (lf 999907980068044838) (lf 958515) (lf 958515)) (lf 3506539))) (node (node (node (lf 598021) (lf 1144016568389681159) (lf 598021) (lf 598021)) (node (lf 3691421747) (lf 124803965747212) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1153029266276384782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360920) (lf 1044957172092174398) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805715085) (lf 94563234906156) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 1044959918857977888) (lf 34638710399003) (lf 34638710399003)) (node (lf 1892455) (lf 999907978994302998) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 1351717) (lf 112156629106740) (lf 1351717) (lf 1351717)) (node (lf 1026932878649893058) (lf 124807723843652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693613) (lf 1153025968949411872) (lf 7315693613) (lf 7315693613)) (lf 3408207)) (node (node (lf 12550791339) (lf 17046683726) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027648652) (lf 999903580276637708) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 1153029268558086192) (lf 2023603) (lf 2023603)) (lf 3187075))) (node (node (node (lf 2885787659) (lf 15435874309) (lf 2885787659) (lf 2885787659)) (node (lf 11363716797751741530148) (lf 1022431474152505358) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12765696388745191374922) (lf 6936669408524805292054) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 68727329366109) (lf 1153040265822011472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5972959257) (lf 136350985551916) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 140754334023716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500755017) (lf 7969714100451206758426) (lf 66527500755017) (lf 66527500755017)) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 126456051843126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 1044959922079203408) (lf 5973286983) (lf 5973286983)) (node (lf 7449927727) (lf 1153018272636338212) (lf 7449927727) (lf 7449927727)) (lf 3277145)) (node (node (lf 103915728511117) (lf 16643981408) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632368042000) (lf 6936651389728249266190) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712114405) (lf 1153024871048380472) (lf 16712114405) (lf 16712114405)) (lf 9060122629))) (node (node (node (lf 9887797121270329483268) (lf 1117004866834595916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135802505339063) (lf 1022424877619511318) (lf 135802505339063) (lf 135802505339063)) (node (lf 1567320846489067610) (lf 999889287296352278) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 1720444884832075838)) (node (node (lf 1319053) (lf 112161863598126) (lf 1319053) (lf 1319053)) (node (lf 8523341883) (lf 1022425978875985968) (lf 8523341883) (lf 8523341883)) (node (lf 16712016073) (lf 855768597770256410) (lf 16712016073) (lf 16712016073)) (lf 3424565)) (node (node (lf 2751782949) (lf 126456320278586) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 17181687907) (lf 15638077641) (lf 15638077641)) (node (lf 17248919761) (lf 8560081975002093977638) (lf 17248919761) (lf 17248919761)) (lf 3375461)) (node (node (lf 25841409253391) (lf 9298140910026889052236) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728709) (lf 7010483402019495477262) (lf 1728709) (lf 1728709)) (node (lf 17114800375) (lf 7305766440476973973564) (lf 17114800375) (lf 17114800375)) (lf 11677319175)))) (node (node (node (node (lf 122887) (lf 981884783385329718) (lf 122887) (lf 122887)) (node (lf 1450033) (lf 1022401787203895308) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 1153022669206519822) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456473) (lf 999906882167013438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473615) (lf 1144034160575987719) (lf 3288473615) (lf 3288473615)) (node (lf 66524279119913) (lf 1022408385615937568) (lf 66524279119913) (lf 66524279119913)) (node (lf 1859779) (lf 999902481436082198) (lf 1859779) (lf 1859779)) (lf 3514795)) (node (node (lf 6509830161) (lf 13690830900) (lf 6509830161) (lf 6509830161)) (node (lf 14161600707) (lf 124807186972732) (lf 14161600707) (lf 14161600707)) (node (lf 1958115) (lf 7010609512704666730528) (lf 1958115) (lf 1958115)) (lf 3195205)) (node (node (lf 1400875) (lf 125358016593996) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 7231916387398939181068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811091) (lf 140748629180454) (lf 811091) (lf 811091)) (lf 3391859))) (node (node (node (lf 598057) (lf 638983) (lf 598057) (lf 598057)) (node (lf 3959840787) (lf 140754333827084) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769417) (lf 1153030365788028942) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302006923448) (lf 999917877686108228) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14027202705) (lf 837764093925867564) (lf 14027202705) (lf 14027202705)) (node (lf 94905178115550791936065562) (lf 1022413883442593828) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563847118798886) (lf 1153035863883120662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303)) (node (node (lf 88255274378863047984037892) (lf 138546787385396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 1022431477910601798) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 999907979665391648) (lf 1941733) (lf 1941733)) (lf 3539279)) (node (node (lf 6862972516324592599178) (lf 126458199326806) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920481182758551622) (lf 8560172032700990390284) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1859795) (lf 999913478297354288) (lf 1859795) (lf 1859795)) (lf 3416479))) (node (node (node (lf 11476770955) (lf 16912449541) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930775) (lf 1044959917650018318) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388194831515674) (lf 693636812161368086) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675216444) (lf 140752388227152) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6107127819) (lf 918828888426643500) (lf 6107127819) (lf 6107127819)) (node (lf 68723570860077) (lf 1022424878693253158) (lf 68723570860077) (lf 68723570860077)) (node (lf 108807751456828358694338600) (lf 999890387076431898) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440941)) (node (node (lf 100617059377319) (lf 918834385984782390) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028805) (lf 124809469689944) (lf 7047028805) (lf 7047028805)) (node (lf 1958119) (lf 999902482375606308) (lf 1958119) (lf 1958119)) (lf 3440987)) (node (node (lf 6936768500368374268044) (lf 136354743648356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 675618015605342222) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7674728341350577111096) (lf 2007269) (lf 2007269)) (lf 11543085061))) (node (node (node (lf 11611021453) (lf 9060483150) (lf 11611021453) (lf 11611021453)) (node (lf 100617327796375) (lf 124804636835862) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967062742) (lf 747680007689912342) (lf 14967062742) (lf 14967062742)) (lf 141304358756543)) (node (node (lf 103364831690892) (lf 11677728814) (lf 103364831690892) (lf 103364831690892)) (node (lf 8523341871) (lf 140754334122032) (lf 8523341871) (lf 8523341871)) (node (lf 893027) (lf 999907979262738458) (lf 893027) (lf 893027)) (lf 3424567)) (node (node (lf 3288670245) (lf 9298077849736501100602) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 5903597691702104670220) (lf 5302231115) (lf 5302231115)) (node (lf 17248886961) (lf 828753597075750950) (lf 17248886961) (lf 17248886961)) (lf 3539301)) (node (node (lf 91277957943849737030778894) (lf 1026940568519524430) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2007237) (lf 999887087736193038) (lf 2007237) (lf 2007237)) (node (lf 17114783975) (lf 8560145037491505184828) (lf 17114783975) (lf 17114783975)) (lf 981880385338818606))))))
set_option maxRecDepth 524288 in
private def p26546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216456e82dd10112b765928add09722c627ddc5b10a4216a427b858506ea18da7dcc1d716523ee449482dd13c13ee632989749f6f01fc0f241d783ae3ec27dac33f11013ec62d885a90c763ebe328864f0896225e23e8b788da7225c02741d783ae18d427b819d1f5e1b4c7d84fb3888e1aae02086ab0ead3ec6290858b0b7614b432985a908020ba407e81e3028e004c005833707b6013a369c0fd1f5e075c2c08b5b0a5628fc1d986d28e871d0c3544b7386c2035c246844707ae2b5e3aa87438f4e1d0a3c4c231009d1b4e4cf839716e5075e2d885210b52182c2c385850c6e066405f837516fa3ec40e081d703a628fc56b801703063ecc27187890f721b4c09f81251daa2bba7d9c359169a00b40274fb18ca60ba236ac7a70da93ebe2dc85210ca616a427685870962074c1744fad834a0b7c15e4fab84523ea62b182189cff193473f4fa7857a3e6422f4fa587da0c7c1a34f858ca211a423385231f093e8e7ba846b0a620fc47d0c1b3035e00527cfc31f063210027cec0bd02453a361718e8c9f37091478a4f2b8c9e15a47954f998e2e1c6c3b24f978c960bc479c4f738bea3dca77bc6511ded3e563268ef69f2702ec091474d8f5e1d32758c3e908c91e4e75887929f231dd439e4f8f83323e3605f804e9f171c6c38b47878f361e1a77dc64b05e23bea7c4c64b047a0bbc15c47c98f921c34339c6470ce6167415c4f879d661eea7c2c5b50d153e0e1f084569f03192c070845a9eff1efc3b74f778ca60c142b4853108c60e341c58f7705ad3df63dd87358f961cd27bdc5eb0aa619c27bcc0b301253dde12280149eeb149c2df846a9ee703141354f71867e12f2787c7731e1d3dbe2d782451edb10047b5c32f00293da60cc82b29ecf109c1494f2386e6013a3c9c75d0f263c8a7b2c38707d211aa7b1c6531cf20b5473d82451e2d3d8617286530a8239fa7afc6ab008139e6329852f037606f473c47058f4e1c127aec7930f7e1cda3acc7590e131dac3844f5b87c2103a7acc653060a1a223cac7950a253d5e2b086829eab03146664f538c021a0a7a7c6531e9e119a7a8c65301ce11a4233852f1e9f170c16b469d8d3a1ef2784c649070214e478446a38d461eec32e4f4d836e14c27a5cf150a613d2619a83ac8eb719243b9875b1e1d3d162a88f449e8f06c41718f45810607923adc75b0ce21a8c2c887bb0cb53d0e3e5875a9e1f192422d84590a123c3a33bc6470ced3d063b784929e7f17743354f3d8ab219da79dc5610d113ce62f786748ee719143e487cd0d461a743dd875d1e711a7e34f87729e73116c22c85030b2a196a79bc08b18953cd66a7848d1cb13cce1f5801498f7031417c815318f510d63048292885f10d42da842e9e63156c32385ef05f619ca797c6470cb61ba4796c6470bd6154c33944c189321302795c3050d093ca618386849e4f06440c584b09e4b1274250816c9e47115c2cf85128f231a8c3c885129e43144c3dd87cb0f213a1624d85af04823a14763819109611d8e34f87629e3f14e42398f1d8c8e3c6c32d8ea58f761a8c3ad87c91d493c6e1c185590c8e16442ca86711e26115a78cc7bf0eb93c5e1c6838b00293c561c4838500293c4e758875c9e2301ac19080149dff3bfc3e74f0f8b3619c2786c49f09420052785c5ed0ce11cce3cd87329e131f3434e875d0f921a8c3dd84730cb6165422b4f078c8e19ca782c49b0bb6151c2584f03836e0862780c08303c51ba677887c88d431a8437446e5897e1b9477fc7af0f093a1e74385129dfb020c0f34efb847a0ae277cc1a9047a0b02338c6470ce13bde2ee86669deb1d6c3e5872e9de71d6c778c7cb0f751b9e3cd86e69ddf1b9c3cd87d09ddb05ac2b3816e9dd70a9c02087070d571e643554ee986320d22773c18b0252051a772c27505553b8e3dc86cc9dc3032430480ca9ceb181c73a4edf893a131c2984edd8252051276cc02d1db13b6e0c6818b03c13b6618e83469ce739cc1a6836706d20eb276bc653036214c276ac02b031e013a769c3090ad20c32768c4630a613b3e0d685511d9b0e1c2984ecb8f721baa764c02d06da013a763c18b005604a40b74ec5805606340b8470f8e1e1efc3634ec38c8a3b0422d82bb0eb6165c35187bb0cc53b06322870d0e2a1a8c34f87bb0ec6116422d85950a06198a75fc2f30116045275ec64d0a8e176c3344ebb8c8e17bc17e86789d730ddc0274eb789fe14142d282b91d6b1e843d787109d671f2c3864eb18d3a1f32757c3c906fe0e8273bce7708d93ab632382f50ab606a433b8e9b05793a4e24b85d30a6e3a4a755c49b095d3aa630485c49d4f19441c3846a9d4b191c2ac83830ce2166c22b4ea386e218da750c0e105813a7e24d833509693a762e8853b05c2197274bc6471d393a463238e970d461eec748870f0d3a1f3474ec6750cee164427e865c9d230aec2cb8e909d371f3474cc7bf0e1d3a5e323870d0f920aec2ce86749d2b08e415c4e93827612aa748c2bd0a0a1972747c6470eb61d74351869d0f761f3432d84fd0ce13a360d882d29d1703840d484590b460b02744c24106213a1e3df87929d0b0904122816e9d07192407082bc9d031f2c3e44e7f8bba19b273ec69f0fa539ee23585c305a939e62358e7787e2005273ac49d0ace05a42684e73863a0d3a738c6030d1539be1bf833f077d) (q (ReplayFast.packedGroup 6 0x192c15d42bf8c960afa32dc6450cb5198e32286628cc31914330445b8c92116a22fc64908bd115e324845688b3192422c445d8c921172254c497095112ae24b84aa9fb300b47ec4fd7804e3f5a7e4c49f1f913b2e3278eca8f27193c3c94f79804e3de23c2c49d0f093d1e2a88f4683af19340eb4fa5805a3e92746c6531d193eae0d68faa9e77193c79d4f578c9e3d5a7acc5691eb13d4e3278f529dc300a47704eed80563bb279fc64d1e7d3c9e24d8f269dd300b47744edd83163b720b5c02b02d505b6015816c82df00ac0b74173805605ca1a5c02d06950d3e016834e869300b41a44347805a0d1a1a6c02d06991a1e32786868d0b193c34246898c9e1a22341c64f0d051a2e327868a9ce3193c7384171805605c2234c65108d1119e328846685af194c16b446d8ca211b2232c65108c911ae328846a9d631944758466b8c9a19aa09ac4a102690c8e24f8322812f009c04b44d1893a1342065c0290195033601480cc812b009c04a4091804e0242049c0270125032601480c88963126c25844b3893612ca267c49d099d133624e84cc8997127426542cf8ca60b3a168c65305a10b4e32982d285ab194c16a4e9d8c8a3a7225ac49b096919b6326866c8cd3193433446678c9a199a7eec0271fb93f4e3228fd2942719145094f658ca23d923bec53f0ef93dd63288f749e4b00ac7924f5d9eba144a5cdc1c703862e6a34bc697000d3f8604880651fbf019c298431f8696127c18f85c49cfb0fbc00a406d8a52149c0368f0c8e7b154c25f46798c8e15641e186791cfa1cf27eec0b51fad3f6e0d680b50172085c76381e29fb30c741a44fd780ce024a7eac0270056085a5adc49d02d22d6a7e9c6490c9626427e8c55b01163aec77781fe9f9f175c27686369f9b14dc09d81ca942719243238a129d470dfc1e483c2895f175c75184ae9f9717ec2ec844b0c751906225842e8c7f18fc2d386409f930dac1b883229f8f0aac31c4fc58bb20fa42e24fc38552013a7e0c9e7067e270a7ddc5fd09f20aa431c4fb1808a002c0a34faf805200ac1494f7f99b231bc0868bfc9e3b176422786368d47191435145f38932155c2f98f1c9de314cc2e781a905ea3bc23decf7f0f793c760a984be9de3156c3e4c6450f913b962e785330cbb191432e4ee3893a2d6a765c5f70f253ad62fb8f2a8dc31e6c3704e95867e2d126bec1531af9197e322865e96d306a474a4b5b89d217e43c24b4d89d2157c2c34b3186061e4a592c1891dd51f2632e8ef10f911c363868dfe8e771e6c39d470d894a37d2351c6a30e192c5612385c495df192c0d482ed05712b16292858a95770d8441946e59d6a16920fec5570be6054c37281fc950f04ec5614a3f82ee2baa419cb2500812096100820505ad20560208b2500ed1e4e2b086848f0b157c266477d89361df239cc7850f5e1ce23bec5d709da12ba3a1c79b0ef91aa617e89428b77154c25e45b98f4e1aa4020435d8e8601020ebcfbb0b7213e4290835d0b16075c3c985bb15ba2aec40a804e903f1dec3d787c0902b02cc1168a670c9e194c085830f16611d4e3a986c18f6e1b022ddc533004e00b440a8635103e20942dd479f8f7e1e7c2d2482596b62d341dc8a668b7716ec014802d0b6210cc43d8b69080e2d3240fc029150d205601580290ca2193c2de85b1051e2054543881f04c22c5240fc02b15dd205640f881d104a2084296c4711e390d762dc84f91f7616047d7835d0a5a013a359c83305ba2052321c643117a0b74459464385be0b8448b452d96d22bfc2dd85b10a5a14840148027005600b45438a6715de085c5a6843303e2101c3fe435d9f76075c2dc87931f5e160427484d30c16010c04c80b9017a02d41ae44a78d663b2c112435d8b9e14cc24b864315fe2da455d8a3f14ce035c00b8053003e2b1432d87c30f361df425484a702fe07141ae804100e22c9658c86a6958b2da406b85bb0b5212242008ee9169a0d5c22387558eaa1e9c367c6cf0241225e328864f112d22b6239847110e11e4e3c98fb0906b088c15387058e0a1bb2411cee30d651e4e2908ac50b1616e427c8fbb0a5a1e4c1758823009e02d410c864f0ca625ec4f782f5120d208e175864f0b7a16c43298029005622b441a829305e2208a48ac239047a245237fc7af0dfd1e4e2dc84f91f762c947728521158a162c2dc84e903ae194432786430ca60f6c4f789cf12f623644f389d9136a26942a985eb034a14dc1c1846f0f2619e2772c5b90c6a1484562858b09d213e40eb84a31f7614b459280b91dca078a7dfc5d30f431ebc3d085a49dcb194432785bb0b62051c009800b16620d247728433112d3ef612986f58f7e1bd27dcc7a70ea91af63db86bc958b16e40eb8fbb15892df64bd82f112b52b1627c8ac5164b218c0274ac58946194c118814b12f6194c17488d9125e0b6c09d8ac496331ee43594add8176013a2dccfbb0b7216c429085a90b0e161431c8199017e2b740278ed5005a133458c88aa95bb02fc2d485b115ba18e258ccb7d15de12e45a64add8a4216e42d88ed5099a0664027802d0ca620ac42c8b1904521f8c16f82e915b92c6632788690bd6154c329882b0c861fe417a81a910120b7411c82b90e2e1c6c3ea867883af3eec2dc85b10a42194c2d481d71f7213b42c385850c72066405f804f1daa00b426688631056) (ReplayFast.packedGroup 6 0x2d8a271c6a70ed6138a87cce7d08613ade1b38eb6827b049409e50f783aa051287ac205016608ca387c2f303523afc38782bca1e717bc852471b8e361bb2878c53b0cc108ee32982411d5104e611d813904b1437e12090dea1df02c404a50ed8ab63c1a5fbc10d17ed43ae37b8254a1d3090414650e78e6a1cba872c305036e3cac2db82d6a1c7172432f50e184820c0c16850df860243760db82d6a1b33d7c86c47538ea6111286dc5e30ce943663ab8444a1af14e433050d58b36142422b50d3846e099a868c1b105c60b3a867c7d30f8a433633b867509fa164432d4e8383523a0a865c2410b8943063b287631f161f4c86050c98276174c25450c785fa1e2a862c5110581430e17f8674a1830bdc33b86750a16167416050bf85fe42ea85ec2dd0f4942ee2ad86768f5b180c2b487aca1730bcc0d487bea16f06b40f250b5835a0862859c1ad0a6142c608c81ff01560d540bc8225019e4062857c0e1057d42b609d8252a15715a4182868aa1530e0c2ae83c4858f0b1c2e250a787023e02852c65b0dd219d2267c5d7099d428e2868456a137174429d909aa143017400a509f8a76196a0fec08b03f93aee2ac8ebaa02314e4808509d9dfe17ca84dc2e10cc52b5e1ea8ad7088942663b986749df3157477c5097a006406c207509581c20b042888f80a127087c84750918ba2197a847c08b0aba07ea652c101020a3292846c4ff0cb5422e35687ba8d7f16e435f508981161574751508784c21852842c5c91ff9420e29781e4a10303142fa8f5aa0ff0e0c045855d078541f611e82baa0f7063c0b8507981ce0c3283bc04b024541d6779845aa0e70cbc20047058e0a089280fc2e3203d07760ee8530a0c7156479e83c920c63a8a838c0e71ec541be1c39056a0db039c753506b834a08e415f50698a9e419e173866ca0cb06c416750638216124a830c35d07a9417e29985cf0cb541760328096a0b706ec0de8f32a0b30e1c23244cf8bf2133a7fbc4e71fed1a0e2ff85650d05415e2a8808307653a3e74784570a06142432d86e90ce141563b7876d0d3a3a04829c65b208b13f43384f279d02115c2848670899f139c26584cf0a2a159c793904502d54146269904f88721842826c3e90801412e374865ca09304b40a15047816a0862822c129096140ee11c82dd2075410e18c8346a083403c7fb903f86f2114281ec4751ffa0f247f0cfe10f8940ee32e8f87057540e61f38400a06f0404656408f8372023c10c4d419a8e35041dc8c02a06b1c7c1945033832205aa818c7c50cb540be78c8456a05b0c9c38c80408eeb1dd43d4502b9a9a35042038c74895f13cc25750298f3e1f32813c063012140962ec844f0c75408e34e87aaa043172c26a8612a03f06c416a501d83320aaa80dc74d0ebd406637786a69c5f06dc1674d4ba022116a661cd4b19860424717501784720aea80ac063012d3fde2a48ff6a0271a9c3778222a0233bcc331500f87d2403619a84008d83031c360869aa017177c7554f498a923d22804c0631ef1401e0318092a00b17dc341500388de0e043cd50018ad23d4a7ffc46f1fa11a262b486889ffb11d47fdc5390cb53fe62a485df1fef0cd47554ff59f023fce779865e8f730f243dc4ff18a8e3e527f7c5c91fdb14e42398fdb1fd73bcc32d4fe9816a02527f3c73b0ec13f8634f848e9fb70f842398fd18702115a7e2cc0302122f927d6c1851dd53e9e0c9814a9f470e0c22b4f838702116a7bbc6a70dde0892797c53908ea3cba7b8c5330cc53ce621e86109e5306a41604efd8166025277cc1a10f1d36766ce84b91c953ade18c834a9d4313543084815802e2052745c6511f453a160db8f769cf7192c7d34e7785e63a2a739c0271fc139be1138fda96e7194473b45018a023ada5b4c2f91fa112be24d84ae83fb12640fe4b3181562dca56ec5f11ee120960168e728f97194c73d47bf8c963a823dcc5551cdd1cf624c873c8f6f19447e247af8c9e2cc23d6c64f1e511e9e32988248f4b192c5b445bb893216ea3d1c19915b91e763258fac8f3719247c1479980563a123cbc5511df91e561768ef88f17191c79c478186ea0f7215ec64b057912f624c84bc827f006409f413d803204f2194c01b06510c9e00d83268657006c1954075802e01d2038c01700e101ce00b807280ef005c03b40c78042031a046c01f0119055e011815682b3008c0ac4155804605520aec02302b90cb600d832c82b7008c0ad4341804a0d0233ac6470ce912fe24c84be8ef31efc3bc46ad8f961ab23bac7cb0f011d263e587488d8b1f2c36247238f321c8a35bc7990d6d1d163cc878a8e571e643a240078f4e001a390c7a70e411b663d386d88e371e9c39547038e361c0a37dc71b0df51b2e38d86ca8ea31dd43a846c98eea1b223c7c79b0f291dee3d787ac8def1ebc37b47278f5e1dea38cc7190e4d1e3638c878e8e8f1c643a3472d8e321cb23b5c76b0f191bbe3b586ee8db71dac36d46d78ed61b5a34cc7b90d311c7e3dc871e8d2f1edc34b45a58f4a1692357c7a30b491ab63ce85a48a271e5c28940418d5e0102353c6ad00811a9635380408d371a9402040078d36001a34cc699000d1c5e38b871b0faa3c1a7f2c2f701c20aec2d18647057a14442ce850b1e0e3f8e3e6875d8f7e1d7422f4f3d8c8e3cf215cc64b05710b0632582c08577))) (q (q (ReplayFast.packedGroup 6 0x46440a3434786da0d1a8ebc0a7072a01ca8eac05500e5474e1f4846aa3a302c409151cf816e048a8e6c2792397063c15551c98162024a8e3c4ed0a7e161a8e1d1b92385471613e82850b893b2e3488ecaa3871b3409051c187260c9a13bc27704da17128dfc1971d9146e658c871f237146f61f48466a3770dd422851b987360c9c0028072a247009489151b78012013a8dac39b00e546160128315205928560ce84fa941327e450484731429017e02f80610a6122a60c591848daf15144544207864e1c7c39442018402081c298413d80ea1b5c09e51b386da13147ec46a78836032a151c6a70e120a8a36dc02306b212e435386db02b146c621080caa0ef41dc22851af87ba46b62a183b4a0870d9c8214eb9817e3ae28d5c407150946860318f0c96bf14a48d0481796be205a2d0c029005616828d1c6a912fa0bbc4ae46a985ee1aa252bc09d14ad46860f391a503c9419e2a785ab20cd466e8d08b3b06b62d5a51fd1a3147e2b4a057c0af233546a605191a780aa01c28d2c49b0942442a8d1c18302fa2af28d0c36306be2cd28cfc0a3015628ca8cec023003e29228cdc05d012146668cc8afd02f22baa8ccc18702fa2b6238cc36b0e312d7e5a9848d16bd465e02482b2a32b01341595193893612843a946f39d661bca8c7c4a515514626012802114f1461e0548f76a04b16cc2df849d093e0d242194b1396f62d9c3078b1296bb4094246848b16b940965a88489169d3a5624d84a1032e051a5a2c3e108b122a6118858a8ed71dac3534719893a127c20b834a865b0dbc19b404180821c641964817893a27542d985bf085a26ec74a89ac8fe33b9c10a478d81720f723acc5b30b7e1274014802d114610dc4458e9510fd1d4e0ca81468e8b2d145af840715011cb611485868e17067415546ab85ce188e2ed866c89bf039400a44c985560acc12d860b0ea6031a18fc021063e2f92259c6ab088510ae153875908890c7e0128023187e303c18f84c5098e132421584b30c6e18e420e86228967298c5338023181e009461f831f099210ac26287f109be31248c5827f02c20fe475584b30a96461226fc7f10946008c607872d183e009461f831f098a314425b8031006a00cc30784df0f1a1d1438587572312033412d82a68fe3008c607872d183e298c5338025187e0c7c264842b098a31447738c07204a31248c3860f102e22a4126813b184e1fc41fb82e30b8a09fc8c6c131048d40960118c0f14c6299c0128c3f063e1324215918b04fe0fd42e2442b804a30fc0118c0f063e131462885d90bbe1cb47738c1f231e301a18fc023181e009461f802914ce298c064828704fe09e460f831f083a10ac7e58c490bbe3b9c8128c07231a314218fcc1f0046303c0128c3f063e17642ef8ee7180e4094628918fa31a0ff462450258322463a18fc025187e3adc60f8023181e299c18f804d06d60db48128c49230e3b9c8c291918a963aaa8c3cc51186e301c2599186a31f0db427d518d8bbe17648c383ff186d462e20e80cca313009461f8031006a100c20e84451891461e30784a511511c8e39187568857108c21585c4a30b04a40a14d7383f235ca206c3e10819460e12281bb059d40ce26890330995460625a81971d5545fe2a881e6a2fb187431485c4a2f7150c1ed80b7076545e61c3846896e714bc0dd81bd16e545de1f0845ea2eb06540a550118abe13a42c2458f8bda0f842c74fdb9fb611cc8085173a09619c28b7c3e122dd163e2388e8e8b1b163c28a858c95bb126456e4bf582262fd28b8c5c308c239e416b516f88e23bce32d8ef31f45408e2f38471087a196c81186108d5b08dc2fa86aca2db180c865516b88f61a2a8b4c3690699459e1f6842c8d9f16e436751658bfa432a8b1c37f077d432e32990ca9d3f1f3c3bd86108eeb177c74f46eb814a08840388b190dd512f6308877509794586783850b0571457e12082cea2bb065c0a5515b86e60cda8acc4711f46455e3b187c50cc145560d282b8a2a70cd43be515189a63fe28a7c12902d51de63bc87aaa29b3a04783514b8a920eb41da8eab017213d4279804ea29316d431e51478ba20b7432e514581ce3d92736c4b91cd9450e073914187da3a9a89fc4f9009d18ae315861f0b89188e31a8623099a09e4066513d836a05941dbc56704290ec628a852307610ebe1db851b075d44ee12281bb05a944e600080728e5b063c13c82ae8dbb1cb436e469b802e029c34d51378a3a14bc1d95135807e00ec01c87558eaa110a899c36d098a0d22898c025004232da897c5650d1544b6193912b8e321aea733c04d055536766ce8e66a2530db41a65127870e3ac2892c5150a460eca859c5512165448e1ac85b8a243181c2b3816909990eae28d852f03c10e961d283ab0a610a46015804f02be0322144c2910b6e0a221fcc3f307f21712882c0af2209447e1d483dca23b07040a1511b825a051a88cc41d0195445e13d82710b891b5e36b86b8a22b12b40a3511393b6269c23a89eea223017405780928ce73a0475986728b4317042d9828e8b3316642d0910f9e0e443674d82b8a217064c0a3509988e24262884c6530c9a441e321892f11b20b6c4bd510580ba0212881c3ed0861440646b82df12f110362f3843d081943fe27e8f068b3b167415c50fd86c22d5a830c17720c143ee5a08ae50972) (ReplayFast.packedGroup 6 0x11ac06d86e50ce949860a987110dfe0992851c7c10f761e847a190a28e9f49843a75317a22248841d953038a7e4c0a1bbc37707b94a5e23d92968dcb3a6c160450d8a22143437287bea62b0a646ee50ff8c8a1e7c3d087cd0f8243fa940c2ef047a0384940531384720962988c239034a04ec15f86f304b14c3e17b9154a21f0bd42ad81a9221d4c361f6823aa61715644d653099d661dda983c0e10c9642e49408711250e117a982d16b0a4647d2981c4e50b0d4a8e1c192a2a60314940f252ff8a7e3aaa97ec54503c54bee2e192e7071611b287fd0ff0cb5495e92a925708c94be6072838d08d94bde0b19268a5eb156433852f38a8a0792945c49925154bc626a90c88983154c260523185ba48c2845c2392116451a741c0e11d823a0a977c2f324813a0e1798e82a5db0904975c0e7203d4ba623d927aa5cf090c00a52e5a222085a971c54b035a158c114858b0b0e0794277878ca5c3385470e860f1bad4b7e2ed84b09da718042e246878d0e3b4c7a952dd8a821a3c33352db8ac21a2a96cc56922d718048b552d78a8219b2860c0e121821162287c6470a1d4b563038784a2c3039c86f514da29a1eea767c6510ac63b3a2d2cf131f45166638885988a1f143c2d287a11f1616663e791608a1f143c2cc52d387b63b52918d2310f494b462b18f4ca497158c92552cf8c9e15a47a652cd870e47d2343c60108f61a1a965c0e71cf13d4e23d8f52a59313942c452c7985a329c0838d30a58b08a40d68f44a5873d3c81952c1836248d2717c3051c5d4afe2b284caa57b18042164d298c1e34a295dc1ad216a49a488892b98252078a95bc38707654ad624c855507061e3a959c4e522414ac62b18310a55f1a5c35852ad801e496e121925b02c604ac2919268a557134c14a863ca29316b48a452a98bf2132a953c5af0b6e18f2952c10d1895056636c8158a54715743c752a189a6448294fc02b005a134294ec52f03c54a6e026816ca5330b8c83852978c02459a94ac6b523514a4e121925a962b004c58a52918f0e2b72947c4990aaa1e3a946c3ed0b894a2e2aa8790a513144415e4bad975a0e4c5d552878a1a1e82942c14d052a0a2a941c5650bfe1332940c64b0ebe1d943d08f8b0a1e0b0293fc51b0a5e079a93ed11101fd49ee2b483071ce12ebe6f28395175d3b362a18ecca4f318143c252778116306a18dc31b071d49d664f8107184948de68c9237192949ce0808c8ca4e30c14937c1b705a5437618290dca4db17e42664c23984634940838c9ca3f30c048fc526b89a604dc2584f4f805a0d1400a43b782d20eda234cf4f0a5e11a2934c2151ef20872933c0c9086d49960088092a4c7058c10b5181896a46040a152618f0e1302817cf0b07c240bc3e6525f8a8a162a92ec6e70e01496e0da8163026912a629985cf0951496692a84df08d2495e1c68014a4ab0fc41c58464a4a70e1c0418551076941d61c0847320ea417a928c65d1f0e3e22927c545036207822f9c4d50be549362b181ad0452151410a8ee703c148be3dd850b245d492e0d685450a6139ee07086770cea142c284859b1cf5492673a83472241491e32e86e9218d491674e86e9217d490e073824105a9442e2a8917f221607926a5c38108e6352a825d04b1e0d49068a38f872179455611c82db22a948a614c85e90c2544fe12092288857036421544f789ee44fa8a5c5d722953dbe2e18f6ea30b0d4c8c2413d82ee04f236dc17d0db539de3258e76a43f0d9490f415b82fa056a8dcc0a3237116662838598a083177c820523b847a48ea91cc5652471111e1b28446a043179481051dd832e477288ac1972229476e0ce91da8d57151c3554b5f8a2e2d7a56ec55515b943de0c990f69fef175c7fb500f8bbe403a39ec5eb0e7916ee2f585ba8f2b192c3ca47af8c061eba8a7c18b229d0c7e00f831ea25f17fc897523f8a9a39fa91ec3691fb1075e28c81d69dd30d9c774523b834a0bc415c52398bfe40ca91bc107183548d6181915e9ddf3bbc8475233845242da918cf8b0f8e197a905c5f7241548be75982b8a45b13f4282910e9ecf39d40b48f66a45706640274723890e1c8a914c301203e08ca913c54d0cd947761b991dca2570fdc1ff85c48653008406985b8827f05f42528125027d00fe2eb84b0807300fc01c807722560ca2912c1b9041e3f7a911c02b002a059c0645221816a401a90fc189243b03642dc521b8a8a1622223c0d90c1e111a90cc01b0e4216e400183269047208c0904eb983363ae290bc06b00d214c290ac5df23d5484e05a83dca423150c298520f8a720e04239839c8e470d6c1c98723064d48363008792a4171a447ab520981c63c32903c201016639ca902c37f0739480e1b48348a40315047ca421b80961142109c21b0a4a084a311c5470c4547fe3ea8676a3fb11a423583ed090947ee3e18743095547e61208e2ea3ef02c480351f587da11ec2324c2b81160bfc6154c47988e39541dc8e48a3e7157c26551f1884e032a8f7c275019147b658c91d4a3d714fc25851e9872e479602991e48eeb15243ba415b83f2056a8f3c0490245479604d807282ab04940aa51e380360d6c7af51e186d6013a8ebc67f0905056e25c815aa25b0e5489691d6a3bf0f6c19b41e9816a024a0efc1df0a3a07a28eec4ad09f51c8e3918442a3b718d415751d98286)) (q (ReplayFast.packedGroup 6 0x3c24863536ba3f2256a9b4c6e90ced4d9e17982bca6cb0bd433b536383423a1a2cec6770cea142c2ce536183524a8a933c7d1217d1c363868d5c8e9f16b42d3926688271d3c209535f85b20b529aec7c320bd3bee2f78efa9cef3d0c7598e76a50b1f043bd87c30f0e17942e385af0b4e12fc9428612a6b7158c36f53598aea14c29abc5430ea54d5617b8974a6a702c404853518bb218ea257c5d7095d1dae276858c895f15842fb84ae89c31dac270534f821631329a3c36b06954d162fd863ca67346f475880f324514c962a6923f01fa0ed2978c32f24a54b7e8098185030e184a7f5c53908de166c2c88feb1ffd471e2378f8f9e12433c33a87630b363ffa257c53f09da471c25785851f1e18e27dbc5451f6d4b4621e8e62a0631dcc78790990cee1d8c2c884fd20614b2e03180e8a59306243674667989e041c66645418a821a4c33352798bc619c2930c4d309b1444e2ef84b0a19311c482f4fe58266091a7c4c3e7089610c2577c5950cb50f1639d83c48ccf175433341cb95de27bc0e58f6112f9132696584c895df182c12d82ad268e2bbc32a860b0d2a444c6f84aef95de236c2e49347126208dc1708e9d0f821bdc129813702761dd44f14e6f890639aa577c1cb12fa21a412d891b05c606c47a2879703264b1488d84f0923715440d882e30f2e020c19a81411e2a0ed23d2d09b05c204ec48d87c089e30c4486844ef87c23e8a26dc4a9103e417a0e5c2550396136c48482ed04aa172411e85e91d9a24c457792410e2214cc28085390ef6278c1ef904f134d136e0e58255047a17a44f789090bba0b9c17692d7268e24c416c87a51fca498438889e90dee139478281372649072e12a81cb0b923b3426d82290a8a09540e588690caa158c305825b1f12278c34a858b0b0e43fc27884ef1cde013a7c4c2551262072c76693470b9208f48758ee489b7236c29d81a524a1072e0f58255047a17a44f785dd05ce276c96b88db268e24c416c81a50b9a136c0e589e3138a10f430a87b10f561e1c37a8253026e3c1426984e513d22b744db4ecd85ba24c273dc2f71cf51ed629b92f08ea7194c96846df8ca23b322a7c53f259113062f584c089b314dc86444d7825a1d4a264c2e501ce0b542d793390f95095e06984c8839709542a789ef0bba07ac12a85e925ae0b649a39345034a4d440e586130f563a647c441cb8a7a069412a8541268e177496b82d905ce17a411e84d3269e219c432893113c64b7c09b88a904ae094c93c86df0df627a40e581cd0f6a135c26c80a52026110430a5351834a09549a381eb0bd208f49a784db90ce219426d8930a69f09544ed534584aa0b9c46d4fbd870211bc1d046f98a86161a2a7cfbd04aa4d144d342e785ce153c73f44db8a6e04ec12986f90df61d0c37087b521923f340e6861509ba136c052844120254d1612a89ef04aa4d44810893105de3f92810c4e51ff13ef69a28255269e27bc12a85e9047a4d1c9a8902126a624c41f38fbca6a709549a3893113c61de446d535185ce4b12810c25513d13ef63ba904f026e3ef43d547798a6e1354864877920414d3e4f782d9247d4d3639d9088a4c308f49308aeea69708a495d53499f221c529a3c29912614d1612a89a6a57f17fc95f4fe584aa278c7f288daa6871b8c0ff5341825e05ca99fcf190f354cf617782c09fb33f648fa533b8792481299cc51b0cd94cc63b7848e9ebb0dfc7ae5327829a09aa98ac29911dd2bbe11e8aeea49b06a415c52298a3639fa828c36509650ad6114921a84ab3e5c15a82550dcb150473f42b5856a4c549938643262a1b942f482f10b92414499382dd125214cc99889268dcb4c54828932705ba17a43e882550cde0ad412d8929124a125c29983e90dca23bc186924ca0a34c9c16e85c90f9e1dec17885e90a9620248289229123e1dd419a8083209e05041da83891e6541462f4932705ba17243e7877b267241443e6869d124a403c48f8ffd124d4ce62ef854b09623aac404892502820cc41f484df1e2e11aa99bc319066d431674c8f19218946462ef91908e5b15142b1872ca62b0bc415a9314a66b158c2c353158c1619bc34a825b061a182c12d82ad262a24ba999c5951ffd458e1e4916284af1bdc12b52c98abe4b2246ec47108ea2372827c5df1ff20cd4269904f08014cc623890a4a65f008c010826aa18b431422f511582524452992c5cd04a548a629c847321491b960d4922906fa1b92914c64b0ab606a43c74fe58b9608f414c813b22aa0b6c48d87108b4b173491445998b4a4c8a12ac2d9264a4c9c49782d905e208f42f485990dee0a642e682549cf73f9474d8e7aa65b06b42b18229042914267c587d50e2a1d8c1f08f070a12117a995c4310c0a3ba2994c563042d4c9e2f485c91df54c9699385cd26494c9e16c82f1047a17a42cc86f7264a0a6412a5325a64a0b9c459532585b248ee91d8f8b0faa3e5a991c5591e0d24362ad890c9df708f4178922d0cba3bec8255321835a085a486c55912194c7e03d838907654c760458c2ea153022c85450d38532434a34dc6970d35412e916904a9df71eec2858eb31df5132e2af860509ca132a981c5450b0d453615c8f870cc543fe2af930289ff43fc27f8507229a196a98dc0db0f294c66291821692371bdc12948c391863a7448d50eba1d61f02372c2f1047a) (ReplayFast.packedGroup 6 0xf4e1e98ab10e8228ba472c2df0cc51d0604383c70d750f4e04383c706aa28bc3a083d30d7703dc35d48b7923224f416f88b68d77149c24d8517093e0ecc19b8047278d0f4e54480f101420f1c293849b0a2e127c1d98a21066e014c1cb807306e21aec5578747090e0f4a3a0c527078e16fc28b84a1093e036c2358aa90e8211d423889f110fa4c7c00a47419552121c2df852701b611ac1e3849b0a2e12842d5874113fe2804833866d11ca24ec0a4813b153a2b3407d93e88e832aa424385bf0a4e036c2358355014211bc1ea805b01b6021c05087411632044403980e1158e261c5168a3923ae28f24c3c5290b8203ec9e182d5130d2b1e9f88aaf1566106c23f4aa9810e2aa424f849b07220cdc0238ac727764f1c5524ac78b7e149c06d846b0a52170428b85ab05b20b543368ac7130e03845004ac788e6260416e893a955316fc29380db08d60d5429485c115520b6416a896d01c226aa554c0a100b60f4c3a08b1900e62aa455291cf14552aa607e80f9144129de24e8ee88753126c24f836f07510d2e1b5834a93ef27dc070897e945f28bc9df4a51805200b42194a2fa76a2ce420d8a77281628bc0158adf008a011c9da8b39166e1c6459985270b7e145c24e85ab01d603e4235866d151e112c25c87c9167528be9da8b370a2e16ac9de84491e1a4e245288aa901ee03e49e38a2f16be2c5c3369213158e2cd4471c8e311ba237a528d3b51672106c5288a76a76b032c53b93b51eea03aca05ca5115514ed623f8b38951f22644518471115529460808107151e294457ac02723412b1e0e481c7158e4ed457a5409831a080c792540780aa02940385405840a409aa01c39700ed500604c8092a407127424f9202a7ff081477e53fd81d600a403653fb939204ec46753f996222b4c1268b22a767147c29493ef27664f02525c09d0152292a9f8d3f10202040c52053f7804e00ac10e53f5838a1baa9f9c26314e54fc6535810d14894fbe24e84a1032205ba537ca6f150a12e453c53c9a7922aaa87ed0fd06ca0d8c5a750fda1fa2d8a9f6c35906ae2d8a9e4ca9f09722ada576caed16f547ee29985cf23f6417a5a5cb33094a2b22576caed09722d2a59ecb7b167a129456a5309839627b24aec5290b824f22176c97d05da257226cc4d9261245529f4c37127d14fae1bc819b0f914ed624d84a127692cd6517839716694fa6293849b0a2e127c1d98336a7cf2a840e18aa4a7cb27bc9f1cecd12f94f8624d849d033a0dcc27d53df817a162a9eeca211542071454e4a4394d2290c0838a88a7b706440b653d986f21f229ebc04b00921f22579cac315e6071451553d595f62b3c0e28a36a7a72bc456081c514514f460c08185157d4f3e1c1845a87530ea419b422d845a013a1a5c49d093e10741a553cd957a129456f53cb8a7211d43304a8785c22a1a8efc49b093e0dbc8ef8fc2a793482416a518fa31e2a729e3c0f701d601b29e2c5290a2e078c114830ea713149c28b9388a77b128424f93bca787145c2d580fb0cd94f060c88f24a77f16fc2d58400a77b137c7ba53bb81e603f403653b98b661704102820305154ede24d84a103a64ed60c98144a7670a0410c53b1959e129459b4265846e099277fc49b1dfd4cd61169334a75f0e041c189969dff0f9c2ef823a89833dec77f84c0a75b3544731848d1cb54eae009816706914e761f3939c9caf122c2448e569d53112c31b4adda5ce3aa239cc7b90e722b729d0c5a70b5a4e82726ce5918960ee4726505987da41629d4c60107da4e829d3c0472416114430083e727414e961e4933188e24a7c99853a39ef625da94fcf190d3a49e67ff8ea18b2a4e422f2c5e51d41350e2ac92788acb15942ff929e9a7b041c69e83b91a854aa627492a8a6c714ec9b153a1805200b421b539f8c12090c2e2539d8bb208ea9cdc5fd0f6d4e662038ccca3c300b48f0539781ce3a3292ecf7324ba07fa41ac18510694a2609d82589d874a2476145138ab6144a9cacf432727167c7d1539188e63fea783c103185d14261f08509218a0b043e6850b1e0d453611c85d122994e3e2f68f06a71b165c32e538b9eea1944233846b07160e3424292e70c0617129c4c07b07693c8624b85331e423b92351c6a3057d4d9e25587270f823b92886c1a926cd1f2624e849b09f514d63a184d88a271f2428985972219144e78385910f91134624b853506fe144a1a3c4d1099a0c741a35387833a0aba9c2c24503760b5a9c1c38526ad4e066108d1f020e326a9bfcca1020e309a9becc17020e322a9bdc5eb22e51d6e2a9875a972f04ec5cb537987c217b47474d7d85f235f2946c651251948be17b8f06a45b48b4825922f0cb9072e0e5895ca6ef2fec0898c6ca6eb022c4834edb9db605c29b7cc1f1932041c68e528589aa1554942445981c242bc2d18458a6bb0f84070845e9e0315447804f878f1e4d723cec2df0f3a3e1c7724f5d892e14d47ae8ea29d7f0bcc07083830d8e3afc389876126dd3afe08e808b0aba0e0c17981a90c961b9c39d9233211e07fc83f81790796461a363c0e107063afc3638f191d324dbe22f85a31e5112f62f3833f0aaa12f279cc5e71e7148ce24b936e85471514919411f823a047c15153738b0a161c05f83dc85f70bd417d8942a6e30bd447d44bd89aa12f2793cf431e4d4dbe29b8ef8a6db)))) (q (q (ReplayFast.packedGroup 6 0x296450d8a4d233a0d9400b860f1649023e517815506de127c25088b70052005424d833707220ea4029849d010e4eec5af80c90292032c201808f0d763ba449d46bb8db6027400f88e723ca1ad42dc80d7088a47bc0858b2c811f00a428f8175147e1aec0278281017e023a473c6db147628d451b8a2301ae12244a048b7945e05541b7849b093e0cdc1d48529094222dc04388e702923ec49dd910a91cf014c04e849d145e0dbc8128eb7127624cc8c483a90db6239c51d8a35146e28745188a230912101c4a0c1830965239e51783a90db6014c04e849b093e0dbc19b83910a3e127425091e50d6a16e40ba8a3f0d7600ac0b78015009e02fc047810727a209cc53948b7893a28bc0aa836f204a3adc1d48053093612844738af501e622dc48ccb5f0291239e0298a2f07520dbc24e90251d6e24ec473849b123222dc7d8806c9233014c0518017093a28bc1b790251d6e462424d849f066e0e441d484a1004e02d400a804f00a205d448c48e79436287457a88e6927b02a40518a26923324cc48c493ba7da2d041b28b489267035c0678a7c92331a9458c8073143a239e0808a1e916f1b6c8c48a5f14b229745238a1b1482294c1b280d70912060c0518817880e12ca0aac05316ba214428b81550a3e1614517815706ce4ef48ca869100a6120c40b4757804a008c57047458c8627623a0c0e120e9167617b859c82b7147c28b858482ab28bc36c844700a62d742d985ab0c7a05540ad8b1313ad1b66026804502ad111e24d84a1028d055602986b1088a43f45ae8a2f02aa297c5268a47031200643678025003a294c1b3815682ab014c358844521fa2d7400f86d90e82055454a8a9b1516062400c8f5f0eae111a0aad0fd00a611143588b5d0db21d040aa801f01e603c49fc86db25911d0600f8b0716162c445468ac1030603c400c86a514522c648f4444581ae03545844155803e014c35885ab21fa2d7451785270a52126c28b849f0db2055407980f10cda079c1d98337008e0d9c9de92090db611143a086bd03061b3a3a0c5170b5619b449988b7127a24ec2398b1e888b2b2c564844515851b6e00c801714451b6608180528d7705d47928a3e82ab007c54d8a8d02aa2a2c0c480191ebe1c1c152825b020e032453446b18156295a222c3b9116d056e57a8a2f004e055c0268a7700a616cc2e0849d0942056c222816d02de0834146444591ce16cc2e0828f009a2d7422287450db21ac435d90f5040a19fc80f83128db32d8c8d58b488d7716cc2d5863d093a1b6c35d86d9053224aa36dcadb27e62c0a36cc49d13ca1aee87d8a6f080e097c59546b18b66170414785ab0c7a25640aa86b10c1e2c142038a728d63040453e44458b6616fc21989ba82b72bd4013849f094228bc00a805d02ae013424d8147009629dc0ad80c9088a19fc47390f5227e4f12222c5b30a3e170428b828b281216220adc5b30b7e10b406541578936145c24f8337263e3c32029c15723a2014a0aaca951536183c546405382aa055c02985170b5603e40758f7501ee19b49e386b10d750556517815702aa15f40ad415782b6014c5178a450936127c0ab8373066e009c29385170942111485083b2888b15f40abc0270db60dbc05a815724560fec557849d1dd2055ca0493c90e822a7455b85b3093616ac551863d0c1e111450c813b1281055e1d48a21154202943a093dd156e1274774849b093e0dbc19b8391016a2a740c183fb15ea11145448aa300aa01cc76a86b5153e4f2436c812502ae07ac7f446db8a3e145c2c48aad004e128424f86db014e246236dc741281202cc01384a1093e1b6c48cd0a114411b6e54f802307f62abc55b8aad06c62a740c1801912323d7c3ab86db1546111c2438ab08db72adc54e8a9f003224640928199009e0d9c55586db04b60aaa48cc3fb155e03645518199009e0d9c9e48333093a2ac41cb89a08e832adc3a0849b09422bd447390f7276e03fa473c51f0a2e16223a0d193093612843a087eb838205223a0caa307f6111624d849f06de0cdc1c883a914422abc1b280d90c1e2bd45448f6500aa01d435a8fb9088a100c23f8ab282b7014c0ad8ab88d6f1adc3ab415586e6149c24d8517093e055235dc49d004e00ac5298a5f14ba292425c8a8e82b747445314155866e03dc1d94053945e014c0aa8a2f010e056c35d46bd96ae0ee45a4415b945e0ea404393fd145e0fec24e8ee90752056c3a285bf0b6610cc043849b09424f1c07c8045111a2d7c0a3880f0fd604ec568415b87f6127477485bf0b6610cc29380eb08d611fa0aac49d1dd22aac1dc8aad0936127c1b7833707220ea451091e50d6a3ee41d48a210136005c1b7849b09420fec557835702aa29ac203832901a605d422281470c162a743e48183156d055636c8a210136005c043849b094200a49dd8b5f019205240ad825b153a2adc2c093b315422a7c0bf81f102a9014e517849d00a61af47748aaa8d7b28bc53b80870d7a29e401493c68d7b04340758a908d6300b403643d39406239c16f898280a7021c51783d300a63e7435d435986ae4872029c49b093e2ab41b783a9066e28841c8801700a6026c03986b50d621af404681eb06b24f0454f81f10b022a821accab702b60fec557415b86b21b6400f921f1546464c54e8183065229ac06491ef04b609e4553815b153d) (q (ReplayFast.packedGroup 6 0x9c0148a7694f3010c0918841004e00a45368a7114ef122c6218107197929c601680271a8a2ffc1dc8d3e94df121c6a24a6d805a009c7264a6986e60cd427d4a63a0063f9c3dc4a598376005252bc2011df9293676384e90e5a22a2525d197024529268d891170191291e0e3940680cb3f7404a809307ba01942b19210811f005c0474a45862a0d4c1954a4186b6006c05580d50d4928fe18a91c0946b17f431e4a318c12120c2164a2f867e1032516c0eb237928a689b9125075e078c256921a944f17ec2ec8ea8944b0b6c11c813b0ba61f0437b82588b7b16f47cd8f4c944708dc14c89fe9047208c8d4445d8e2a3e2c3b187c708ba140c330412b83be07940958146943f013c915819b0c71287605f8eb9245618e201fc53f09da00fa50dc01b072a0d6c8164a199b562e9c0e48d56940715740458f5c8527090414949ff8ba642b24f8c3971b65261e11c910e93071754349866892830b74289c2f50a2524f62f691729277157c95445138352144a499c2f52179239e11b87ee8b3b3acc740859c916f17e427486369143173c7fe4873870211cc8174253853208dc12946c180421b0226dc13b09b512d629f84b48fdf125c7df47ed838e35523f2c43d0bce185222ccf810a221162377c5391a951b6e0868c708db3334c5fb8c688d9b180488146bb9916373c0848d108d73172481146b785ee08e416e904a8aeb00ac013852f0a460872104c2090a860824898853f0d6e1b3465e802319021aec104853f1dba31dc35c8b8d072a1f9443981c5094a321c2ba8cca8d9b008c64086bb041214fc76e8c770d722e3489883690af615cc99b8c87199632cc0e284a50fdd1aee2a282088d731ae400f80af17c11ae635c86bb17191ae635c81c1003e2f840118c810406321c0e288a918ed1aee07e8c9f0046320400f8be10406321c35c8209003e2f840118c810382070c0e38c77171a3b742a491048d73007c5f080231902080c64381eb000200cc375911117191ade659836786ce4cda104c01f17c2008c640913115062a0435b80b3016a1ae4104820f0a6246cc2c446b9803e2f8435b80b5016601240118c8122621aec35c81708d77007c5f086b7016a02cc024804b0046320489893ab02da1ae626384c50b111ade00f8be1004632048988a830d6e0244008800f00ca019c76f929b06911ade00f8be1004632045418a81244a024a110c1f104411ac61b190128b7f2424215c2f711e90b561fa83fd0b890a46307842a84f309d413c80f701e201749f88a8884f300ec19285bf0b56100413c82d5014e09d41488aac84f3026401d83250a4e09e22d0c5270a2e0ed2222c03b064a4efa1d4c36b06910b5613a8a2105230264091427986ea46ba13ac0a304f2027450d8027234209e40518275013a286ca048a25233e160451d9203146212e429485c1093a287c1d48a2b05aa25dc15b829114590ea613c80a304ea027450d9409144a467c2c08a3b240628c425c803b093612749db8a23094a2772148c2051fd109e613c86b100bb009c02e8f0c84f3027413c82750b06298a145c03b064a2d2c25c93cc84f301747bc8275927a44445254157830e06240c1815715e100ee51783fb007505fe1aa8f5e82b3126c250919921ee28fa0abd193157d05560599404811f47b43524077830e05fc0c28ad323262c42036c51f0a521274250818f02da05bc76a8273017e411a029c18903062c1c8c98aca8077014c517849b093e00ec1b9833707223a5403683a901e2020436c81570f923b240148027003a00ac30589330d6201dc5a78acd16822964572835500320ee4830407796622a4c0808a7a80db00ec24f8a2f09363a541b9833700a6149c28b83b30db6160449e806d00ee2be457d8abf01ae12240aa93ef011e05dc56c41559d2a28bc1b985170936127c19b85270766160455f852903c605540ac88a1102604ec3f6408f86e6160457c849d27de032456c902514e2008c75b808f15ed055651783730a2e126c24f83370a4e0ecc2c08053127a0e4425085a1002a0144411807280ef01b4029803b145e0dcc28b849b093e0cdc29383b30b0224f474a83910942055403b8029002a014403986b90dde3a54112857d038a2b520acd1df27c101de517803b06e6126c24f83371d2a145c29383b302aa01b40298581127a1b6c1c8849d204a24cc75b80770afa2d9a0aac58127a205fc0bc8ac125a62af203bd18900ee07145678a6d159212240474077a312205403b835716322d0c3668489024101b6029803b145e0dcc28b849b093e0cdc29383b3146a28dc244806c811f0d5c40b406d8b02289c74a8a2302fe1b6c02980d7145e160449e849d1dd228c401283570d9d00ee0298a2f02aa0dbc1d488b70052023c064803b013202a4051804f1436289c0cc93b91fd100ee517815507520dbc45b80c904b6127c2508029002a014424d83370722014c24e806d0076035c2228a35232609e47748073159a2b9487d86b5024a0562036ca2f02aa0ea41b788b70192023c24f84a10052005402893bd09360cdc1c8805304ea01b457a8a5f14b2297450d80cb06ca122403984030d6e110a036ca2f00520dbc1d485b30a3e14a42e0806d016a013c7f482910516066410a4275819200a451783a90b6616fc24e825b04ea0a0435d806d1dd2032c2168fe9060e120a35dcaf514be) (ReplayFast.packedGroup 6 0x13a45a68b5b031a3f1a275d20b13ad066e1c1855d14a9017e02f808482c3058427592d4831b066c0c68784873f005c00d8bbf1756183c5dc432f90ae213c42d84f510860cbc27a8843109e0e7c424854110be1bec41c8019003647ec42985d707ce112c80646fb8a82217c555872f0e663d0c3e19278873f13d4421884f0f7220f400b801b0df620e41bf853907920e7c39987c315a91bee00c801b20b20e1c23d88651ef647ec3e688530d3a2b62197c5fb0fb2006c01d854110be11c423a884910720fb43db83870bb2112c8e984011dd20394197843325ce032227ac84f09ea214c55786fb159a1ee237dcae110721dfc37d854110be173c2388849228a209c553880495c311d43dc4aaf90a62abc3dc4adf8a06115a27ac4f50f73150442f44f5909e13d43dc884895b31f6456a8ac110712b567fe85d110091ee63ec87b910720e1c560c33522951ee600d853908ea20f499d90e70f7113d642784f510722aac77a900289eb11c43ec801700363fe419a84f509e62b045dd4aab8a722aaa566c019003612ae29984aa958f154c7854ac18102013a55fc19505552af62e88fda955f006400d91fa9557005c00d838108e60e8a553c01905ba4c4a40fc5331dca207c5534aa9a10a3df48444aa78032006c255c5cf09552a6e4b582dd123d205e069881693e32a6c4f88dbd072a36d24f8c39b13e12a6e5d18ba107262e7a54ac39517152a4e5d981c51ac12a462b092b080d701ac1c74a8f8b9e3dc252bc64f1da51e9e0db865324d2087410a806300ce15e43d385c114ad1fa60f58fe90fd11e7e24b85d3046e1e7a546c5050a164da432d4a8b87e20fb41a74a8186ea3e3253ccfc50226042c63a481b8a8a206a0bfc02502fd2936526914e9047028c4114359804a0d6253bc2dd22992966322936294ab191479045098bda1422363c2f30d8d12f62e584bc943719249b047a58ba21e92034c06914b110ae17f842a91cb14ec47248a180524eea1a3c523068d224e250939e910f156491747e785b61f9a366c47b0d9921de24f9382905b0f9c54542098042082240ec47b2751206e2b1934a90170bcc98347fb801e4aea3f9c64921451fa617f931c8fcf174c98847dd8ba248c23cec64925451a1e97486868eb3181c7b346dd80364612355c39524321ad40398001000a286a0bfc0ab02fd19066a98e390216313a29ac69d1d3208e48a38505057112c6183856921690e6609b8258855f0cd47998f1500fa0ed212ac5350fa1088607387ca83b3040c5ef4089811221a2076c485224d0226076808882bb042c0898c6a81db19041c391fd0a861d62044c83b10a209542ac80ed0c8e1904016802b001a009c023839107920dfc19b82af01123a8c6218c391816295461987370e7612141cc831506a63a1c3e88403024e3aec85f8f7b06821b740ae408987920abc23a8391008600b4015801d001200a404484b118fa32d4657801b07360d4c5c48085038229ec635811d0206316c07a8221190a076473f8862844305e480c822089630f24157847507221564021810702263cf43e887d30e761a7c8b184950872101c258879d0d560e6c0918d388f3b010c00487dc8d57010c0918b90896329e444942af804e00a4355425581da2144320804300120034023888104aa1f443e987430d3e0abc44384b110d60cdc3ce87dd85ce02123cec881001601143ce82e7028a1fa4406813b1d260e6c1c98b948f3b010c3ee87e702461e723f3c8810016011417381450fd20e545cb880c8fbb009c0148cbb1882041c249479d804e00a469d8c35020e32c2258c641070e15348fe92b701ea48fa157c2550f9a1a74450886b07d23d9406d906d20de20bc3f482f70f3903b64288641096203b440685d104aa1f3434e8ffd1d3a21ac83787e884ab00b486390bf1ef6220c40e8e750ff503b642884b10c8215643f980ed0fba174412a848709160abc1f68a81151621dc2f18d430d6e1f3c416877b1dfe185414c881a855f010c242854684ab03b4428804304aa121453b81231a89095625886410fe621443ee85d10ab200a402283ed15022a2c43b85e31a861adc3e8882d0e76039c77f91fd055e206c1be82990786323c1f6802d0052041c0898f3d0f9a1f4c34e869f092a10e421985b70c123a74540825525d61f9a076c7f309621904536848501da1f76540880a81db20ec1f680270052152495b8ea720de039c07a80ed18460b8416e87dc8fe721442588027005211d41e486ab99763104021802d024634f212ac82d1036095454588768d270e1c07391fc896312c43118862896312c4420886305ca20ac4048ff10bb60bdc79e87cd1d32455483486930fe512c6420886310a2190402184b1090a29b453b8547824629c2258c3ed0a8e176c6a187cf0ef600b40058029008a202435584330c1241a40a184b109a6169440c4a81870e3d22355c439001601142e68a8109a63c143558142951700b4014844b0bf610ca540c5e31d3e4bd253cc3ed005a00a482685a708651d6607892b68c83120c4348a79112a21fc3ac838314f629c45408f3d0f9e1f343bd8f190c8200b40148107151332dc1dc8cbc8c832254016802b0012009c0148c0d17c204045f7845f01d20f7c2ca859b07c2222c9d0842f0c8208ec21c89d7210e2082540c027005229f6085810917c129ee021812294ef))) (q (q (ReplayFast.packedGroup 6 0x11ec23345bfa2ca0322215c5bf08560bcc4be42c78ca60b1a63fc25f04ba31fa6bfc3551dd52ef65de8e5917960e547204c23984641225e2c0d5019e32525d6cbad072e0e6c6ef4bbd9afe2ef41c98bc49aff0e5c1cd8e3a9af7145428e82149aef03540678c929ae3039c240497f85c20b6c4bf4d6f85960c326b6c2cb062535a678b91d298df31bc6a74d579aae354a6adc0b5204d355e683810119992cd61d78b349aab03c45dd4d4b8bb218e269fc0a1015a305269ec20b1ce52eae6868bab190d33866708d0c966b2cd450c88c8992f4dfc6954c1d983a041c64b4d3b813a028c5c34caf8c8632bc4974939927226921e2c2f907892e8e5d18d469a73032c36c4a43a7e2290a67ac26304c23772641ccad1906097464c4c6382f6362a44ec8d105c2249a43cc8a510f211bc44e48eb88de23aa452c871114a11cc44a45d58baa19aa405c3e110151da63b48cdd18ea043c69b47698ed233ec0848c628ed3041481b4479808e1142055c0ab23c60e4c3b484789783040c6184bbb97762f045f8810718c533560cb90489783040c0808be4943f02cc50f4af99782338a0ecccf515f207647bf4c6f9a0604046634bd78212042c5eb490d88e224325fecc6f02262ff2635cd2d18d6043c66a43ad8a2e149c1d64d359e2a3dac6394cf595f2317a670cc870202338266ccc6f1a62043c66c41e78a2e14a40f34ceb9d8e0eaa669c5170a520792668c28102dd332e28d908286d7145498041dd86d60d320e7c1cf03b932fe0338096997b090c7a54cb788e2167a65ac2e1119132ce2b48216995f190c16d88d8927311bc4e74935927224d4238893699570c0c8744c8f85c2174446588d1119a45bc4674c8592220b8445d4c819916373c1318d7a98fb146c94e4c73802a3ccc1914c699f8226d20e9d1a50326074c82485c498bb003c0744beda3b2446c5f64c598212041c6144c539fae474a61cc47b01d130d61cd85b89867018c10680969803300463981131a692f665ec8181031235ba59dc25f04c635fa58ac349093e2c5236ccb3b0db12f9e0878cd097b701342284b3991524644773415d97b6057465146cf803602ac36746d98db22ce45f3811318a5308e02292e6981704040848cf897f33ac40744bf7a28a233a2dcd21917ee001600d85b90d6a0e6c8da800520592e6e5cd89d897ef1ad489c4bed89421712367c35b0d9d070e0e188d297d72c140744041803212941af804097b3356c0c18dee97a731940868bf297a330640848bd4979b3054671810d19112f1e6878c15020e32225e0cd0f0202322253cca79186234dc0838cac977f029c04d8c44972331740848cf4970306245204b3b96722cec085810917a10a9613082a496ff2e045bf8b9097732ee45fc4b7f814e02845bf4b919722026c5fc4b81814602ac04e8b8097773374601810d18e92ee60ae8d2c9757041c6094ba3988a041c65f490b8972242a5d0c333009d2e7e2458dc09737267423989c686e70dcc18c836709ce0d225ccc4710f7914ae28c852b07652e5e64c8ceb021a307a5cac1b91fbe085a419c0d706ca20ca5c5d1b701d1205e01088169713041c0858caa96cf07144694b6385f624225aac54b0bae3aaa290c521156a2d542458b6c96bb006c81645218a422d745aa452196f23e4c2904b5d96c2121c5b645218c9e148428c864d0d2a18bc2c44b4f86b60c548964b4d8cfe1a525a5cb4b169a061c0bc8d82969b2d2c6b8817d1b492d2e0bd8189030a35da5a0cd8502f2369a14ec29d04ce034c30a4b3b98b2334c0838bea96732ce40888105021e2f4a59cc6d9020604045ec46db966e1b6c0808be0966f336c36d8bfe966b2cd459b8bcd07262f0259bc395072e390a59ace3d178e0e6c72d4a93830206146ab46ab86b61aaa50cca1917362a4a599c3c9091e1dc43b7877b1e324ccc30a4b2d88de429a595c32526750f160a9833f0789167e29d81a10c8a0e0c2ae859f0f1e1d843e18fa30b2a427a2cfc59f0b263bca15cc2df034a14ec9c682b8895f1a4425745c1835a126c2a585308b7b17042de4b25944a3a72380d09d1e6114462f68674878b022c2ae8f7324ba1c0428883c4962f16bc2e18400962702e41b7911e9613191484546db82061b6a582c00f048d2c0e098816e95f3030c7bf8101020e2fb257bcef70a36474a578cd69072e35b20c8c02b0322013a3f6c7ed038607245d247ed8fda2e6233cc08b0cf12b960e484a511a52b862fd8f8895b3147428a93f695ab3b1409a4acd98c2041c5f74aaf894a0d7c271420b84163f742984657870211bc22d44578a06165432b8456954f174416e8efa943b0bdc070903082d7025c04a800f009205aa503c1850d9d1ef624987bd0cc1258614c85e90c2908762b381b7060205a486f926900c60872486c53922ae400a42dc2390fdd214e5ad8b7c909f139497f48498896275a41cc1c3049a22ca3ecc199032a077a29ac2dd0a690bee17d88f105e223d23dcc02b0252496233bc4f50cea19dc3b190d48d63061c35846fb85ea43b227ac4f50fa61f1423890cc89eb1f6437d87b90fa613d23ecc7b90fa63cb44f344f59e7a19dc3c584f48df71ee43e990db0df619dc2ac8a068df71f4c86d87c508e21bea3dcc7d321b6150479e89b28eff0dd450e46fb9e7a19d433b859109fa196c50344f5921a2d6c4b0418d8bf2) (ReplayFast.packedGroup 6 0x42c5ee4bcb81a231b25d0c53b1bdd2df65988e23091634ba598ce2b1c4a12346984b258a3a085a537c43d09790cb68ad832d0b110ae622282b88ecf3ee43b3486592e6274c49387e711a10e961d2886490b7192c42d485390a629ba289c5131c2d1bee6998e2d091238ca15cc6e5057116662cc93ac85e31bec73542b985e241c415c4b1d8bb24132271c141007d0ae627182f11e9a12144ed897305ee0ae46fe8adf861e0c342b18229035a0a8c92c911124c50ae64ed89bb0bda25cc17b82b889c70bc483884e294df3844692848d1c11138e53784e3090a385a271c4e3220d2abe06581d894df0bc483884e3090a441c2894a1387b60f64027485390a612242458e0690e7060c55744e385e2261c2718873090a39aa4c3c3e911db1214233487385e2138c07884851d62332c2c188659e6a3982271c48509c520f671884891a6d196688b8a348b33395c6a684871a8d138e17885450df646f4758852f01e207942c183a5874a29bc6a443a58912122c72a42f185e2138c4e389db13b2267478f89ac85e30e9443984e3074a0bc423e86531cc2353c73580d7091a1a5472c85830afa15b42bb8dc71cd202a40c383650cb2166405c805e8cb306c476b924f03ca01843c68b13071e01343be8013028d16665e58017038e1f847bb44e3874a21cc27182f1130e2762271c3a510e60bc41d28b1d0d2a11f47308d4f01ae123472c85830afa371c7a38e690152061c1b284e313a227bc432886711b619644db44e386ca061c05480d70c1616643f9818709c621144668843135219662cf901289c7163c32c85cf107a20fc27145998152273c42f8861138626d480985ed07c20bfc2cc46599e36163a1d2c65917360bc4509865911da0e944dd89db11a2249c2f6853b0ba24c2c8b943a58ca606c423e8d271c26386c1c886950c162cc470585830ada24fc1d28cca942719645cd88ed05e219644c3c89d1e8e020c23e80ff01c63de4065850f1b6923b632c89d88f3f0e0c7f193228cb3196423e85128cb30bc43cf84710cb21bec49c8d7101fe020c3f9c92505c2233a32cc79f0cb211c417889390a1e323c492479f9386273c4f783e10bda273c49c82f114261fcc4f786950a1e454c46c89e1125e26d497a83830fa21f34919879f26d6241a3f9c47d0df7354c2448e648a1f3d1c0418583045e08c45d083ae85e30bc44bd87f305e2143c43989cf1426270c4f788ed125e08e44c386fb1349261e1f085ed20060e043af8763205e1fbc27a85530ab627845be89e72566241a476c69525a227aa287c7f30a1e23b2429cd23090e3482289cd270912384a287c7f305e224e44e789ef138617b41f08513125e2b7c4f7915313c2125c11c89870ba6241c72d850f10a6279a56fc6951649144e4e789c313de24e450985130df70f842f6915313c232bc49792c50472241c3f787cf0df5144e4e1869515be27aa178c7f305e225f44b8896f0b1e174448b42f18a260bc4439c47d1c2d0bc676682dd124a144c58e869505ba248c9bc85cf1252454c54d88731f1e3c242ad82f11d7223bc5ad8910963b11f4735451391da11c44e88b1d08e224e44dc85ed1e96454c4e485330b9e144c8b98efb11fa154c7afc95116b6272a7a5c2dd12492c9670a84891a552c7634a8471139a26e456fc43d08fa39923f9cb251e9a2c7450989bb138e25cc4ed89d9124e17b41f082390ba21abc3f9876315be198a592cf4b1e9a249c5cd897313b226ec4ed85ed130e23fc962915311a22c944e94f4d93b225cc16e89269e97275c34a847d16ee386c73589d90cb226ec4e383e10b9226ec4b989270bce2c227a4cbff022631c249fc56d127d2b2628d85230b15010601d80410dba2b22792cee709963b1a790d11100ca0eba785c00f25260242782c3b30ada14c277bc03b07360e4c5194d77959e2c2c0c0803b156228dc6bb86ab16a13bd601d83250106168266cc2f719b13b563e78cf78dee4a2266cd1551d36436a149c24105260a32032c0b500c92fa62b0925e85270ab48cb91951daa0a4a4caccc7254a340a49fc5770a6124e649c847108ea266a476c97b08e225c2461cc5517d2041c66748b98a76336215cc6750f9a3a6434e88c311da14d415c88b891db24fc8aa88ec9187230c4ca4cd9834a1a8a62fcc5f19b12f7e5ef8109020e30b25efcca702162f7a62fcc5f0212040467b4c5f98be04146534edf8152028c5d24df3830e06146f94ed386ea484a764c03b06be0d4c5a44ec585e61f7275ccf7b12553aae4a6829912413aa623d920a9d4b3e2c8ff4e6d9c9e39b46cf422d845608b23c4c22f0f111ef629c847507921ef274fce9b1e5939ce17b897a88af198422b865e9c8311c47204e5b8c8e17ac8148f7a9c9b44942c44e419e363a9432f4e3d8aa64dea71dc533128137be29988d295db11c4247420195da229a059c0b31fae080250fc027143d377e0828e389bbb39ac72f848b1aa52d8e6a78cc7020e312a17dc2fb05db0bb45b14b37862a0d4c1a04acd832e076c82446db8db62b3459b4dbda5f24bea6c5cd8b156936d63338d529a0334040828e268d57029c355481b801e206a6d9d2751a4d369605394028db7036c36d4cab8c924ad250ec471143928a63018caa8a97152c514408f8146023a358c0ad0d611ade2e886b68c0b18149614d8b965e041454c4d8387da)) (q (ReplayFast.packedGroup 6 0x228c43f8871067e0e4c59f415b844216cc2d5806d0c7211141bc808f0a2e19a43c4895d051501b611084450b6616ac31986350332464c0ad8375017e01b43bf91e100760c9424d849d167a08020adc4450c6618d40ad404184f200ec24e849f08961b749a38b4923120102110c445044200ec19285a101e2112c02e87e68517441c5934221811e126c25088a1088a023c28b8983051618bc29481e10386088449c87ee838714a428b81e100760c9424d8b1f15f62dbc56793b1038522860a48fb119a601e478647e78196290a145c51f0a2e161c04785170b5619a4222844b051611f474a82218a52145c0f0822085170a2c22242218a4e14a424d8f75277a088406d882b10aa20243f387e28fdf126c49389d913a62a1c468447d92722e6a145cab114fe2bea047c03b064a2d6424e849f088a112c9a38d1f003e4edc01d80fd114218cc31785831d92023c55c828b0d1a11f45a98a39161e2dd455991b917010a2e2228d1f11424edc24e849f08964d1c00f80fd0c6618bc2c18ec9011e3bdc49a8939276e0b6424d849d10e227e44fd89f313fa27d49dd8ee50be219141f094090f820a2c3f78b1104962b4a047c0f300762ac45a88b0b17b228dc54b80d5072a023a450cd1f088a16cc2d580f3089e287c4508a429ab300ec1a9835b167d347e01d832516b203f42228a731a370dd401d83250a4e46bc769804327752d6607e85a094ff00ec24e849f268e2d0c1a9802504ea182c00d8635161603547d6825b27de2b9c066826114fd29ce28f851714e6162255cc0f31ee929ce222851f0a2e18bc2c547579572122c5ac401f803e50243ab41e783ce00ec24d8a729a2b011c02183dc954309d455680ad1541294e415880905ba218a00fc025003e294a539ca9d154a28845728ab686cb215442e84d510b10ca61b283288f93011c02287c894d729cc55180d114d529ce06780d514e533d60da823299bb1584903858a999f38a42468e30990725341e4894a8ad715ac9ac42639906097c1314cbf8a7e3b72636c6511da12d066368b4099033374085810517e1315e24191410909315665f853097ab14fc8c04bd397a6043c0848cce97a731940828c549187230c5e9810302022f5260ecc1d1a352f9e6408c5717ce319a656cd9319ea32b2676d37d1a21324670c8e15090e383a62bc109020a315a640cd1f193604046764c7f9842326c0868cec979732bc6488bcb1a2931e62e088a898233bec608426384c636125daceab123d2b164f5892f0532256a12ec25d1902326c1308d8683f7156c0fd44259ac636b40e28bb4883f1474562436d884a107c1b64c638312318a1b3c43306ce10020c1c1890306356212ecc8104be097463c44c58bf6112c766412f825e4ae21d3c4c527b50c6e1d3831a96772cec63f8c92840f0c541a9820706813dc624490509edb150c3298389037a3c1277cc9d71df2249a7b5ced9122d3d9e2e184329e8b0f9c2194efb83de3bea79acd871b5207c46104f1b885e00b487c45ad8b4e16b42184f0791e24c544824caf81ae32ba56acad503c51136226804e9813008c00f8c089df707cc6044eed831e3bb277cc29912a53b664bc829912853aae4d18299129535ce1b084b2962b3aac4d9436d86da2c52608cd7318213b5602482aa8257154409541cd827614dc0e64a6f94de25d275cc5d31da91ae679c86b90f56140c99f4ea589a60ce495f897696ab0bd4752924c92c3077475c44f38b9a25821b8c5d709e62d541b8863c91cf24944a88299139917d62fa88e69d9b176431e4eb99f3e0d3a74dc53b1df139a629c88c89cb7126472d46118b921842157c775209e05042a882ae9cb30c740354e118bbe4bfa2a4c5491c21395e2db863a9c9b399c31f4e2b8ba21bba1f5c3eb20e5384619a8e109c2f158c7ea85bc9c23177c8c04e0b871a0e2c2ba80148a1308e42844e0989a604dc8f54b098ba22c22697c5630452497a647ce9b191d06ee0dd8245026931ae2e18c6a99af07cc0fc8d749817146c29185848e1b1c346d44c05980a302c6994c6d82f606146bc443b887e10ec4e04c6ba0b60b5a62dd17108d506560ca81429763316c6354b91938625bc16e8922948f2e4466b8d2f021e31b23ecc7d905651fc65238ca9021e2f822e0c5c1035a1fc25b3c1850dd51c363868d5d16ce2ec26f7c0a5030a129a6efcddf1aa5016e02a805b170d15ee7ee857b0ae2481a523c1111951129e0e384a7148d371e28d85230b1133e6012801f187530166058c04995330bc67c810d195135c68218ed9235923ae4758dc69a9f150c7264bdd97ba4dda652cca5020a3c1a652ccf902162fba605cca518163182310c62d0c421712679c51d0a4a162266eccdd1806044469b4ca384fa033262dcc5b020a04046514c5b99e6042462d4ca5820a04046544b91994a2e426a6ce39021233326a3cf331ed92ff66178ca9020e34ca5efcbdf17fa4b1a698c5c9248d051e02481469a4b14cc2e793669a43174411c86a2995f034c6574d098312448a657c0d918c9324606a80cf192131de7318cc9080e393a602ccdb021e31c2475cdc30912343246ecc0518ee041c68445b191ba23ac47145a98b5216c431e4c8f85ea3ca20d9c55119963d141da81b3035e3daa5bed22923a52cc631286190b8901665be8b31090e1224696405780b2015c3c74bdd8212) (ReplayFast.packedGroup 6 0xb1e00f82c68c5b007c69e41cf803e073a315c01f197917c600f8b948417007c105405f803e017a2e2c01f149116fe00f935680cb007c03245b9803e445a2d9c01f14ad0b5600f82d48b63007c9cd45ab803e481a2d0c01f15b914c600f939c8a53007c9464527803e1d4a28fc01f2619145e00f8ece899b007c90b44a7803e4b3a252c01f0dbd128600f924a893f007c912449d803e44aa13bc01f04ed126e00f90ca88d3007c8594447803e4592222c01f0c550fe600f83f88477007c11d4413803e1eda1e9c01f1d090eb600f8ed68753007c2984393803e17121bcc01f07ce17642df8ae086c7007c8b6435f8ac60ad21a5cee122ce032a029c5a300a50c6e0858c8c854b14fc2c4429d8ba2173c49440b39dfa007c059428ba24225da13cc523071a488c266405d80ba357213ac01f0cb108861409321061d08061008ca519b604445ff4201994a34ca0f3c5af1cad078e00f862d1491070e1758c8083230d8c1eb418b85ba34820c1c55b16a9056e0db8e1682b3036c3f8415798b611a20a4c5c31b79051611e933c8077034401d413d80c20c6a055c26f2395023e24580aa80ef11bc59940738bd20a72036c5630f4d017600c887280a717c4209403d86ae205a01dc17b0549007e2d585170a4e00ec192803d003e014c07c80eb01ee19b47ba83b50401007e01e844500760c94293801f017a0dd40c1401f803e00f428f85171f26162200fc03d00a600ec07b801f07363bdc2be8a3c803f00ec19285270a2e007c222803d01ee0ed407c895d0b5619b45af93bd094a065c9f58053126a238c4bf8af280a700f4222805d16de03e407580f7152e3e4c029405d807a007c24d849d27d60de457d8a15161603e407580f7163e2a5c6f78a3680a728dc58f8afb02ae010605284a6807b007c01d832509361274250803d008a00ac01687c900822ac49e48ab71146229c8c7814520ce22ac23a8ef510e9010601e801f093612741b2801f007a1f24016802904f2010c015804700760c942938b6f150a2d2414580cf07ba46bc1c881590db900f601d8325007a4e24786403d8936128401e84d300e60104029891903cd014e03984451a36014a020c05d00a64ef4020803d088a145c2d5807700da19b476993ba80ef010402e807300a600f49de84d3088a126c28b84a10b56346c336895d01fe2d7c2d8893515ea05240ad897f0d4e293c0838a7480bb01cc0298041007a4ef426984451a3625745af805c80e7111402983750f1901b600f849b093a11d42378a11075a283a029c041007a134c00f803b064a147c24d851700da3bdc2d085891ed24694029918f133d014e77b803b06be09d4245805314662c1c06a85b880db128424f8041007a00549de84d30076145c2d580fd00f219b44ae805d0b6201b45568aa5072625fc49a406d8b56145c336848b220e2c6a02ec4a1093605242d585170cda1d140478a08807b0104222801f0076128424f805d06ea46ec0368ab704ea0054028878d14760e6c03986b50e4200f45bd8b750b061c6420d8afd1d92462403b8004807b00ec01e80cf064e2a1418a834b169101b602e822106ed01762228041003e00ec294849b0a2e1274250849f00ba2adc55693eb04420de4252819106b60e4c5508a1502ea065c54f8aa3153a008c9de801500a201b451093dd03c6001409e82a111c101b628b85ab01fa01e433693e711c5017601d8325093a128424f805d23362d5c245801500a201b451d912d062a0ea45a4406d8a2e16ac07e80790cda0f4c591405d84ea007c01d849b093a4fac1108379094a064450a8175032e01b477b818b09162d4c5718b0714661c6401180d500b9062e294851703c6007c01d849b13ae21bc4fc88df126e4f4c150813b0d9e2b2a036d3bd0a2e16ac07e866d08f901766ac800480831114020849b0942127c02e818b00da03f400a81c300f205220c5c58316e101b601d844500822dbc1af8ab104ea006c24d84a115f6055c036919316160354223818b15ce008c3f58f7680db00ec19293b100d90f4e4ae874480bb00ec222804116de0d7c192849b0a2e128424f85ab16a200540288b6b0e322d0c18a912d146e03f402e80790cda2c7c4ae8a5d02920ee49d883d28b43007c4eb849b093a27e426a89fa80832ac413a801f0076006c24d849d27d608841bc84a515f628540c88175032e2c2c57380d5004616847bb901327aa07ac05780408b4300ec1a9835b1686480c5a844a5803e4f621d6c4d514150a2e013802d00760c941d6801f0f922d5c52f83930d7a21aa110c01f27ad08064528879115a11d4436418381ee46ba00fc1831f3a007a0c1c01f1f2629ca0adcb210076126c5ba8a3915ca2b42036c5290936145c0f193d511a5010657d8ae703e2297200fc22100da11140ad862f003e00ac100802914d646940208583030603c477b8d768307009c0148a42811f00ec56184a51645007e0ad82210b0608848d2808f0a2e260c222815b0c5e01b401d895d003e2d7c0f3910716022c8c58d818314560354355401f811e088422285171306257401d91a502b618bc036860b00361274250849f08964d1c00a801f00f2441c5528b0115862c8c13a80d510e50806100818902fa2b6a100cb1102f62baa0adc2210b6616ac03686390b02056c222803b064a112c1d68b710eae00b401d849d1116))))) (q (q (q (ReplayFast.packedGroup 6 0x183400580450076301c7d88143018e076c6138ebd03a5031e5c38045001600ec60381430382006c01580290c1a2f940688c4d02fe300c0758bf10182031c3618b191b4a3e74622417f808a002c01d8c0702860b9c7d8801b005600a4306817f184e074e52988191dfe211a0bfc02917ca03cc090c10117e100ee014824d184e03e40798bba803700ac014860d181e05ec5f280d1005a30fc5308a65063e101c2058409189200ec00d8121078e20841fd8c37189a0d4c0bf8c070496094412687a1184e1dc407e8b87000a34ec24a417f880600a45f2802d187e101c62491bb0efa3ec2090cc4500522f940168c3f080e31240158c0f02f6034418f83fb186e21ac38f86ab14822e1c07b8c02803704840148be5005a30fc2038c4908060a5423c860b0bfa352c00d83fb186d04860148be5005a30fc2038c490806048201dc02917ca00b461f84071892100c0bf812100522f940168c3f080e31242018047188a00ec228417f805600a43068802824304848dd408f87f6312201dc02d187e00a40158be5181e05ec068860b00761c1c3eb817e80373114014802b17ca00b461f8c0f02f6034400d808f00761c1c0bfc17f14f6300a047c01b005a30fc622835500522f9414a802b051e0904415828905d61834607817b01a20024006831f011e09346038eeb18462efc69f81d5170d023e0168c3f062a006c1aa85c3046a16bc0158c0f02f600a45f280d1008a299c18f8c27011e301c88d81d3159a128c69f8b870d4a0e5481a408f984e00a45f2802d187e1024205802b181e05ec0688a61063e094428080f9161231340478c02824300a45f2802d187e101c6248295005617f414785af0c72010c3c0802d187e00a45f284071892100c8dd860b0056303c1c88121183e03440bd860d07f630dc1a98315064e1c9438482a68243100c2038c490c6a46ea01ec121007a343c0fc91d11799048601e812084f7077c1b58ccb0b8107e60758ce304f6474460a80f91b560f5c6d882b7019209fc1208d79042607e447a43d784fa032213dc27b1b4e2bfc1eb80c91dc203dc16a8281174e37146e48d7916820364011801702463e7404c80b11b82305455d91e887af37246d880eb19c600a407b80f91b560b4479f82b71e9a441c4bd81b308ea2a6a13dcaff1b96171409185d9232d04860758d0e807b046c01e8af9178e372c9108dc1082a018ca00827b1b922e7c20b8121174e1b441cb872b07ad105e01e811b22222f1a20ac36106aa0d6c6e28dbb1b6e105c821403d9b9610546e280cb0806109c6dd842119c6009413d80f1174e372400b80a3091244d401e4421882a371406584271b760d5c01284290842100c13d8aff0206041460a8db123de130c06486df07fe37246db84890036246c25944c39b4e05d45a08189152604a4668820d05023734261903294130dbc03249fb81923b8413e82d4882b1a9c6e5427b95fe035c06a80cf1b8a369c64480c9019609ec13883fd082a0e4a48dc0a322222e9a01ec357007a12cc6448403019521ae6268c37188a0d6c51f479790d637a2287ca8917c1064e17181b10f2e3d1c0c98a1301060ebc287891b001e06c4171913b1e8e194c7bc91830f2e04b48388a0913f6120a504c083075e03ac24e8ee11b6927f617192c493f71a0424e49f9890e39924fac48d1bd127ce19983ae923706c417180831236442a21ac1eb1262249c21a89111e621f443e6873b1d320c44844891f272e175c98d8916886b249c498855b03d642fc17f808b0fa21f343e986e70e763a643649089123e4bb448b830f035207fc2eb906f029a036c3f4811905821214061823508691d061c1880908e63c7c49889270e82036c83a845b12521d8c25787c5210a24b23a0c927253e1cdc78f89311012422447789f3125a12bc3488eb512521d0448b49f3924e4a7c39b908911de11cc1e4876f09261bf47f58f1f126214e42e490851de61eec2d18f43165a4f3c48b81050202439486f830512224c9c036498386222a4410b475d81ce35a22b3c5671dd11836607826117c9103e133860d081d1b8e06287b682df423c1c1875d0dc504be11481ad0c9e12843488ecb0ac2162c1058cb302de004c007812f01060e3a4bfc12301764f7a4aec6451d3524fe17089fe84eb09d4064493987ce17742d94937a03e3a24746493587861cec93345d798ae45e2273c5fb0a51133e2eb85fb09ce133c20b8636923313943c288a923d5238e2a089a30bba0b9c46492d705ca247c66c896a91c30bf47778eba91bf0bdc456c2dd0b3a14d43dd87cd1d2d11662388458914b41743a248a181fe02bc06481d890f317ec2ec887587ce0e4a3a8c7630d3e1d445a2849102023d6a055c0ab0cd921ce29d865c90e309dc156486da5e23e82435c4071bc520d60648c04902f25c416f88ce8fe314ec73447ef95062ad40808a988eff377c68346438efe355a1d6c545075918b618482d90c86151411484a10c5a33ac99047eb9a5e1f9e2508fdd1f551f2617a88fc8f6f17a486947a7818a256a3bfd0271b6919e617f86788e0b061438282a684233fa4108820a8eaf156c41a401f803e31b23a9c01f19b915ae00f856a8e8b007c62a4719803e3db2310c01f0c411b7e00f91c48af7007c2bd46dd803e4d6a367c01f16611af600f893e8cdb007c8be4669803e3c8232cc01f1e09) (q (ReplayFast.packedGroup 6 0x9c014889511462074445833f0a1e30ec062808b104249ec4004279811200b4013827905634e9c62342798496022413c802d005210e4217884684f321442b2802d004e29b423888ab067e4e9c7228487188d095e17b8f3c8497092c3478868849719bc0444227804e00a436c8bbb0db61a445a6420b8c424e1a0e9cfe10cc106367589255237a092c07580c9074a18241a5857d04f248f2094c4e525050476491894f0532270203fcbdb056101067a6804103a605bc431910705b204a44d2808304ad01060e9816f10c6441c2a282d90ca2063402081ad0fce158c151822903c2082c03f8b1326420ddc59c404183a60b64883816f10c60a3c0c68f9d134a26d4497823910c2217c32589071fd206a417982270aba022c8448f5d0e7e1cec4f086a10fa2423c0ff817900820adc25789eb1b06441c0e08b91237610f45fd8b83023a461c1a8878c856f241c2ae93e5061e4e3c79687e90db22e444f38427099504a6147816f125e08e488382d9025226d20e9c16f220e0a3c83789a5136a0f240e985610a8a0b6432882b7120e22940d4808b21120bcc6218c290e7e19fc350909317d10ade2b08545035a34bc15182290d2244440f09321216a2d343dc412990c6194406d8227120e12840948f16844f422417987371d323ca20e9d10702de41bc4da832727ca39cc11381d307e20fb42428e27061a0c3c9248a8b18d23912113c16f27ca441c83789b5064e0b6418f837f1ce60adc0448315120e1214697844b0d29074e0b793e51ce6441c83789b5064e089c0e9432787920c7a0e9ce551c46074c2424227844e05bc9f28e73136a441c83782d9063e0f244318327090a0c52193ce730792074c712431f82de2692113c16f27ca39cc4da910705b212242438089062a12140e98d2d044e43bc9ba8c2883a71944186830f1a5e12841148695071a0e2c6e3862503a50c5656f8e26851f05bc4bd418d870e1544041906f031a3a2a0b7c28f153614e418a93e302de0b742b091070a8a19144b68f4d079211d418f8561220e151452982d9064e0a8c114812922223ea40f09259196619fc9718ee6864f25b432888f5114a022c6208c4b08f6007c7ce8aae863f25b41bf8a53220e067c29781ad1d1623d480a855d1e9a4224045873714b63a1a18ac16f05ba17444b6828f15360a9c7a642b78ab2022c49a4227844e3eaa153c4751ffa1f0c3dd87c50e763a0434f9062851f294c88382d9010641bc12bc18d04ad089e328911104f6089c8048c52851306b411482a322223ea2094c1af0546158c888854504524c8409481e0831b15c41b5416f9e9a05bc4988561220e02a44928809031a247c12bc86d09490636490892f220e0b6429c837f079211d40c6892d210a1f0c399873b074201bc151908911dd0636490816f126202a44928651125e191448b8809220e12bc49485d9031a23bc0d48a02831b1a4476585610a8a0b6415187ad1a5e063403f862c82df248405489250ca224bc88382d90cde15647a6843511de145c25082a315360df40378539079211d41d0872f0e663a043e186710b223ff2054c921122e24bc88382d9070605bc3a0891f1e9a4b142388f8111de1d843b286e70e761b2c7c580a882df0e0c1f08917100a201c88381c105b203848bb87610eca1b9c39d86cb0e82247c96288ef03520bcc2ae808b02de1b1c83f90b1215109460ee91290c6d08fe23f920a815303840d482f30d8e157483f808b211e42a485c879501520d540ff8119047e05e406788050d81093607990dc849710bc2d683e7265640e20fcc0d50152281a0aecbb918b2057203ec3891f4201f432c41dba47e188c19b41d593be24a414c8954824316dc09041d38c1229442d041c9999e34da0bfcd37178233ea0becf99165905de4b88cd9119d01d603a8483024b177496e412187ae0302063c8a50be2024a060c3e706cd023e6738c8d021a306203ac3e708d60e2c326838d0bba3d948de847b0182168429180750806023c20c8b7d01f2032423582e508a61954156830d018e3f7436c40c7861a317c5238bb1090e32bc1b084770ece110a047caf716fa0f9c235838b0c9a0e342ee8f65237a11ec06085a10a4614bc1c98d69048a0324332864d01f2023a060cd150111023e8c6830d24d21d1436c40759eca0f9c2fd8879089620b49739039019210cc6b48ee906e604c4936405b993e0404693403b92e639ec4ed4039895e410200dc5df002a0cc45ea400b8016309c079800b184e03e45f8802917ca0404601400b8072300c07b8039180600b461f802b181e00a45f2800b008a0c7c5c3801701d62fc4626805b0182006c61b8353062a0e6c193871d0e421a5c35a812500ea4474603401b80522f9401c8c0301d62fc4060801b183e00b461f804500760fec624840704ad00e60478c0702422e1c69d80171f62128c022800b028607040148be5019e00b461f802b181e0c7c01c8c37095a0fec6288c4d189205f42038f70807300b461f803b002e0c7c18a8a450e3e1a940638038811f023c090c02917ca03c4090408f811e30dc0158c0f02ee00640148be5019e00b461f831f1a7600ec1fd8c4d1892101c24484b2811f00ac607817700522f94067802d187e0c7c1a9808f170e34ec0e48815018f0e6c626408f823600a46aa403b86a60d5c0478c368037202400d802b0052) (ReplayFast.packedGroup 6 0x12ec261843912de01f434344c38b9240f225dc5c9087a40f44b6445788e2115a257c3e11cb512b617b897888d3323c23440e981d203fa021c0431a3112ae47189a6894f031464c4495a182168c17b9094825f3b2c2a283090e5a13e4274812e890f1a342ea44798ef613ca23bcedf1a1a02945c944698ab64d92198c331002911360278468888711c42e486b8831b125c2998f8680fb11ec0c64009801201f201cc00900710abe00482ae832700240c9401b8012006a21ac0090eb91086004886c883300247d044178012113220ac0091581102e0048c6a82af00240ab44098012351a15cc0090571101e0048a12836700240d9422d801208b21ebc0090f110526004814887a700246b443c7801218aa1dec00918e50eee0048d3480d30024034439b801216f21b9c00915010dae00484f686cf00242d0436580124e2a1a9c009095d0d4600484c886970024973433d8012495a19dc00925310c9e0049258863f0024838431580122dca160c00909bd0ade0048f228563002473e427980123c42125c0091f85089e00487a283ef00247cd41db801239e20aec0091edd027e00483d2811300247b1404f80123c52023c0091e6500560048014808b0024027404393ea379a016c075090100a60898c60804f15841d4400d826e12aa005ce652732394a004c00d001600243378089004e00a47ce86db003b01d4242400d90c6002400e800d10122a9c40c400d801a00b400e8851101221644158819046e00242f585530ba2002c04483c7008620ec3388e5b0f9a1f4c1ef869d0d3e3a9c74e884d0fc6163c576901f108e10e418f40439032002417e8f2e803b202400e8009001620ac12090df203e1fe492287e2803b0074004402d805a24ea015c5e324590036044800b001219bc34a802700523e745dd400b80160024428800d10c611c442680e71056007646f8808801b002406d82e710121f8c0068f6110550036016823905b6069475682bf0ff23e2c3ea8f7b1f2e216473a88188017010c091800b001219bc04483c7005a009c014801d01ce11845ef830d05d60c3c73a885110b2154c2f58f2d0fa61a7c2478439001a211c3048a50801b10e400480e710560034023843d10ba0c5458e81db10c5007600580090cde120a005c027005229ec5b1400990d2002c01586910d1e02240218009024600748dd93a71872089a00ec04302461a4434780890afa1594023801d008a0f74893900f0cfe211c1b282b6808b010c091800901d2089a015c00b0d1e218c04485830086011c0158f4707b900ae0448043008e0f74044857d0496027c08d88190496011415586910d1e00ac2b2885d044e039c0ae829905623fe41b2409f811200ac1e3914502ba027c3f1853b10a22e64426415d9026204440687f5196e1f6a04fc2e10fc500ae1828278803b1804193400b90d2002c09288628017009c005804300520114023801d00562074300887f0f26022c40083050246027a015c565003a228c013800b005a00a4445887f067e32e404580c510021eb4410401d8aca009c0058089078e010c016802b0052011c00e881d0c0220b41f383dd14a210e40ae8d9f1992393c24787710ede1dec78c869d20be07dc1608883110a12ec25c861085830eec086845a83ef010c02280471132226c36984bb0b92413a0aec0270016010c0148045008e11c443e808b0ffe3cac7ce809f97162eea00ec2c10aca0224023888f02ba114444885c903ee21ec2b0801d08e222248a2900f1eca1294418888d01b6067c40782390a660b74351401d8722009c005802d0056007401480451b3e33247278e6d1cc60cf419d858114d2034c01e8e43013e05e45ae41f79a2a02220aec0890086011c1ee82c1011215848a9888d0a6605742388889228a3d94252883101b6067c0c5880e82bb454c44685330aca223c43d855509321914013800b005a00ac6cf8e4f1cda05741dd85810f861e3c0cf81f719661ff2160c089058200a4664802d1c9e0f1c203848f0ede1a74201834b23761594021804707ba05768a9815c8583100c013800b0112010c023847106a246ec1ee93a706a611fc76582eb0ac217dc21c8089078e45142528f65082620ac0cf80db046a0b0438a869f020e12521a9cecb05d6454c2b085f70caa1594016802919720d4c8a284a51eca104c415819f01b608d41608f8b0f8e05bc772885486a300a41a88cc5091229ec63a435188e21594013800b0112010c02383510812102c2038b6507ba15841a99145201e12940cf8367067e0eec1de86b314aa229a1b3c82f110220342998b0886a7226419f887c86a300b40148e4b091229ec815434b805a00a463b424b8c060c0c12542798aea2b642534089811221040218123004e00b46a0800b00522e8c08383b919710576016905f1c9e22347da88a681130574044424b84823eba0aec2790496010c091847b004e19fc01480470d2211444288bdf00b2009c014815d090e2f72125c279049619fc42688510086048c013802908e22f7a193c3e714a1092e1258862863f00b401485b71ecd057602180270052048c0ae43158d6e202215bc02d004e00a46618c0117122f8c2038c3c8563009c0148c1c83b703cc0ed42799082022413c82b7004e0c546218043005a009c0918a71091a0ac218ac027005a00a42878043020e151a15bc565005a))) (q (q (ReplayFast.packedGroup 6 0x4d741f09280870b304479a41efa4fa34e20edd05701060ebc1c483850891056678381ef03b500a60ac8ca900522fba287c5691e0514063cb8c9489f303cc8c144f797a6339c9398d1286372f44083831a89bf33a460d810d192909ee2b18589243632fc13d44cf81e60ae2265d15d1f4e161a1b8c56306e1130e705846c89770e3400a41218c02193c765869108963f3c2ec8120896f176433685fd0d9e18f2259cd011a89127e3d389c2892b3f7405a8527012907be66b8c0d03de304a0e1c1bd002905fe0e1817e890f193c90585d90bee4d442e288b706da08fa224c34b093910ce1f385b284770f9c11d80c8882b3e7c1a543ff8586104a00ec01d23790f163e087cf20a50dc60dc85f1093e086213dc515164907960d681e50a3209ea1aec0f703624bca1adc47d1cd50d666948d2286af381c3078e0c804f193c01340a7814e35fa194c0e71fca007a15bc56107890ace3e282a58bce10f43a842779f023e648574263834a0b7c0708ec108b20afc3b185970f8a2392129c0e121c6089e76087bb1e861162105c6770f9a3a6427a87630929080e2f683e11e4e1eec33084fd0a0640ba0fcc387082907c62cd90a483cf0ba4883800483bf1a443d641db9b2236bc0f88c2e83a30fc419141b38ca20a920cec0830365017e28e805e8323173412941858b9617920adc54302b506060ed87ca82f7077c3864179835e2b5209fc44f0089035e0718014819f22a41b88ee6814b098c65640199676006204ec44b0c9e21e43488ecb04da079a01ec2031df900666c78b3b194e09846ec40058032309c01e8cf1000a04346504019a3a2006201ec0eb003300645d98e19013a385407f8d2b0912028c00b80051942033c0108b290212325c700922102aa383c01e839706c207e46eb80a51c060ffc1fb827701ae38740c3835d0321035e69580a3002e001465080cf00422ca41059387059646343058d8d02f23eca052c0a32385027670c8d2b000a2ca404e848b1c1e0dd40328c96813b2ecc1fd8e0307ea0ff407f8017000a328469580cf00422ca40848c971c0248840aa8e0f007a0d6c35581f9030e375c70e827723b5006600c8d2b000a0404650401981e233c2002ce1b0d4e027400280191766029c7ce8e0e803303dc04e4005813a06040bd8019014a04fc678809d0196100c00240a5827e33c402a80191bae06140c480a51b56387406b85811c1d001670c8e1506ae009403780171bae03641ac84b3000a436435a8c911c064b848d380bd0b020adc0cb8a18803347bc7008019184e04fc0888cf0830303dc5d9413f81d6027200cc0190195035e5a78e028033027459485c5222210cc2ef87d9056645d400c409d813a032a052cdd7030202946b0409d883638542138e051a5602740ce8e1506ae34ac06b84030ea90276051809d027e2eca0cec4891c3105ee8f88e0482eb0a04064413fa222309a052cdd702f606246c691151c3900666b0818f1b1a067470e804d044e00f400c817501d603dc6788bb314320294a0386b50daa04fc70183ff03a232841fd83291c29074659483f70b72032202fc52503a2017a21bc27f050e0b52219c5d90b8a3f2a218c9db05fe0bdc17e88ff12e6437c4a943d187ce10c421b844906910f16717854307350cfe033846c80a70f14062833f00a50db681c8ee91e890a961f691670b8a10ca14dc083265a3b9c147c229035a4bf2128c5bf10ee06dc2b1830107124bdc00a411785c6493a046c5dd25ba007203ec1bd01c60b4a03ac4ed054901ce039868f00e901ce4bd897300e601f44b8407386da49ec4a18829104e094484287c50d3e1eec3628f430f821dec37f85c9051e180496d82eb08ea07ac1c08fd108b60f7c2d180df00e6023408087b7122d02362f4849309220f241e883cf087210c4061811704ce023414d86be84a3094403a436d80ea0944147847b08ea42143e187c10f761f1439d86ff1e861a7c4b6897106fe0f249e78493020a04040818ea30782245c2aa83390f6e25dc73a8942851f25bc03e8971122e17447f642518d2225e203ac07d00ea09444bb85690bee1a1480287ad0c9e0e4423f84cf0bb2112c090c12110f109462b48075200a17dc3d6864f096e0a3c128847f07ce3f2c513844b0b8a0db4219425184a215a47a9896e851f176403a425180ea1eb414785d9080612dc2fb80cd04a225b419f8cb9018a2522147c0750a82100c2b4900508fe12dc3d6828f12da0f2419f84c3090e1cb48b482e91c09121e20184b70e720cfc2698e47069a0774726407580ea48044bd40758caa01f403a84bb090e26444c0898b0993172421e903c897725ec03a8fef090f26144c780750806275c531897708fe1a0a03ac96f20021a1c24387ad12f601d45f58938890f25e43d6856912de1a1c300868505d625cc84287c50d3e1eec7a187c10dfe11d44b8894312da0f249e7849302021edc3a041b58ba21724496407d80fa12ec243897b0bba11ec1f48569099219ec33f81b506ca03940798e7f0c461474934816912ee25e44b6896f14de25ca0dac64f0bba0fa41c98569160a091c8c681b524d113262ee84cb0cd5121e264868d090e132e0798af6899301f44bd44c389a613a439c897689774ce44bd416f81921b3203ec97312da0f2403e84750a7219544bc816f0cc2074c3e184390e662cac58e407d92da) (ReplayFast.packedGroup 6 0x84009861d07fe017401040858042004c30e83ff1ea20086010801280d32e4c5c68101171d008600e82e907d203cc07e802108d609dc80e8c7c80bf091421a405da70a055c1c584ba804309dc55f4013803a008400986910ca218a43198f9300ba017c02080850c5218cc348856f0af2017402f8f930ca218741a8806904e20d2c048838b0b5502467c99381085608b415c8343036501a6314863301f5017e120844722be0b441f8806880bb3e4c13680fa80430074009805f0d2218a4319863119e6490c020802100ba09cc136830f0a2e158c10b91d10571017631486912486194402e91d1010b2f9c2e2846e80bb3ea42158c7f019609c4273402180260394075861d0c521a4431982b909ce10540d9401380be18c4009901d01ce371c0c0401381723b5402f86310026158c36e8021001e017415a808480bb0244010801301724074151856300be01d489e821522ea063c581805c81231a44186405da39604d2010c61d048e104a009c01d01720104733805f0d22194430e86290c6618c4305830b05f637e46ff8dfb06c240746d480ad030e004c123866d0a520fc40668c9b0042034c04884a5243601d419b819500ba37d2048c55f1dda3e946c38df70972215c27040139bfe37e47338ed50026003c09981490abe024483d83491842361c1c28df70772242a0a4c4a500ea021419b917502f504ce2a28abf03c102e676a805f0c6233cc0cc80b9035e33d205cc1991daa1944123866d07e2106400a81b90465017e319805f0d223e7415c405f817215dc328856d02920ea402f862909ce3b541ee813307da41b412340b9803a017c2c186910ca2187431486330c620aa412580b9016a074427381b307da147c137826d00823b8c1098ee908561df45f6817a83a3017c12580bd0d2218cc15c414980be1a443148633070e0e2c1c683dd017a3b541a580fb8a2e0ae202fc6290c3a1a4431983690366121430e836f0efa017c26b841280bf1a4431986290c3a012c1b481b300be048c15c405f803a0134155865106de0da42c1862900be03ec1748f5101ce0904223831504e61af409a832081f731f497e81d10831017e02682ab0ca20f6402580fb00be03d419381491e1604d41398200895703fc888820088db0fb423692ad09850cfe065809707da0cfa237cdfd19de0414693444181ee3e4c9794321864212ea217c01d13b10f3e00e89ce874700744f5439d8a0210bc4cc43518ade15e426642e58706426c3e187bb272a257216dc5fd06d60e720f3c01d03cd082e00e89c2824b39ac4fc8e5e803b04941a885dd003a3d84172401d85b6007417b8e7b04160b642379227123d0c6e454915d0f090b6e18d801d1249049609282da873b352c78e824a86a30074493431b824a1102173c0db0bad0b9600e891685b7007449842bb81f60762150c6950c024b6a0e1d38503860b5a14fcfcb0e16289a145c9e506a6277213bc5b104860f4a12bca79202a1da211dcf8b0faa095c4d641cb93d232ac4db41a384760302028c23905ee0aea00ec541024a0b9c00e81cb13ca0a2c4ac860700a2277c00e895913ca27b417388d7034608e416d82f7030613649508904834700740d1827712f10a2e00e89ed05ce235c17e878b0f9a3a649878f6112f1072e00e89ed03460b9c46b81cb04ef0d4424141cb92f212b474f930e83474ce400e89cd03461b9400e82e711ae0b641728239034a09dc1c189b2834700744eb846f1346153491f8f9505b20b9473d868f13d9061626984d5051505de3e489708077106c10d402d8c1221d200ec02d024a1b9416c803b003a0d4406d89db12e6178c11c82f705763e2c3ea8887135900ee7b086e505b20494016803b138d058623789b8805b0494016408d863631945f981131a2500b67b082e7005a25f4372808d0b4a2742046c5dd11b60b6c11c864b034a072c2e6864d215e1c4c38887150e861d8c2c08b2d138a269c1f388930a92278c0278e93064a4c92028c5db123100b617386e505b200b411c8cd905ee39ec46790db0f9a3a6415d80db003900b601682991ec20b9c37282d90b9a250c45e85a100a225d409d817712de10f479c818509a625dc890816108560c3c0a58d6501e602320bbc5dd0c9a0f9c3048393046a3ae46a1896c80a300b47b082e70bba22f42d0882710520a644a186e505420a7c2f186470b9a19342ca87d10f9a1ccc78c85a502ee12ac1f386091126413c48c8bd512d625dc192846f07023f4429e801b0932154c3c7839d07460f941f1805103460f3c34d44ab92de3ce480184d31ff212aa2d2c0f3003900b60168441803a03cc372402d9ec20b9c2f185cd02ee1b9416c8e7b1052209c45e85a10c2a10e4220843f01f203f4079802d05e20e942c188eb08ee4b7c0f582ff061e1bea2d0c5e30f621ea43a18e81218e430c86d8f7b128623d44bb8595224249849aa4595a1b63dec17b842b256625da2bdc4d309aa1652224c64908910dc62bd8fe906e207a22cbcbad175e37821acc3591a210b9617289788b2b44844e545878ef61bdc2d2926b0321142617b80e10a1116062f383e1250e4d722bac5e70b9a08e44054571834206a445e45658b86090c19e4547a6ba3c4c9c7445d9a9a354a15fc65f0cc216542cb850508ba0afa28bc6090a5114566ea867f1b9d143603988f4889308f417783e10a1a)) (q (ReplayFast.packedGroup 6 0x342c0e38d91040a071c10492cb01920b4c06542158046342c0e38d9122222e740128d97041206dc26082150ace36540828cdf244244646cc83b11b3612341ca44c18046071c6c89009040b041466f41c7838e0c0424341c7804608146ba9111173a07ac104800123de36045b381c1038e02446c444bb9052038442544b9885612b601780311b5e376c7168bb71aca38dc0e2860f0e09129e2d48200893f008c0128977098220da243c0c9041111f612080c881ff02bc07f446f90520bdc4334395872a21ba235cba10cb511861388df088af1a9c53c436f8b0a0dbc9b944459c72313c0898ccc886b02642258a4a883f14bc98c42df85be22e220ac8ed07ff03ac26743f189ca04a48a7921487bb1d943e3845687770c1403643b78d22112c24343698ab2458a118c2311f6d0d0e2388f190d3a2bbc7d142f58cbe19842c8904482bb194c43c853108960a7c0ae807b0e3108ce05f83dd009a00642c18f571e5608cc3d7878101920b8c0c9831f09060f7423f801906d23d120e7c0a91249050e0078067039e050a168c2b321c50a862c9908c82fb05f43df425d83520bd42ad8672849b006485541bd8bbe24620b8cf190d3a115a052c1bd1e9e0eea03fcd51269e38d2029c89d085d010e0d08a592685006600c83b70c0617fc4a989d500860c1447f80531359010e2ff801913aa180c4a985f713ae010c2e485b70b4e4344468807f05b221cc77c89270f821de44e9853f0b0d01fe2ff801913aa180c4a983b70c0216dc71782cf019a0fc447f4043885e006600c8603014a010c1db85f700fe180c0b888ba8433063c4a88471054105c630185ff0bee18042f085a712b2063c4ab89111d3a1f0c3e087430ef61ed4308895509a647ac97f8ec71d6e367433d8d9b09723922052c043003216dc86886810cfa39941db86030bee01fe21e8958808717dc30186010b6e010c10d90d1019a41dc340867d060a190a021c6010c06033402185f7043601fc83b80a50d020566073805c80ff010c03f40a59eb2190a03fc6030c0203342fb821b08fe3d6404a90771b69010e2fb86030c0219f433d8019076e063c06690771ea222ec60280db12a211c45a287630f8a3a744884019876e180c2fb860107fe029400c843900fe033483b80430cfa3d440628c05192a036c47384712102406c5a240439eaa0eda00cc0a5076e180c30085b70032010c8684019814a0edc30186010032010e33e80cd1ea9006605285b7049a056400c8569036e38bc34480ef074a160c91082188033029412681591ea20ffc30185ff05a2105402191e701de05c400c825d08e21fca021c1590c0617fc02184f902e5010e2db8343014a0edc30185ff0bee180402142d1814a3cec7c985830749056605285b705a203e46024043855a056402191690a01093630180c8814b180c30080cd0bee180c20f82ad0cf61a042ff80a5049a05cc0799384849b16dc126441f8cf61a0430185ff0bee18042db8e2f230603340b982ad01490ffe30180c9082a0ffc33d83b70c0617dc17484a6882b180c2fb82ac87ff17dc1d183b7087a0edc30185f70c0203140668cc100fe0ba464a43f1a68231ea1a1c343202a0b5a1f6d0dd01e638ba1dbc6030bfe17dc30085e10b6e169c1db894f137e27042e483ed119a0fc447d8e2f05b221cc3e086f70ef6047449187790c26064470489bc87e30edc30083ed119a17dc4e085c90bfe26fc301894f0b4e0fc416c88730f861f043c385f3137a14fc2c3892287e318041f683b707fe180c300894f0bfe26fc0a981eb07da23341db85b70cfa0b3c9a082f907e2361a1ffc8cd000a0fc6170892287db18042ff89bf0c06253c2db81b107da23ec0a9854505c64194340867d1db636821f6c5b7060a43421dbc60104150ed628e851b0a3244842b583b685a703941f6832724b6119212fc04f0769014e0a9855700a5093e23883e11f461d7c3a68443081a28bc75240bda112143205bd38524de0b4c1688525037a09043024099824602dc1ff83fb043618cc05e841f0b2e02ec4f8862f0c4e182c04c84390d22371c97f824f13a610bc4dd85cf1fda10544e3424f81960ebc08d824f01a6082c2f6825f082a09c212fc49107e21db40688e810cea19c412f8756849f046c23a853909221dbc34e8ffd20be19841278928883f0ffc1fd8123016e02f41d7821b0c5e189c05d89990d2206bc4ce89a71b8e4bfc4cf85cf0b1e266c20ac0eb23a50ffe091804b08a2048c05e889701f202dc1fd83f5017601242c6841f0ed61114220911b16690fc665d8a9519610ee66838ccd021a313a1c2c20100090d6e54d81ae86a332140c74349863e0102131c47104c50d0e0db905c854323c44a689510b3e22ea02dc05b19dd007600e82a0866f007424f4321803a0d6a18ac01d27c9010600e80408153007405442e9803a2b12163c01d1ce50ad600e9106855700747a64271803a11f2137c01d18d109b600e8b4c849700744fb4247803a3f4a109c01d1229080600e869483a300744f041b9803a217a0d9c01d11b106be00e89a483330074430418f803a256a0c3c01d120d060600e891c82f700744b34157803a279a0a4c01d142d04ce00e897a81f700744da40d3803a27ba05cc01d1401024600e82e8810b007449740219daa399c1ee4013802618743148021010a024423082c68123) (ReplayFast.packedGroup 6 0x18140b9827108b61d8c3e28ffb129623dc6be89a084130cec1e7833b032609c40ee81b105c648d401c82ad036a1514013833b06fa064c104899b12a2271c29c8ffb0bd21f0c3e087330ef618541308d17091a37941d0858300de4bca130c1b105c61102104c043133623f44e38aa913550776100833b032609c473741d581e24bca05acfd7071e4ca418e8f2480c7121480a8063186634bc05382cb02960fe409a83bc814f018c5fc4023a02a182c0f59009222211dc80380b5019618bc31981d518663b8c0ee80231696082419782231b46321c6dc8dbf174a35d413080a68047008c5e28d188447088c376901305a639747228d091bcd0b4e35883551ca107561048daf1a66389c5db8e37178a005c3584003a00e086c05a9009202a4444242843905d6158c03a81d50c5e0d7c2c485431af63b7412f80f30005097e3f688d111a6232c0d988c90b9e40f20eac2eb08b906062428181031729f47a44181890a2ff20bec0830aa21dd419a814104bd05be2e485cd030104461388c6e81a34e045eb8110804703540688023156a27ec63841139c66312c0898cc682232fd4633410b8ae60842083ce390222313a04fcc8b19ca043460b40058cfe0012036c48316d9019e0b483b51cea44843ac83450afe16bc2f8836680b30fa420a4047808e0cc420040399df2019c17481b5162a00e45da8ffd00b240f423a83c90f861eec3e284390e763d0c34f91631d46124c19c80870236041c0818f8311ce02a494b80cb03b203cc64e403980ce0ba40da806d01524b3401c91451eca07547b580db0a663b943dd8eb3221a3c1c2b484a5033e062c928891080db2c544738383013e0ba423881b500da3fd47b5409f85d206d458a88e70a86019c2b084710326027c1cd90dd056e036c16c8ff3279d027e04f88e680cf042c9848ef904020ba40da811d0b1e239c03f86a900cd042e9848ef905d206d458a810b054e2ed2085cb1526123be410082e90a86042c4738651228645041c381e70d520c3498b84a11862022c783410b88a611c473740a985b20d2204fcf0705d211c42298b150432167c459829911ad01b617480a905ba3b6202cc2e908ea01b402c88e680db0ba49d282e908ea1574783850b0a7210e404f806d0b92421477987c30f76168c3998f4302fa4cec32b850d064a036c0db8305162e0b5a036c2e90a72142c2ae8f0706861bf423a83c904ea3fac49685d114ee4e44779850d0f76168c021830500da3d0c0a68657020209ac4ac409f87920ba429c827505d2070c2e893910f763d0c082865680b30f242ae8f070a0e142c1bf82e90a7219140b7811d099224b42e8865b207a1f0c3dd87c508721cec34f8493023601644ac86ad080a042c1e040599e0e0ba429c8a770a1a010c04f83050aee01620b7c3c90a724b64182804103a610e40b742d1a18e252a167c4831e350af62388676856312246f8429185ae0b3c07782f0850f257c4b1847302f509fe11a85af0f4a4aac26d41e5812e3de488881e4816f039c05b847e84eb0d0c7a042539d3a2492110c2e306b907a607081e8842b0bdc2a3420f88e2094a004c5510011073e02081ce840b0c1428741f983f2410204fc09f049900060008cf883d33b0415e85051d85071e110830c83871d0404240118b8609d2004c0110011031e05980c682db193c3a940d78a86196205bd183247202dc1a280d682d71dcc85f414388e6433c3b18fd081b3191474e86ad0f7502be23882dd05a1019e186806680ff039c4c34067890a38e2027c47b0c0203241e8404380323caa01ec3e1212d00d641e807e80673e0c5a28998806344041d1402f809e16fa011c0d501b23522001cc9f1bfa042469340018412008c001816b202a43bc1408d8b0956008c104800302d60a0404b800f012a01240b6912f04fe417480a82d701960094000842308563882000c0230412000c0b58281012e003c04a804902da44bc80a827f20ba0b5c143825b019600bc0008439007a444421683a7098e050c25c4003890e000c01880f323f100c6243804324f611ba001c067000210e41048023090e0a1c0b18033056210b410680150632024c05a91c90806010c93d8169000600c486f846d096600d424f82f701c2227a01accfd0e46340a019c02f090e008c106820900ce100c021927b02d209fc12d8001006a00cc0088063038611b40579133093e0bdc44f80e119d20a4468240af804a12ec67f406781960822021c023090e05a410680251c42010c1a6834f00964992021c023090e05a4012820d1c423ba4597825b041e00bc0008439007a444420180430022019c8998c790959010e70f8001000600c40f48e270e4638ca017c023239a0822000c02304120094000802f086e44645a3402f8412008c000828704fe44440178031006a00cc5b08bc9093a38fc61a8e608003008c01e911104120004019802502d607ac021918b1b862f2405793f51ad502be1048025006600040119111007a05ac0f580432316370c5e488a903821baa021cdb917861bac0e081c51152359a011c1c721de008c10481c7202a337c7f480cb0046342c10480251b2e10746cd8d99091a008c68581c7015e2e7406d8209010e0cfc082802315d200c43fb8199107e208c425855d0706010a0e3c0230412071c10291f719be032c064846d21be12ea102c2150046)))) (q (q (q (ReplayFast.packedGroup 6 0x1f648f8cb5035d01ae2c5858d0a7e457200cc01901d60ad400c90e124e20ab401c835102da0be4870927100d647440648b9704da137a035c07d01924d4c0474019856a00648709271055a00e406480ff1185006615a800502aa00648fc82b7055a00e406482711a2e37640848c9280330ad40aa801900d60a4c15a806b246a14bc12080e302aa460c00a800500321584345847f07de4424213849d064501ae0aa9015055a00e4035416d91de061c17088ae82ab0ad41818039055a0c141658053003244240aa826d01920b54167923682ab032416a85991ab64dba0a0c543076504d60fa81ed03e6296c3c84131874a3f7413c412993b60bf44a940f7861e111c18840f181b64f3a06ac0c5061d03460da865c818b158c11481c71f5502ce1ef8ffe814b090416b93850149027e83f93492171023607083e10bce08f422480c505de431437e874b081d01ce002820080bb06d432f404f81c201cc125404d85ba073a025c2292641011e8448f7d1ff90016002804b0d02449c33e85ff0c0217dc30185b70b4e0fa42b0804d019a119c758904d0a3614bc1b7833d23ba03cc09a8c33008d0136002804b0d0219f430085f707d240fc8dd8c0b08c9012e00286010bee169c1f48561009a013c83b840101d6012a027c04f000a180430180cd0bee02a415680390d75013e02680050c02180c2d3864f019a17dc2b0804f0cf6017407991d303aa1b6202ec3e920ee1004077804a809f03cc7c2404d800a006430185ff0bee16dc29f804d1f0a0c9c05482ad0072375404880f5103605040bc404d800a14fc00c86010c06193c06685f70cf601343f58091008e0dc40ea816c809b001429f86010c06193c06685f70ac2229402682ad007203e4046404d800a180430180cd0bee011e05482ad00720134075809e80370fa42ef83930a7e007412282c900360e341d440058c9e0fa400285df0726017c002864f07d2177c1c9804f0a7e0d4c2b0805d008e032c0688329160a02a4156803909ee472405940478bbe0fa41b2824301ca118c16080471f921142068c0410c9e017433f83e9000a177c1c9853f0ac20ca48e981d5009e328c1a983e910e200e446180b381f2027a02ec04f000a017432783e90bbe0e4c1a985610d163d5c2b292f91d620c9c92a8ca302520c24096813112c221c4054803923d615fc2be841f2222024c0598ba90436374c6e883970739013e32783e9000a177c1c9847b0aca4954094804e80bb4b340fc404d81960ab401c8cec80973d948e9851b07163e4c196400581ee017406d80e701ca03cc054804b064e11ec06580048097158407b805d01e602a407883e90c9e012c2018f5322d611ec8fa8ea905d614bc06891ef019227ec0ba804d04fa49ec95e851324fe4bcc118849d202a13ac8df858318120e7c1ac8b7f0a2a0d5c63180d51ae6384a068c2eb07d2193c36683fd112621c401c8514809b47d4297847b0ac245ac32780c913f605d413e92bd026a052c18d804d1fb1012e07b805d01e6032c07280e701b602a4002c0051d960344803922103ca086c4298864800b02a41f480f700ba03cc065804b000a1192025c56108c61a2c90580a91b66401c0aa92211866012c0248dc7068e13ea02ec0f70ac2193c8e991bd07a6146c1c6847b0196017433f82e881670b0c1a5812d01220a3c184405d80ba07bc36c8091012e02cc3fd42e98196193c5dd81d58a3602cc10440f78ac203ac7b291d301f203dc8de8f930a360e2c18f8ccb08f60cb40658099163a2c5c7c98f9d0246292c56481d50cfe0a32094c3f109ca384495f853f222604a42ff81bd0f721cb4821867f26090b4e0da865a805300a48e88c04859f0e941788577042109e61d286bd05e109862bb8494845f08046ab42099fba2b22102c20108ad075605882b5012200e404f418b8902060209fc2e3027d06060c58bfc827f06c40ea80eb036208c400e86530afe08bc09f8181040a21e42ec8010840b1a4415c4181882e032a09fc22f003a06c4118813f0452007477e80eb01ce038c34882050c3a082412082451ada0b3c0c04209803a1874314856f075a064c07586910ca619b413c82b909c6068a102c2290ca600742bf869122924a9c25b84f083bb08a4147932d00ea3b9a0b9c4a10452107c7ee835e816f151404a84951a5d00760d882e3046215140ee801d1fae009a00ec1dd003a08a4102401d803a07740d882e3246a0ab401c80b7136649dc48240b785a6082400e81dd03620b8c91a82ad00720cec136847f1d1a460c05b826102e628344878d7d12c90b4e0ee81b105c648d4156803903260c62104c3a3003b07740d882e3246a0ab401c8545004e08c4104801d00863f5c60f80fb0116061a00ec1b105c648d415680390a8a009c118801d1fae09b4091806b8192023200ec2e903620b8c91a82ad00721514013833b0462064c00e824d012a0b4c67482cb1cb201ac3a783ef0b650ba60d882e3246a0ab401c833b0462033423f824d012a048c91b420983ba06c41719235055a00e419d8193041211fc19d82e886330cec230420983ba06c41719235055a00e419d819308c208240ee81b105c648d415680390676064c13082e984e237b2169cc1b021a032464a4261836a07740d882e3246a0ab401c8545004e0cec1be85610462064c7eb826d1d1a460c03e8fab01b6) (ReplayFast.packedGroup 6 0xa47a5801d12e1012614a8339007a10f42f3860b08061044061811100f6020c01c800509aa272c2ff85430ac2193c024857b02ce28a414681bf078d00f621e85e7007a11c409890c90ea21f12098c03d0886134c2e48fed00c23fe4238843d0bce182c20187510f8a438c235801d135e0134098416f89ca213c82191f2807b05bc21e85e70c16100c002818f066e4204046803d0e961d2409980610dea1ea403c81b30032021401c8a230b9a05e430b416f88061584002815b809211fc738401985b2006209fc645031904c60028971049e25ba089c3d913e504468218d7107b20eba085c039055a34741588dea81fb0e94136859881ef0f6c2cc406ba416001423f4069800a271a024c005047e0c1c181800505d601a4035804901ee03f41e7892511fa26e42e487dd2482179c29a82710a6614ec3d589c9055e233a07ec063041602142ba818681ef091c0998971122e25bc0b7847105660f842f382a500ba0a843d986af0492185203ec2630fc21f7c03e88cc80d301a4035c3a3139a25e44eb804d027901a6024843d12de26e41058063809a083a024c973138e23fc4dd8575124d005e23f920b024602c406583ff13290006001807908fe018c07e90430bb2482c02480f7036e07ac2238a910ca603241ff86db05724ffc8888131058611dc670806911a20e4c0e28a09002e3384000858b00d6150c57880608003000430e8619179637cc11140fd80c6176423f80030802012690585d90ca616d415c82c501961b6c1fb80fd009209840858636809301241d7806080c7000c23f920b00c60ffc20540638bb2111c06483ff1809012607e8bbc80531fcc1e74003813201e4001847f005201240658d568093482c32982cd02224ffc80a900724420834104858d0ed60124771861f2252018a088c2cd058a482c2ec80cb089e02646d980531bba016c5d581110ac60c0410b8a4d2396237441c9236822317641fa80f680b708b41b98fbb062100a623f80cb005202640c04029819611fc014800323ee1172001c47f019618bc02d80031f26048c7ce91d11b8e008e8bd82710225000e3488c050316000c011405b889e1a4423f86530196189c30d805b07ea126c07b8393045a056c6b7811080b718bc313861b0d223e4c09191cf1f3a371c8bd806100b60fcc5de405ba3a23e748e78f9300f2016c21c849b01ee2a4413d807504bd016e32983f509360e4c1618d6f193e33bc02d810d23a2309208bc9d108e2034a05bc42f1376249c55e89c680f3007403c80b5a4160edc23f407983be06c41718231016e120c03c8d6f200e048c064818080f3077c0c981b105c608c42a289370452149c151811704423f5c03c86db016a033205bd01f09e204fc05b41df83620b8c118801d0482407c09f82da801b45cc33882d9056a1f4404184190e8600348bf41cf81c238ac49340e381c645520e5c93d1371071e10e8186835f04cc0428041202d06267fc8ff709a6055c13785ba82f345440e84107a3a2041a0bac47112fa0c544f18a8f0f763d0c759845882db11c40b68353007e25f449888db115214ec0d2909b1dc6072c3e1416d856a158c0f5845302da077c348920b1d960bac0f4850d1286245c4ba88bd00c208dc26d87a50a86134c14a847f0df24cd431f822b082d05b64be893111b6278c512909a82d71a44097810482ab11c418a9091126104be0aa8a1d02d6431c0978b5b128505ae3e68f0902e2018416c92c5056905564be8315027b03842388227057d04be50e93a2823f11c408482eb05fa047c09780db027e3c3c3b187c505ea0b648fc8350825f49bc86f82d91c82253208fc4710f9a1dcc0b880db05b249ba084c1b708e2158c8e3867700c21f343b98543073605c406d935e820b1a444e889c7020a1f3434e8925079e174446f89711d3a3ff446789fd00c104168638f7b1ebd02ce12884470166018207fcf7b02ad038e082906a8173082c80183ce815f0dfc1c080b881270b6402183050d220a2400c406180c206ba03ec4710b9202bc21e808d088610343f28491091e0d540c4811e80c301844d3807d12d600144cd8271012623dc1ad8e82812701844d3899d00fa25ac002899b04c6232404989a30d22077c097409380c2269c002899b00fa25ac4ce835b041d01f60308093134e038c002804304e2247c348899d0ba200743f8807d02120f743dd87031e860eec4cb814d1de64f3c2cd85a301b6437c4a58eab04ca043c1344093933a024c071c061134e00144cd409391ee018404989a711921584171801d0362151411892c11d961a444a582eb01c6087c11985852022134c4d081fd132d038e5f483772605024e238859f132d01860718061035e232404988f681c701840d780e31192252c86387cd0d3a3a7448f40e381fe038c86f8b5b01b6039c03081af0fe209c44cd875b134103fe0718061027a087407f87bb1d023dec4d0413d80c206bc03e813d0f763a04168413d8fe20342049d245123d018607182e3036208c4337833b0a8a00743298155094247e411490b700c20eac05b813f1d1a024c09e89830efa3b9a05bc22905c6194c25083ab23f206c4118801d0fd602dc526898282ab19bc071833b035e24dc06d899b04e205ac47b410980fa424487888b481ff06bc0da81af00fa21cc46440e392d60bdc0d7896b115a247a047c9fb05e1)) (q (ReplayFast.packedGroup 6 0x9c4e690850f861ccc757806f0f8a1a7c3dd8eb30f821bdc1e485c909260134492823901c6233c1cc828e806300240308539000a09c401289ab004e273484287c30e664cec192873b0b92422481e88fd087200be58b83ec804b00240308027000a00f40178025136626bc2e490850f821eec7a1803100f2232c00c89211ffe168c67b4031801201840138025136642143dd8f43006500960048061007a1ccc555873b275e14e4013800504e200c41e4933b1d5e01242e4908504ea3bcc3e087bb07ca0f8c37b8f430cae070c0128b2d0179009602a80a30792001403c801902063a8c1e08555004a2cdc3948b190d3204e40384049801201840028271007a00bc9d7802713be125c2e7804912f201e446b892d0032257484d86ef120a1f0406d90dd046a33da024c009004e00f401789df0b9e125c030800504e21ccc29c8eaf00de286c48280e104c61bbc46b82d9054500f60048061004e001413887610f8642144d98ea11f4500be01485df086614fc2518009275e018429c8645004e001413887330e7600bc4d983c926763abc192884f096a0a2c09684990aaa0efc02b83c3148a026c39086b500e207048c0402f8052177c219800900c214e40028271210a1eec7a1803d07924e9413a843f005d00f60048061210a1eec7a187c1004e00f44a685df0a7e24842c3801905ba00744b6403d805200240308eff00672cb44b6402f8bbe14fc2518539091a483c7de8fff0cae0c941f1900b096a0cac66a872103824a52014c009004e001413880610062082c4218845137226a44e086450a724ebc1e485c9210a0d0c779933104ea3fac3e187c10f761e0c3d585a307ca0f8c21d87330dee3d0c9028eaf00660c9402a8029137a0cac29f85df2016213c38e84d3137e1a5c9458555024e12fa014c9230146082c4e085c9108a210c014893f0c2646a426e883280531584002815b0239009e090806a80130024348806b013a0a7a004c031000a009c0be801d005200244dc89a9137a25bc238838321921eec7a18f808013009c00e8029005e020c0be854307221584002864f114a00f402e920d0012012416c80e923ce3e4c09540498a66125c40f8ee50f861eec39d8f431d6601244b8896d11ea20a4238879d20fe42a48ac808b279e06ac0d383cd062e0f945c292af23a9012609e804905e623f202ec00505d601740268ee50f763d0c759804880bb00144b8896d11ea11c40458f3704da3132024c459124a42f447e403d93be27240318974805f1804041811302fa150c327829b04520a3c0d684a11dce0e240b99329032e19a410891c922360fe407e4029804e020c00e817d000a0f3c1d180fb03a204cc0428029258a0a6c14782d905d60c1c09b80e1031e0644379907c805304cc0dc8199000a0f3c75f8186804f0e44018802701f6082c03d81d10052061c00283cf070619240d98537092e06842ae8e870e6e1e443bb83a3010a3a4c3da8207215100a603d81d101f60e8c0d9802900860eec128808500721de4017816502ad00a61d1807b03a2172c09982b5000a0f3c07081b300f607441c180290e221c543b1845f0b4633dc0424029800a0f3c070906b0109009e0188005007a172401389b9119e01ec29d89c9009200144d5802911fa233c29d807b04a2024c49280d112a24fec3e086f7032100a6002807b1392233c29d81a10aba249401480d127f629543e18d2506fa1b8419281cd00de46b2024c971102e19745128924804f009c465804904c625b2024c027119600f401889a900f626bc02488f903421724238909f0f821bdc3e186e10e861eec29d86010c8a150c2b080050c9e229400c8921039a1ed45118e931f9a01bc4d88219064a087c8d6831b06060df409a842480931724238909f0f821bdc131896d04a2024c4908a231299009e238803d0b9200c41c18027119a14ec2cf909f068623ec3dd874b0ede1eac7a1845b01b6012403e896e804f0e0c238803d0b92017403d846b0f763d0c22d80db004e012407088bc804f036c03d88d30706150c2b0864f115e157409f819f0ae2009c0fb88a51e6e022c16b867f189901ee2ef8ff90eea3354219405d87ce0e0c238803d0b9214ec2cf909f06863bcc3dd87ab0b36168c7a1904f08b6036c01e85c908e2427c3e086f70f861d0c131805d11ea240400c88ef13fe1ed401c89030606029202ec6f7009225d448b893f09b6061401c40498a8615841cd90dc807b150c2b08005139a26cc46b847104c625e4496909b05ca1eec4828f43073603c486e4031800a100c01e806b07462734238804900c201ec4d984ef0ec61f1486489df02fa00c402e407b807a0014201806b139a0e8c03c88d7036a14ec8b789b2809300f4002840300d6273480187630f8a0e8c29c847105a500f601e804900f6018408884d3087a179c00283cf1392184481087b113964a444d54111800a3fe44e4407b807a001403d83ce809300f400283cf0092018403dc4c91355012601e8005079e14cc2e5843d0bce182c02484d300f5012601e8005087a04444e58049257d044600284bd1355012601e8005079e14cc2e5843d0bce182c024807b80f61842024c03d000a135402492831395012601e8005079e14cc2e5843d0bce182c024861500f701ec3d54049807a00141e785330b96182c024874b00f71a7432e8029879e) (ReplayFast.packedGroup 6 0x1744004804700c2064c46d4037800a174400482ed006e018423a8ffd0fba1f0c9a68988806f00141768037131223a4920853302fa281201bc00506260bb40458037090630bc80a90ef106900de002808b001219442eb838701b640546168c310066231c210808301ad00ce045855d0a6a490416e870f0e6e140c24583c2804f001c006c0051211001e2e8800911be001c01390c70f9a1a747fe8061001a23d40c991451161003600485d111be001c01390c70f9a1a747fe80610bde00345fb80050012174486387cd0d3a3ff403087d30d921f3c3bd82fd11be230445f83130bae022c06d9015185e04546168485091213cc615844b1189003600485d11ffa018446f81930ab625c40be819324a64bc419289750a660032013c005001222ec01982ff21761f343e9869d0d923ff40308193128e0c4c4a285d724a6022c06d9015022a30b424483fb1855001e00488df0ba211c4003803305fe42ec3e6869d004e196a019c8bb11ea23cc0c982a700c1001e2e8858f08e2237c2f782fd046e4db48639099214a13fc82a83c5151a01843e680db08aa13f429983e30dfe05c416c800711ea064c89d854911a5001e06f80dd01b600cc003849302362282003d0c70fa21b9c17e8007015a02840fd4007a18e1f44373823705fa17bc003803703f607fc0a78224806f08dc081810d0922099c3db8361052e2b5a003d32f0dda1bc43a383d5006e0d84003849102a20404135403385fa13d47c885ef11c22da433c90a9029e054c1e583cd06821c6c1124031800a0c3432885630fce3eac88881dc8057158c025402982fa0a6a004c0050052276c01589c7006200244eb85e321b61f3c37f803313760f844d6855907061e7c10a80db12e6437c4a986e3124d00ce00280090056271c4ed842f0062275c86d8f0900c21f3434e87cf0ef6178c2e4802907ce413c4e98ee505b24b14029400980560022018c00513b600c417b89728063001401589c7085e00a403c8053124e10c409480db04a238ac030402b800a276c01582f70862039c4b9402b800a10bc49385d113b600a4054803122c225cc11c802b16b609dc4ea80db0aa617ac38b8050805700144ed842f0056275a018c005015219444ed842f12a600c419d869300fe056418f87f1058634c443c89d6806300144a9892713b610bc5538972805300144ed88ff085e249c0148973047624ca014c005124e00a44ed88ff085e0cec92288d0805f17ec22582770bb203241b64029800a0024100842f138e276c47f82ff217e1f4424189ad1c722ddc1c1895d00520c3a004c60b001100a603c88d0801300144eb8009005201e446880530002479c2408927016e01848a989d3029604ec07c8d5e805300a44e38973137614244934029800a276a004c00513ae21244ed800900520aac0048029138e39ec4b94029800a14c40ae896902f604a401389631226018414381430ba207c2004c5d90bf60024329807910f209140ae81a3003300fc2768195268900264b989c7001200140a482ab1cf500260028927154e276a002c0050012006405a89d68033006420180090ac200140178009000a271c00c8009011a25cc01485c900320f84004800500f2234449380d90c16096c15680390032100c002847f161900be0ad8952803300640048926803300244dd80290b9a00240028019047200c44e380e125de0b7c01788d0806300a400c85cd04720b740048561000a193c4e388ff01c20b7c468802f20760bac40d81cf089a0182017c0090a7214cc030817d13a500663058009009200bc3058019006600c41f380290b9a00242b0864f11a221cc3e086ff11fe0c141268043077626b40a6803d12a6019c1b18eff13aa4a144e9403d8c16006401485e9053208dc01e826504d201840878e2a806700240344031801200144e380290c1600c40198060809300744b9403d846e0a6401485cd0c16006403d8ba121d61972019c009000a00bc03c801900f623444e981a1033626b2018c009135a00a4239800912e6002400280790b3e2342017c00912e500a6004842e804f14e4299853b00c225540be88ba804b177c0b74009800a002403082710052180401283cf01f600c403c81b3010a14f4013832526761cc439787271e861cd474986572112074406d81870a7e06f486e80430f320eea013c00900c20094002803100f206cc29e83cf0c9202bc07d82710066009c0c381a121121cdc78c93931d0d009e01280290c0200c4042800900c203ec1e48005004e0e8c1388305049a00bc21c841b091e0a4c3b88479031d00ce018802501f6002401383a3000a0f3c03085550aba055c0c3821d005e063c01c84390bd201da018c00900c2009407d83c9000a0f3c057802907ce09c42b0864f026600c40278f830ec21d943b187330e763e2c019933b1d5e0c94037803d0a1615540a28157031e1eb4183806724f500f639d8561077e0f0c19c8087007a06940d9828f04524c842588f24807b00141e7864909a24a3c0e8803d02ad00ce28284fd0a7a05141e181b3031e021c11484b08063009409980fb001201841e48187000a0f3c0428239013d00960048027000a09c403086450a7200944e689ab210a0dfc3e1873326760c940188971006623f42ae81a9027e4a3c4e489cb007b177c4274033800a009401889710012018413889ab0a72))) (q (q (ReplayFast.packedGroup 6 0x2140ab80ff0266174c2f587d10f9e1f4c11c885b0f0e1b2425783df0b761cf41058339029a3d140618055030e00ac996808705d6038408c40558e0201540c7406f80f20024238816b00de3dec3e6869d02e2417c026897480df277449589771c76240a033c00900ce2e84238829d0cb61eec7408f7b13ba24ac26d88d480db04141e789c9124a272c14e88fd0a66154c4a0870112e22544329807904821fcc43c81ca80cf07440d9808504aa03fa022d1c7005b3d2c4b84021855217642a18407263e01b4009863300ce0084016804506660dec81c8824805b150c98f83eb069602042958d4f005a02ec01d83a480db150c16d858501024492035c2a90c6218d41b5806b0c62075c27685fd001618d42ec81e30182015c01d406b8a86101c07b8081224a25fa034c17700a1019e2ec8408800b001408b4065800a03b2031c00502e90176002815480b700140974059800a01fa02bc00500b101560028a3080a700144c34051800a2742027c0052345012e00282fa809300142154043800a121201fc005040100f6002830a807700142404039800a120a01ac00512f9009e00289c480470014069401d800a24c200dc00511b5003e00289e2801700540eb800900163774178837500ca00f2005cf9d002a002c004844b0249002e065801b002a002c0078f9d00122b2409280050006048c8e8830d0045003e0058327001e472400e400b802a17f400585650825002e00d80150012009c21a8f9d239e16347358ac909d244a40a0806100160582013c0150bfa176400a80990c75006e00a801b1f2600246ee80bf05b500860b38ee2803b001422290790771006e00a829f000a005400485d9019a3e4c1788ddd08ba0dd402d4015800a008401384850ca208040048039006a00ec00e80430a3614bc291838d0716075401f8bbb083610a40858281002a006c26581ba80870014010803523f900fe002803b006a00e410082d708fa1da201dc005006a00e401380210ca2080400481e7007e0754250830f085602547f482570076072201fc005177603540bf4035800a00e401380210ca2080400480e701ca118c0f384a1061e10ac04b8205006900e600280210072039c0778041070900e601080f9000a0e140448040804f009c5168020804f00140108201004e19046da803901ce0c3c06281e6807346f40104027800a0084100802727fe08248e980e7014d009e3bf8f51201208240534021800a08040048483007200fc01380430041009e002803f007208042418009004e010e9108ddc807f001401c8201090600f63208d530cce00245bc808e807300e4002803d04023e4c7ce8ac8807b45ec0914039800a3e7424191cf000a080472f8061179e0e5c7354027800a08042418d0716f2354c0818c4f22224ffc10483210a8608440a04021800a08043bf81071a0d007e002812f0011001e002800705c214ec0e08009003e018423a909b0f861eec3e2873b1d023acc34f802101220e1401380290f7a038c4be4029800a26da013c4750ba2237c9238f7b20c625dc5ad89448043001c00f8061001211d484d87c50d3e1eec74087c30e760b8429d85d10042491c7bd9063129a08744d84021800a06dc003801f00c2002423a909b0f861ccc170853b0ba226dc010903d04024c2421c916106020904241829080430014004806108ea26dc3de933b207a046c1928439163a001424183790001007e002800705c214ec0e085d11d3a1eec740801f01220e1401088df248e3dec4bb8b5b23463cf44a24021800a001c17081c1003e02441c285d1001225f40b6823905be0b9c4e8401f800a001c74e87bb1e86150c2b182e10a76002432986930b7e09441cd837d003e2744238879b261221e44e2401f8ba2491c4a8852d1299001e2e88009003e00a4013806104a2001a00fc005035a0024010932d0056007c0c986dd061a00f401c8285000a064c186854500da08440ed403d800a06b436e819308e2274446f8970807300140d686dd09064cb40c982291e0200ac2a28563007e00e4637900718ba051a01cc545007200f201fc0b116da031a01ec0050fde08bc108807480734444910854a804308a40d680211f56007c780817d1dcd008600280092222083401c86510906148491091d1004100e600285630fd61f9c0ee82008043001432884831b15007e03080090ba200e40d6822908ea00f4979828f026e0bac010803f0056007c16c80050a72174400484750cc61eec7a187c10dee00e412c85a304723ffc0218981054e264a021c005005608a48fe820904ee080200fc0050a721744004847505b2198c3dd8eb31e861f0c3a185450452158c0d680db01de401c9108657202e1b5c1af820109a618bc03a84a9074a007c4c6403f800a15142b181ad02be05a40b1820d19a23b9c01f80ef16c6007c241403f800a08a42b181d9132a3e742418d2f00ea01ca01ec0050452158c01081ad22224b947d580c5050609cc01e80f5057500f600285450452158c0d681e11dce4b8c1008075019e1e32010c005061a08a47d5932d22220a3c7738ec70a9e43fc27280210fce3b4c2534039804e00de19d8078804f001446582a711b5001e00280070012009c0c991451176233c46d82fd0211009e00380270053001445e88df11b5009e002830d0051001e0028007136e00140038027006e) (ReplayFast.packedGroup 5 0xfc1098183079e063c0c3923b006206ca007c041079d001e005803f002600042fd84c50896104c13b857d0aca118c07580068007003c099800f00120014001804f09ea1d8c5968e7b01c2084c03082d9056a11a49628186801f000c0278009000a002c01f8a1d057a471c3e680610d3a454c86489748007002c01f84530056002400280010006007c02491c700c2008426240038012001416384f50ec6002c01f8453005600042628021002a0182000c00100060014007820b02661424042400f802e00041e740038002005c002800b007e002410585ed0006061c0078055218e063a007c3cf04160f842ec86470fa21f3c3e687871e3202e40598061031e06240e885f50109000e0028001041617b400b807903660f3c005803f0012156c0d086710fa21f343c38f19017201840c481d1092e14dc3ce80fa8003002c01f8017000a000400180791372041447e88cf0bda156c33887cd0d3a094a001c009001e018423a8001002e0014005803f1372041400180450085003e0008017005a002c01f91530002005c002810511fa25c477889c8800704140344001801600fc2ec801700560014004847100060184000801b001e012c0108a35089e00741018018803b0b6415a83d70339003e0078017001211c401d8e32801f005c0048005001600fc01580010036000c030915308e21764175803d09ea0af401087cd146a1a7421c905f137a17b43a84001801211c400b800b000200fa001c0050012002c7f58f090ce2156c8e38f7b003a000c08f89028007005c005803f001200148e3801d0006194c7f584710bb200ac2fc8ee3001e18f401183df0155008e14e8e8e803b005c024801b801600fc00f810480334dc44b74017802e019403040178016002400b84750152435c3dd8e8100b214e41c88005007e015c2ce90c7217e3dec21c88f512ee074c5ad8c82802f082c02c8005058e14443e68e9900a6036c0d7400f8bf20092006c2eb02b1001e004885301e6474a002c023001600fc004800700a20014014800d0ca601e400d801d002e01847f680270bb2112c2fd8879048a09fc00c800e802f00240038005001600fc006815d0003000c00b8000801b0024003800500a2008c005803f00b600d402e800d1cee1eea014c0230ba20072003c01d0052002401185d1000e003402380611eca451406d8035009200cc7624043a1ae24343dd805112e2097447e4015965a04ca005c0150086002a00ac009002a289c7e5806b053d01560118671158e156c0e38156805700240158051004611c427684d3001e007426d801b00f2018a015c61909d213b431784d300da019c03c806f03a2)) (q (ReplayFast.packedGroup 3 0x194c2ec844b10f2004401c8ae0800b000c0068003000200140058531007d0016000800322860184005803f0bf60014004800708ea14e400790f30b8e017c294400f800e002400280010006450c030803706a225349e586e91e79001e0c78009000a0004001914300c2002c01f90c70fa21cec07d8369067224ec00180e70002002c017803e8007000c0078007008225c2003c00f000e0014000800b007e005400989170ba2131427684e912ea25dc2998e3c802b003c0018970801f001c0018009000a000417b804d1d2222b42ce80db0f764f2c03091411249001e001800f002a001c1e74015801600140998003001e) (ReplayFast.packedGroup 0 0xb000a00fc01580010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26546 : (runProg 6 (evenMask 217) (s26546,get4 s26546 0) p26546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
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
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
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
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h74 h78 h79 h96 h103 h106 h110 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s26546 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4228 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1158,(R Z5730 u103 103),Z1158,Z1158⟩,⟨(R (R u106 Z2183 106) u110 110),Z6944,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z3037 121),(R Z7740 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4532 u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1384,(R Z6222 u47 47),Z1384,Z1384⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7224 u47 47),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3256⟩,⟨⟨(R u15 Z706 15),(R (R Z5241 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1590,Z6494,Z1590,Z1590⟩,⟨(R u53 Z2723 53),(R Z7385 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3577⟩,⟨⟨(R u4 Z984 4),(R Z5534 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z6725,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2904 120),(R Z7585 u47 47),(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4344 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1203 u32 32),Z5970,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2228,Z6992,Z2228,Z2228⟩,⟨Z3087,(R Z7779 u47 47),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z341 4),(R Z4652 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1410,Z6302,Z1410,Z1410⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7256 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3339⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1703 65),(R Z6558 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2743 117),Z7447,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3635⟩,⟨⟨(R u53 Z1027 53),(R (R Z5593 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1948,Z6823,Z1948,Z1948⟩,⟨(R u57 Z2927 57),(R (R Z7631 u47 47) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1274 121),Z6034,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,(R Z7023 u110 110),Z2261,Z2261⟩,⟨Z3104,(R (R Z7812 u47 47) u110 110),Z3104,Z3104⟩⟩,⟨⟨(R u1 Z398 1),Z5107,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,Z6358,Z1473,Z1473⟩,⟨Z2639,(R Z7284 u47 47),Z2639,Z2639⟩,Z3422⟩,⟨⟨Z897,(R Z5409 u90 90),Z897,Z897⟩,⟨Z1789,Z6634,Z1789,Z1789⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7473 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3690⟩,⟨⟨Z1076,(R (R Z5622 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1999 u47 47),(R Z6862 u64 64),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2943 121),(R Z7677 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4463 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1349,(R Z6097 u64 64),Z1349,Z1349⟩,⟨Z2334,(R Z7185 u47 47),Z2334,Z2334⟩,⟨(R Z3182 u64 64),(R (R Z7843 u47 47) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z5135,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1518,Z6422,Z1518,Z1518⟩,⟨(R Z2691 u56 56),(R Z7340 u47 47),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3531⟩,⟨⟨Z952,(R Z5462 u103 103),Z952,Z952⟩,⟨(R u4 Z1836 4),(R Z6680 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7530 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3738⟩,⟨⟨Z1124,(R (R Z5641 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z6914 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,(R Z7708 u110 110),Z2999,Z2999⟩,(R (R Z4139 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R Z5817 u112 112),Z1167,Z1167⟩,⟨Z2204,Z6961,Z2204,Z2204⟩,⟨(R u121 Z3041 121),(R Z7755 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z290 15),Z4592,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1388,Z6234,Z1388,Z1388⟩,⟨Z2467,(R Z7237 u64 64),Z2467,Z2467⟩,Z3261⟩,⟨⟨(R u15 Z711 15),(R (R Z5246 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6514,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u53 Z2728 53),(R Z7408 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3586⟩,⟨⟨(R u4 Z990 4),(R Z5541 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6758,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2908 120),(R Z7594 u47 47),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4371 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u120 Z1212 120),Z5986,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2234,Z7003,Z2234,Z2234⟩,⟨Z3091,(R Z7786 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u4 Z351 4),Z4683,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1429,Z6318,Z1429,Z1429⟩,⟨Z2582,(R Z7262 u47 47),Z2582,Z2582⟩,Z3353⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z6568 u64 64),Z1735,Z1735⟩,⟨(R u117 Z2748 117),Z7451,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3644⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,Z6829,Z1963,Z1963⟩,⟨(R u121 Z2931 121),Z7643,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4437 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1289,Z6050,Z1289,Z1289⟩,⟨(R u106 Z2270 106),(R Z7030 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7824 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u79 79),(R (R Z5115 u32 32) u96 96),(R (R (R Z540 u73 73) u76 76) u79 79),(R (R (R Z540 u73 73) u76 76) u79 79)⟩,⟨Z1484,Z6374,Z1484,Z1484⟩,⟨Z2659,(R (R Z7289 u64 64) u110 110),Z2659,Z2659⟩,Z3465⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5424 u112 112),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R Z1814 u103 103),Z6646,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2785 117),(R Z7480 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3716⟩,⟨⟨Z1093,(R (R Z5626 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2032,(R Z6875 u47 47),Z2032,Z2032⟩,⟨(R u57 Z2947 57),(R (R Z7684 u64 64) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4468 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1365,Z6170,Z1365,Z1365⟩,⟨(R Z2345 u110 110),Z7193,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3206,(R (R Z7849 u47 47) u110 110),Z3206,Z3206⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R Z5147 u103 103),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6437 u47 47),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u120 Z2697 120),(R Z7350 u47 47),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3543⟩,⟨⟨Z961,(R Z5493 u112 112),Z961,Z961⟩,⟨(R u68 Z1851 68),(R Z6688 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2847 117),(R Z7554 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3746⟩,⟨⟨Z1128,(R (R Z5646 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6921,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3003 57),(R Z7724 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4148 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4284 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1175,Z5835,Z1175,Z1175⟩,⟨(R Z2214 u47 47),Z6972,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3073 u64 64),(R Z7759 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4612,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1392,Z6266,Z1392,Z1392⟩,⟨(R (R Z2477 u47 47) u64 64),Z7243,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6526,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2735 53),Z7434,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3593⟩,⟨⟨(R u68 Z1006 68),Z5564,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z6787,Z1924,Z1924⟩,⟨(R u57 Z2914 57),(R Z7602 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4388,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u120 Z1224 120),Z6002,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2238,(R Z7008 u64 64),Z2238,Z2238⟩,⟨Z3096,(R Z7790 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z365 68),Z5065,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6334 u110 110),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2608,(R Z7268 u110 110),Z2608,Z2608⟩,Z3372⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),(R Z6600 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2752 117),(R Z7457 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3674⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1973,Z6839,Z1973,Z1973⟩,⟨(R u121 Z2935 121),(R Z7659 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3862⟩⟩,⟨⟨⟨Z175,(R (R (R Z4444 u32 32) u96 96) u112 112),Z175,Z175⟩,⟨Z1303,Z6070,Z1303,Z1303⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7036 u64 64),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7830 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,(R Z6390 u47 47),Z1496,Z1496⟩,⟨Z2665,Z7297,Z2665,Z2665⟩,Z3472⟩,⟨⟨Z928,(R (R Z5435 u32 32) u96 96),Z928,Z928⟩,⟨Z1818,(R Z6658 u110 110),Z1818,Z1818⟩,⟨(R u117 Z2789 117),(R (R Z7485 u64 64) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3722⟩,⟨⟨Z1110,(R (R Z5631 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2045,Z6901,Z2045,Z2045⟩,⟨(R u57 Z2953 57),Z7691,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3884⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z4488 u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1370,Z6186,Z1370,Z1370⟩,⟨Z2351,(R Z7199 u47 47),Z2351,Z2351⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5209 u32 32) u96 96),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1566,Z6450,Z1566,Z1566⟩,⟨(R u120 Z2705 120),(R Z7361 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3551⟩,⟨⟨Z968,(R (R Z5513 u32 32) u96 96),Z968,Z968⟩,⟨(R u68 Z1859 68),(R (R Z6698 u64 64) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2895 120),Z7567,(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3760⟩,⟨⟨Z1135,(R Z5655 u103 103),Z1135,Z1135⟩,⟨(R u121 Z2126 121),(R Z6931 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),(R (R Z7729 u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4320 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1179,Z5854,Z1179,Z1179⟩,⟨Z2221,Z6983,Z2221,Z2221⟩,⟨Z3083,(R (R Z7765 u64 64) u110 110),Z3083,Z3083⟩⟩,⟨⟨Z334,Z4632,Z334,Z334⟩,⟨Z1398,(R Z6284 u47 47),Z1398,Z1398⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7247 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3319⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5329 u90 90) u103 103),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u65 Z1689 65),Z6544,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2739 117),(R Z7441 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3613⟩,⟨⟨(R u68 Z1013 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1941,(R Z6803 u47 47),Z1941,Z1941⟩,⟨(R u57 Z2920 57),(R Z7620 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4421 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1242 57),(R Z6018 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z7016,Z2242,Z2242⟩,⟨Z3100,(R (R Z7795 u47 47) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5081 u90 90) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1469,(R Z6346 u64 64),Z1469,Z1469⟩,⟨Z2623,(R Z7277 u64 64),Z2623,Z2623⟩,Z3378⟩,⟨⟨Z869,(R Z5361 u90 90),Z869,Z869⟩,⟨Z1765,(R Z6618 u47 47),Z1765,Z1765⟩,⟨(R u53 Z2761 53),Z7462,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3683⟩,⟨⟨(R u117 Z1065 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z6858,Z1984,Z1984⟩,⟨(R u121 Z2939 121),(R Z7670 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4452 u32 32) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1313 u10 10),Z6082,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2318 u47 47),Z7179,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3178,(R (R Z7837 u47 47) u110 110),Z3178,Z3178⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5125 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,Z6402,Z1500,Z1500⟩,⟨Z2675,(R Z7303 u110 110),Z2675,Z2675⟩,Z3501⟩,⟨⟨Z941,(R (R Z5440 u32 32) u96 96),Z941,Z941⟩,⟨(R u4 Z1828 4),(R Z6670 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2820 53),Z7512,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3730⟩,⟨⟨Z1118,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1118,Z1118⟩,⟨(R u120 Z2068 120),Z6908,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7701 u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z4508,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1375,Z6206,Z1375,Z1375⟩,⟨(R (R Z2374 u14 14) u42 42),Z7217,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u15 Z1570 15),Z6474,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u120 Z2710 120),(R Z7367 u47 47),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3568⟩,⟨⟨(R u4 Z976 4),(R (R Z5518 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R (R Z6708 u47 47) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2900 120),(R Z7577 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3776⟩,⟨⟨Z1146,(R Z5687 u112 112),Z1146,Z1146⟩,⟨(R u106 Z2176 106),Z6940,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3027 121),Z7735,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4256 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1161,(R Z5741 u103 103),Z1161,Z1161⟩,⟨Z2189,(R Z6945 u64 64),Z2189,Z2189⟩,⟨(R u121 Z3038 121),(R Z7747 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4536 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1385,(R Z6224 u47 47),Z1385,Z1385⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z7226 u64 64),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3258⟩,⟨⟨(R u15 Z707 15),(R (R Z5242 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1592,Z6498,Z1592,Z1592⟩,⟨(R u53 Z2724 53),(R (R Z7392 u47 47) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3579⟩,⟨⟨(R u4 Z986 4),(R Z5536 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z6726,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2905 120),Z7586,(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4364,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5974,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2230,(R Z6997 u110 110),Z2230,Z2230⟩,⟨Z3088,Z7782,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z345 4),(R Z4656 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1415 u32 32),Z6306,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2560,Z7259,Z2560,Z2560⟩,Z3341⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R Z5343 u32 32) u90 90) u96 96),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1706,Z6562,Z1706,Z1706⟩,⟨(R u117 Z2744 117),Z7448,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3637⟩,⟨⟨(R u53 Z1030 53),(R (R Z5595 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1949,(R Z6825 u110 110),Z1949,Z1949⟩,⟨(R u57 Z2928 57),(R Z7640 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4433 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1276 121),Z6038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u42 42),(R Z7024 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3105,(R (R Z7814 u64 64) u110 110),Z3105,Z3105⟩⟩,⟨⟨Z493,(R Z5108 u112 112),Z493,Z493⟩,⟨Z1474,Z6362,Z1474,Z1474⟩,⟨Z2646,Z7285,Z2646,Z2646⟩,Z3424⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R (R Z5418 u32 32) u96 96),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1793,(R Z6638 u110 110),Z1793,Z1793⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7475 u110 110),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3691⟩,⟨⟨Z1087,(R (R Z5623 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z2001 u47 47),(R Z6866 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2944 121),(R Z7679 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4464 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1358,(R Z6098 u64 64),Z1358,Z1358⟩,⟨Z2336,(R Z7187 u64 64),Z2336,Z2336⟩,⟨Z3183,(R (R Z7845 u64 64) u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z633 78),Z5136,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1534 78),Z6426,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2692 u56 56),(R Z7342 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3538⟩,⟨⟨Z954,(R Z5481 u112 112),Z954,Z954⟩,⟨(R u4 Z1837 4),Z6682,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7535 u110 110),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3739⟩,⟨⟨Z1125,(R (R Z5642 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u57 Z2100 57),Z6915,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3000 57),(R Z7715 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4268 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1169,Z5826,Z1169,Z1169⟩,⟨Z2209,Z6965,Z2209,Z2209⟩,⟨Z3052,(R Z7756 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z301 15),(R Z4596 u112 112),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1389,Z6238,Z1389,Z1389⟩,⟨Z2469,Z7238,Z2469,Z2469⟩,Z3263⟩,⟨⟨(R u15 Z713 15),(R Z5263 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1601 u96 96),(R Z6518 u110 110),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2729 53),(R Z7420 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3587⟩,⟨⟨(R u68 Z999 68),(R Z5559 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z6760 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2909 120),Z7595,(R u120 Z2909 120),(R u120 Z2909 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4372 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u120 Z1215 120),Z5990,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2235,Z7004,Z2235,Z2235⟩,⟨Z3092,(R Z7787 u110 110),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z352 4),Z4704,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6322,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2585,Z7263,Z2585,Z2585⟩,Z3355⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u42 42),Z6574,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2749 117),(R Z7452 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3645⟩,⟨⟨(R u53 Z1039 53),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1966,Z6831,Z1966,Z1966⟩,⟨(R u121 Z2932 121),(R Z7651 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4439 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1290,Z6054,Z1290,Z1290⟩,⟨(R u106 Z2271 106),(R (R Z7031 u47 47) u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7826 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u79 79),(R (R (R Z5116 u32 32) u96 96) u103 103),(R (R (R Z541 u73 73) u76 76) u79 79),(R (R (R Z541 u73 73) u76 76) u79 79)⟩,⟨Z1485,Z6378,Z1485,Z1485⟩,⟨Z2660,(R Z7290 u47 47),Z2660,Z2660⟩,Z3467⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R (R Z5431 u32 32) u96 96),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨Z1815,(R Z6650 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2786 117),Z7481,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3718⟩,⟨⟨Z1098,(R (R Z5627 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2035,(R (R Z6878 u47 47) u110 110),Z2035,Z2035⟩,⟨(R u57 Z2948 57),(R (R Z7686 u47 47) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4472 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1367,Z6174,Z1367,Z1367⟩,⟨(R Z2346 u110 110),Z7196,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3207 u110 110),(R (R (R Z7850 u47 47) u64 64) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z5170,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1553,Z6442,Z1553,Z1553⟩,⟨(R u120 Z2699 120),(R Z7352 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3546⟩,⟨⟨Z964,(R (R Z5509 u32 32) u96 96),Z964,Z964⟩,⟨(R u68 Z1853 68),(R (R Z6690 u47 47) u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2892 120),(R Z7558 u47 47),(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3756⟩,⟨⟨Z1129,(R (R Z5650 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6923,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3010 57),(R Z7726 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4288 u90 90) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1176,Z5837,Z1176,Z1176⟩,⟨(R Z2215 u47 47),(R Z6979 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7760 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4616,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1393,Z6270,Z1393,Z1393⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7244 u110 110),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u15 Z722 15),(R (R Z5320 u90 90) u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1605 u79 79),(R Z6530 u64 64),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u53 Z2736 53),Z7435,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3594⟩,⟨⟨(R u68 Z1008 68),Z5565,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,(R Z6790 u47 47),Z1935,Z1935⟩,⟨(R u57 Z2916 57),(R Z7604 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4404,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1229 u96 96),Z6006,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2239,Z7010,Z2239,Z2239⟩,⟨Z3097,(R (R Z7791 u47 47) u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6338 u47 47),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2610,(R Z7269 u47 47),Z2610,Z2610⟩,Z3373⟩,⟨⟨(R u65 Z854 65),(R (R Z5352 u90 90) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1749 106),Z6602,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2758 53),(R Z7458 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3675⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1974 u110 110),(R Z6847 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2936 121),Z7661,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4445 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1310,Z6074,Z1310,Z1310⟩,⟨Z2295,Z7173,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7831 u47 47) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5121 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1497,Z6394,Z1497,Z1497⟩,⟨Z2666,Z7298,Z2666,Z2666⟩,Z3489⟩,⟨⟨Z935,(R (R (R Z5436 u32 32) u96 96) u112 112),Z935,Z935⟩,⟨(R u4 Z1822 4),(R Z6662 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3725⟩,⟨⟨Z1113,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1113,Z1113⟩,⟨Z2052,Z6902,Z2052,Z2052⟩,⟨(R u57 Z2955 57),(R Z7693 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3885⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4491,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1372,Z6190,Z1372,Z1372⟩,⟨Z2356,Z7200,Z2356,Z2356⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R Z5211 u103 103),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u15 Z1567 15),Z6454,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2706,Z7364,Z2706,Z2706⟩,Z3563⟩,⟨⟨Z969,(R (R (R Z5514 u32 32) u96 96) u112 112),Z969,Z969⟩,⟨(R u68 Z1860 68),(R (R Z6700 u64 64) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2897 120),Z7568,(R u120 Z2897 120),(R u120 Z2897 120)⟩,Z3762⟩,⟨⟨Z1137,(R Z5673 u112 112),Z1137,Z1137⟩,⟨(R u106 Z2164 106),Z6935,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3014 57),(R Z7730 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4324,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1180,Z5954,Z1180,Z1180⟩,⟨Z2222,(R Z6989 u47 47),Z2222,Z2222⟩,⟨Z3084,(R (R Z7767 u47 47) u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z335 4),Z4640,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1403,Z6286,Z1403,Z1403⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7248,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3321⟩,⟨⟨Z758,(R (R Z5333 u90 90) u112 112),Z758,Z758⟩,⟨(R u65 Z1692 65),Z6546,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2740 117),Z7442,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3620⟩,⟨⟨(R u68 Z1015 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,(R Z6805 u64 64),Z1942,Z1942⟩,⟨(R u57 Z2921 57),(R Z7624 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4424 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u57 Z1244 57),Z6022,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2247,(R Z7019 u47 47),Z2247,Z2247⟩,⟨Z3101,(R Z7805 u47 47),Z3101,Z3101⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5089 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1470,(R Z6348 u64 64),Z1470,Z1470⟩,⟨Z2633,(R Z7279 u110 110),Z2633,Z2633⟩,Z3380⟩,⟨⟨Z882,(R (R Z5365 u90 90) u103 103),Z882,Z882⟩,⟨Z1771,Z6622,Z1771,Z1771⟩,⟨(R u53 Z2762 53),(R Z7464 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3684⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,(R Z6859 u110 110),Z1990,Z1990⟩,⟨(R u121 Z2940 121),(R Z7672 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4457 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1341,(R Z6085 u110 110),Z1341,Z1341⟩,⟨(R Z2319 u47 47),Z7182,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3179 u64 64),(R (R Z7839 u64 64) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z599,(R (R Z5126 u32 32) u96 96),Z599,Z599⟩,⟨Z1505,Z6406,Z1505,Z1505⟩,⟨Z2680,(R Z7304 u47 47),Z2680,Z2680⟩,Z3505⟩,⟨⟨Z942,(R (R Z5441 u32 32) u96 96),Z942,Z942⟩,⟨(R u4 Z1831 4),(R Z6672 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2821 53),(R Z7518 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3733⟩,⟨⟨Z1119,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1119,Z1119⟩,⟨(R u120 Z2072 120),Z6911,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2977 121),(R Z7702 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4128 u90 90)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z4520 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1377,Z6210,Z1377,Z1377⟩,⟨Z2439,Z7218,Z2439,Z2439⟩,Z3243⟩,⟨⟨(R u78 Z692 78),(R (R Z5238 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1571,(R Z6478 u110 110),Z1571,Z1571⟩,⟨Z2716,(R Z7369 u64 64),Z2716,Z2716⟩,Z3570⟩,⟨⟨(R u4 Z978 4),(R (R Z5519 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,(R Z6710 u64 64),Z1865,Z1865⟩,⟨(R u120 Z2901 120),Z7578,(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3778⟩,⟨⟨Z1153,(R Z5688 u112 112),Z1153,Z1153⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6941,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z3028 121),Z7736,(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4212 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1163,(R Z5742 u103 103),Z1163,Z1163⟩,⟨Z2191,(R Z6956 u47 47),Z2191,Z2191⟩,⟨(R u121 Z3039 121),(R Z7753 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z277 u66 66),(R Z4544 u103 103),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1386,Z6226,Z1386,Z1386⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z7232,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3259⟩,⟨⟨(R u15 Z708 15),(R (R Z5244 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1594,Z6506,Z1594,Z1594⟩,⟨(R u53 Z2725 53),(R Z7395 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3583⟩,⟨⟨(R u4 Z987 4),(R Z5539 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R Z6727 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2906 120),(R Z7587 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4368,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5978,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2232,(R Z6998 u47 47),Z2232,Z2232⟩,⟨Z3089,(R Z7783 u110 110),Z3089,Z3089⟩⟩,⟨⟨(R u4 Z346 4),(R Z4668 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1418,Z6310,Z1418,Z1418⟩,⟨Z2576,Z7260,Z2576,Z2576⟩,Z3351⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6564,Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R Z7449 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3639⟩,⟨⟨(R u53 Z1032 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z6826 u47 47),Z1954,Z1954⟩,⟨(R u57 Z2929 57),Z7641,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4435 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1279 121),Z6042,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),(R Z7026 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7820 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z512 15),Z5112,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1476,Z6364,Z1476,Z1476⟩,⟨Z2649,(R Z7286 u64 64),Z2649,Z2649⟩,Z3460⟩,⟨⟨(R Z913 u66 66),(R Z5420 u103 103),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1805,(R Z6642 u47 47),Z1805,Z1805⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7476 u47 47),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3692⟩,⟨⟨Z1088,(R (R Z5624 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2003 u47 47),(R Z6871 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2945 121),(R Z7681 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4465 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1363,(R Z6099 u64 64),Z1363,Z1363⟩,⟨(R Z2342 u110 110),Z7191,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3199,(R (R Z7847 u47 47) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z634 78),(R Z5140 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1536 78),Z6430,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u120 Z2693 120),Z7343,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3539⟩,⟨⟨Z956,Z5485,Z956,Z956⟩,⟨(R u4 Z1838 4),(R Z6685 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2843 117),(R Z7536 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3741⟩,⟨⟨Z1126,(R (R Z5644 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u57 Z2102 57),(R Z6916 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3001 57),(R Z7719 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4272 u90 90) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,Z5829,Z1172,Z1172⟩,⟨(R Z2210 u47 47),(R Z6968 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3068,Z7757,Z3068,Z3068⟩⟩,⟨⟨Z304,Z4600,Z304,Z304⟩,⟨Z1390,Z6250,Z1390,Z1390⟩,⟨Z2472,Z7239,Z2472,Z2472⟩,Z3291⟩,⟨⟨(R u15 Z716 15),(R Z5266 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6521 u47 47),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u53 Z2731 53),(R Z7431 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3589⟩,⟨⟨(R u68 Z1002 68),Z5560,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z6761 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2910 120),(R Z7596 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4376,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u120 Z1218 120),Z5994,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2236,(R Z7005 u110 110),Z2236,Z2236⟩,⟨Z3093,(R Z7788 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z353 4),Z4732,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6326,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2602,(R Z7264 u64 64),Z2602,Z2602⟩,Z3357⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1738 u42 42),Z6582,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2750 117),Z7455,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3651⟩,⟨⟨(R u117 Z1053 117),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1971 u110 110),Z6833,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2933 121),(R Z7656 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4440 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1299,Z6058,Z1299,Z1299⟩,⟨Z2276,(R (R Z7033 u64 64) u110 110),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7827 u47 47) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5118 u32 32) u96 96),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1487,Z6382,Z1487,Z1487⟩,⟨Z2661,(R (R Z7291 u47 47) u64 64),Z2661,Z2661⟩,Z3470⟩,⟨⟨Z917,(R (R (R Z5432 u32 32) u96 96) u103 103),Z917,Z917⟩,⟨(R Z1816 u103 103),(R Z6652 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2787 117),(R Z7482 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3719⟩,⟨⟨Z1101,(R (R Z5629 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2039,(R (R Z6880 u64 64) u110 110),Z2039,Z2039⟩,⟨(R u57 Z2950 57),(R Z7687 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3882⟩⟩,⟨⟨⟨Z225,Z4484,Z225,Z225⟩,⟨Z1368,Z6178,Z1368,Z1368⟩,⟨Z2347,Z7197,Z2347,Z2347⟩,⟨(R Z3209 u110 110),(R (R Z7851 u64 64) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z680 78),(R Z5176 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1564,(R Z6446 u64 64),Z1564,Z1564⟩,⟨(R u120 Z2703 120),Z7353,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3547⟩,⟨⟨Z966,(R (R (R Z5510 u32 32) u96 96) u103 103),Z966,Z966⟩,⟨(R u68 Z1854 68),(R (R Z6692 u47 47) u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2893 120),(R (R Z7561 u47 47) u110 110),(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3758⟩,⟨⟨Z1131,(R (R Z5651 u32 32) u96 96),Z1131,Z1131⟩,⟨(R u121 Z2121 121),(R Z6928 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),(R (R Z7727 u47 47) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4164 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4296 u90 90),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1177,(R Z5841 u112 112),Z1177,Z1177⟩,⟨Z2219,(R Z6981 u64 64),Z2219,Z2219⟩,⟨(R Z3075 u64 64),(R Z7762 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4624 u112 112),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1394,Z6274,Z1394,Z1394⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7245 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5325 u90 90),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u1 Z1663 1),(R Z6532 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),Z7439,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3595⟩,⟨⟨(R u68 Z1010 68),(R Z5570 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6800,Z1937,Z1937⟩,⟨(R u57 Z2917 57),(R Z7609 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4416,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1235,Z6010,Z1235,Z1235⟩,⟨Z2240,(R Z7012 u110 110),Z2240,Z2240⟩,⟨Z3098,(R (R Z7793 u64 64) u110 110),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z367 68),(R Z5076 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,(R Z6340 u47 47),Z1447,Z1447⟩,⟨Z2611,Z7272,Z2611,Z2611⟩,Z3375⟩,⟨⟨Z859,(R Z5355 u90 90),Z859,Z859⟩,⟨(R u106 Z1755 106),Z6606,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2759 53),Z7459,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3680⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1975 u110 110),(R Z6852 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2937 121),(R Z7663 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4448 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1311 u10 10),Z6077,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2313,Z7177,Z2313,Z2313⟩,⟨Z3158,(R Z7834 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5122 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,(R Z6398 u64 64),Z1498,Z1498⟩,⟨Z2668,Z7301,Z2668,Z2668⟩,Z3491⟩,⟨⟨Z938,(R (R Z5437 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1825 4),(R Z6664 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2818 53),(R Z7509 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3727⟩,⟨⟨Z1114,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1114,Z1114⟩,⟨(R Z2053 u56 56),Z6906,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2973 121),(R Z7694 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3886⟩⟩,⟨⟨⟨(R Z253 u14 14),Z4496,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1373,Z6194,Z1373,Z1373⟩,⟨Z2362,(R Z7201 u64 64),Z2362,Z2362⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u78 Z686 78),(R (R Z5222 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1568,Z6462,Z1568,Z1568⟩,⟨Z2707,Z7365,Z2707,Z2707⟩,Z3564⟩,⟨⟨Z970,(R (R Z5515 u32 32) u96 96),Z970,Z970⟩,⟨(R u68 Z1862 68),(R Z6702 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2898 120),(R Z7575 u47 47),(R u120 Z2898 120),(R u120 Z2898 120)⟩,Z3763⟩,⟨⟨Z1138,(R Z5680 u112 112),Z1138,Z1138⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6936,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z3015 57),Z7733,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4328 u103 103),Z88,Z88⟩,⟨Z1181,Z5962,Z1181,Z1181⟩,⟨Z2224,Z6990,Z2224,Z2224⟩,⟨Z3085,(R Z7768 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z339 4),Z4644,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1404,Z6294,Z1404,Z1404⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7253 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3331⟩,⟨⟨(R u15 Z765 15),(R Z5338 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1698 65),(R Z6553 u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2741 117),(R Z7443 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3632⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,(R Z6815 u47 47),Z1945,Z1945⟩,⟨(R u57 Z2922 57),(R Z7626 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1248 57),(R Z6026 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z7020,Z2248,Z2248⟩,⟨Z3102,(R Z7807 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5102 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1471,Z6350,Z1471,Z1471⟩,⟨Z2634,(R Z7280 u47 47),Z2634,Z2634⟩,Z3382⟩,⟨⟨Z885,(R (R Z5371 u90 90) u103 103),Z885,Z885⟩,⟨Z1777,(R Z6626 u64 64),Z1777,Z1777⟩,⟨(R u53 Z2763 53),(R Z7470 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3686⟩,⟨⟨(R u117 Z1069 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1996,(R Z6860 u47 47),Z1996,Z1996⟩,⟨(R u121 Z2941 121),(R Z7674 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4460 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1346,(R Z6086 u110 110),Z1346,Z1346⟩,⟨Z2320,Z7183,Z2320,Z2320⟩,⟨(R Z3180 u64 64),(R Z7840 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z5130,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1507,Z6412,Z1507,Z1507⟩,⟨Z2681,(R Z7306 u64 64),Z2681,Z2681⟩,Z3506⟩,⟨⟨Z943,(R (R Z5442 u32 32) u96 96),Z943,Z943⟩,⟨(R u4 Z1833 4),(R Z6674 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2822 53),Z7522,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3735⟩,⟨⟨Z1120,(R (R Z5638 u32 32) u96 96),Z1120,Z1120⟩,⟨(R (R Z2078 u103 103) u112 112),Z6912,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7704 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,Z4136⟩⟩,⟨⟨⟨Z264,(R Z4524 u103 103),Z264,Z264⟩,⟨Z1379,Z6214,Z1379,Z1379⟩,⟨(R (R Z2448 u103 103) u112 112),Z7221,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3244⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z5239 u32 32) u96 96),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u15 Z1572 15),Z6486,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2721 53),(R Z7374 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3574⟩,⟨⟨(R u4 Z980 4),(R (R Z5520 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z6712 u64 64),Z1871,Z1871⟩,⟨(R u120 Z2902 120),Z7579,(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3780⟩,⟨⟨Z1154,(R Z5691 u112 112),Z1154,Z1154⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6942 u110 110),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z3029 121),(R Z7738 u47 47),(R u121 Z3029 121),(R u121 Z3029 121)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1165,(R Z5750 u103 103),Z1165,Z1165⟩,⟨Z2198,(R Z6958 u64 64),Z2198,Z2198⟩,⟨(R u121 Z3040 121),Z7754,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z281,(R Z4548 u103 103),Z281,Z281⟩,⟨Z1387,(R Z6232 u64 64),Z1387,Z1387⟩,⟨Z2465,(R Z7235 u47 47),Z2465,Z2465⟩,Z3260⟩,⟨⟨(R u15 Z710 15),(R (R Z5245 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1597,Z6510,Z1597,Z1597⟩,⟨(R u53 Z2726 53),(R (R Z7396 u47 47) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3585⟩,⟨⟨(R u4 Z989 4),(R Z5540 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),(R Z6730 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2907 120),Z7588,(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4369 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1211,Z5982,Z1211,Z1211⟩,⟨Z2233,(R Z7000 u64 64),Z2233,Z2233⟩,⟨Z3090,(R Z7784 u47 47),Z3090,Z3090⟩⟩,⟨⟨(R u4 Z347 4),Z4676,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1419 u32 32),Z6314,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2581,(R Z7261 u110 110),Z2581,Z2581⟩,Z3352⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u42 42),(R Z6566 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2747 117),(R Z7450 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3641⟩,⟨⟨(R u53 Z1036 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1957,(R Z6828 u64 64),Z1957,Z1957⟩,⟨(R u121 Z2930 121),(R Z7642 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4436 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1282 u73 73) u90 90),Z6046,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R Z2268 u42 42),(R Z7028 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7822 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z517,Z5114,Z517,Z517⟩,⟨Z1479,Z6370,Z1479,Z1479⟩,⟨Z2658,(R (R Z7287 u47 47) u110 110),Z2658,Z2658⟩,Z3462⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5423,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R Z1813 u103 103),(R Z6644 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2784 117),(R Z7478 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3696⟩,⟨⟨Z1090,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1090,Z1090⟩,⟨Z2030,(R Z6873 u64 64),Z2030,Z2030⟩,⟨Z2946,(R (R Z7682 u47 47) u110 110),Z2946,Z2946⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4467 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1364,(R Z6100 u64 64),Z1364,Z1364⟩,⟨(R Z2344 u110 110),Z7192,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3205 u110 110),(R Z7848 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z635 78),(R Z5142 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1546 78),(R Z6434 u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2694,Z7344,Z2694,Z2694⟩,Z3540⟩,⟨⟨Z958,(R Z5492 u112 112),Z958,Z958⟩,⟨(R u68 Z1848 68),(R Z6686 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2845 117),(R Z7549 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3745⟩,⟨⟨Z1127,(R (R Z5645 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6917,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3002 57),(R Z7720 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4280 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1174,Z5830,Z1174,Z1174⟩,⟨(R Z2212 u47 47),(R Z6970 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3072,(R Z7758 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z310,Z4604,Z310,Z310⟩,⟨Z1391,Z6262,Z1391,Z1391⟩,⟨(R (R Z2475 u47 47) u64 64),Z7242,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u15 Z717 15),Z5289,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6522 u47 47),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2732 53),(R Z7433 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3591⟩,⟨⟨(R u68 Z1004 68),Z5563,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u103 103),(R Z6776 u47 47),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u120 Z2911 120),(R Z7601 u110 110),(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4380 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u120 Z1221 120),Z5998,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2237,(R Z7006 u47 47),Z2237,Z2237⟩,⟨Z3095,Z7789,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5060 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6330,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2607,Z7266,Z2607,Z2607⟩,Z3359⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),(R Z6592 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2751 117),Z7456,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3671⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1972 u110 110),(R Z6835 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2934 121),(R Z7657 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3861⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R (R Z4441 u32 32) u96 96) u112 112),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1301,Z6062,Z1301,Z1301⟩,⟨(R u106 Z2282 106),(R (R Z7035 u47 47) u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7829 u64 64) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5119 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,(R Z6386 u110 110),Z1495,Z1495⟩,⟨Z2663,Z7296,Z2663,Z2663⟩,Z3471⟩,⟨⟨Z922,(R (R Z5434 u32 32) u96 96),Z922,Z922⟩,⟨(R Z1817 u103 103),Z6654,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2788 117),(R (R Z7483 u47 47) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3721⟩,⟨⟨Z1107,(R (R Z5630 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2041,(R (R Z6882 u47 47) u64 64),Z2041,Z2041⟩,⟨(R u57 Z2951 57),Z7688,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3883⟩⟩,⟨⟨⟨Z228,(R Z4487 u112 112),Z228,Z228⟩,⟨Z1369,Z6182,Z1369,Z1369⟩,⟨Z2350,(R Z7198 u110 110),Z2350,Z2350⟩,Z3211⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u15 Z1565 15),(R Z6448 u64 64),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u120 Z2704 120),(R Z7359 u47 47),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3550⟩,⟨⟨Z967,(R (R Z5512 u32 32) u96 96),Z967,Z967⟩,⟨(R u68 Z1857 68),(R Z6694 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2894 120),(R Z7562 u110 110),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3759⟩,⟨⟨Z1134,(R (R Z5652 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u121 Z2123 121),(R Z6929 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R Z7728 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4303 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1178,(R Z5852 u112 112),Z1178,Z1178⟩,⟨Z2220,Z6982,Z2220,Z2220⟩,⟨Z3076,(R (R Z7763 u47 47) u110 110),Z3076,Z3076⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4628,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1397,(R Z6278 u110 110),Z1397,Z1397⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7246,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3317⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u1 Z1674 1),Z6538,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2738 117),(R Z7440 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3596⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z6802 u110 110),Z1939,Z1939⟩,⟨(R u57 Z2918 57),(R Z7615 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4419,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u57 Z1239 57),(R Z6014 u110 110),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R Z7015 u64 64),Z2241,Z2241⟩,⟨Z3099,(R Z7794 u47 47),Z3099,Z3099⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5077 u90 90) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1450,Z6342,Z1450,Z1450⟩,⟨Z2613,(R Z7275 u47 47),Z2613,Z2613⟩,Z3376⟩,⟨⟨Z864,(R (R Z5356 u90 90) u112 112),Z864,Z864⟩,⟨(R Z1761 u66 66),(R Z6614 u110 110),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u53 Z2760 53),(R Z7460 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3682⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1976 u110 110),(R Z6853 u47 47),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2938 121),(R Z7666 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4449 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1312 u10 10),Z6078,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R Z2316 u47 47),Z7178,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3175,(R Z7836 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5124 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,(R Z6400 u64 64),Z1499,Z1499⟩,⟨Z2674,Z7302,Z2674,Z2674⟩,Z3495⟩,⟨⟨Z940,(R (R Z5438 u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1827 4),Z6666,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2819 53),(R Z7511 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3729⟩,⟨⟨Z1116,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1116,Z1116⟩,⟨(R Z2056 u56 56),Z6907,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2974 121),(R Z7696 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z3910 u90 90)⟩⟩,⟨⟨⟨(R Z254 u14 14),Z4504,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1374,Z6202,Z1374,Z1374⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z7212 u47 47),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z5235 u32 32) u96 96),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u15 Z1569 15),Z6466,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u120 Z2709 120),(R Z7366 u110 110),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3566⟩,⟨⟨(R u4 Z973 4),(R (R Z5516 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R (R Z6705 u47 47) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2899 120),Z7576,(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3775⟩,⟨⟨Z1141,Z5685,Z1141,Z1141⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6937,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z3026 121),Z7734,(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4340,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1182,Z5966,Z1182,Z1182⟩,⟨Z2226,(R Z6991 u64 64),Z2226,Z2226⟩,⟨Z3086,(R Z7773 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z340 4),Z4647,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1409,Z6298,Z1409,Z1409⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7254 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3337⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1700 65),(R Z6554 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2742 117),Z7444,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3633⟩,⟨⟨Z1023,(R (R Z5592 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1947,Z6821,Z1947,Z1947⟩,⟨(R u57 Z2926 57),(R (R Z7629 u64 64) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1254 57),(R Z6028 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2259,(R Z7021 u64 64),Z2259,Z2259⟩,⟨Z3103,(R Z7809 u47 47),Z3103,Z3103⟩⟩,⟨⟨(R u68 Z379 68),(R Z5104 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1472,Z6354,Z1472,Z1472⟩,⟨Z2635,(R Z7282 u64 64),Z2635,Z2635⟩,Z3385⟩,⟨⟨Z887,(R (R Z5401 u90 90) u112 112),Z887,Z887⟩,⟨Z1782,Z6630,Z1782,Z1782⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7471 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3688⟩,⟨⟨Z1070,(R (R Z5620 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z1998 u47 47),Z6861,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2942 121),(R Z7675 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4461 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1347,Z6094,Z1347,Z1347⟩,⟨(R Z2321 u47 47),(R Z7184 u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3181 u64 64),(R (R Z7841 u47 47) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),(R Z5131 u112 112),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1509,Z6418,Z1509,Z1509⟩,⟨Z2690,(R Z7329 u47 47),Z2690,Z2690⟩,Z3530⟩,⟨⟨Z948,(R Z5447 u112 112),Z948,Z948⟩,⟨(R u4 Z1834 4),(R Z6678 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7528 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3737⟩,⟨⟨Z1123,(R (R Z5640 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2083,(R Z6913 u110 110),Z2083,Z2083⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7706,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R (R Z4137 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z4528 u103 103) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1381,(R Z6218 u110 110),Z1381,Z1381⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z7223 u110 110),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3247⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5240 u32 32) u96 96) u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u15 Z1573 15),(R Z6492 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2722 53),(R Z7380 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3575⟩,⟨⟨(R u4 Z982 4),Z5530,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z6716,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2903 120),(R Z7584 u110 110),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3783⟩,⟨⟨Z1155,(R Z5726 u103 103),Z1155,Z1155⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6943 u47 47),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z3036 121),Z7739,(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26546 ok26546)
