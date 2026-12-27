import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s35776 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375413) (lf 990888685379911706) (lf 90117)) (node (lf 1035923583082487942) (lf 1144039658604183652) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980235) (lf 117661435084876) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 122058542178366) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812045835) (lf 3424613) (lf 91270471270436) (lf 1812045835)) (node (lf 105015240155279) (lf 1135020364117164060) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192783) (lf 126459138850916) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 990879888347234316) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 1105948) (lf 999900284157624368) (lf 12013723795)) (node (lf 1414164371881811994) (lf 15033172012) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8191327264458147414166) (lf 1022435872064864268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 8560036925811680657422) (lf 8389599349) (lf 8389599349))) (node (node (lf 14966595739) (lf 13690830853) (lf 7969876249829001691198) (lf 14966595739)) (node (lf 13624729795) (lf 8412724199592309817390) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 1022421579755667488) (lf 123709890961617) (lf 123709890961617)) (node (lf 210015244697710) (lf 8560117993903508357140) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 1335435) (lf 3547567) (lf 122060555894810) (lf 1335435)) (node (lf 15637749927) (lf 1144052852273938437) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 9150611993433217990732) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579047833768) (lf 124809469624400) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 7231979450987862016036) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 1135030259721961500) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 8855446079352376918102) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718383) (lf 96766418878476) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429659287) (lf 112159112134700) (lf 999907980739133488) (lf 14429659287)) (node (lf 8389107771) (lf 1135032458745249836) (lf 8389107771) (lf 8389107771)) (node (lf 136904298930391) (lf 1022435872199081998) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 7674728318260832927758) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966841487) (lf 1035941172919189582) (lf 7969930296323065118788) (lf 14966841487)) (node (lf 56630687948871) (lf 112162668904506) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 1022431475628900388) (lf 1859779) (lf 1859779)) (node (lf 3514795) (lf 990906277163565076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3359055) (lf 990888685782564896) (lf 188423)) (node (lf 12550758563) (lf 918829986595848220) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 9150548944137946316878) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 2056414) (lf 1941707) (lf 1941707))) (node (node (lf 13892968591) (lf 3539315) (lf 127554355527716) (lf 13892968591)) (node (lf 4094107669) (lf 1144052852273938460) (lf 4094107669) (lf 4094107669)) (node (lf 8855446076609772716176) (lf 8486529217773582450784) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856689) (lf 990906276626694156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416393367) (lf 837765197262700590) (lf 8560145035292481929272) (lf 12416393367)) (node (lf 12819325103) (lf 8855274920576303972398) (lf 12819325103) (lf 12819325103)) (node (lf 190221015138330) (lf 15234924564) (lf 190221015138330) (lf 190221015138330)) (node (lf 113643491687329514818043960) (lf 5903651739295679725588) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319057) (lf 16107044869) (lf 14899871824) (lf 1319057)) (node (lf 8486466154191170060422) (lf 123157785346106) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1044959919260631078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 6125057705276382412822) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253511) (lf 3293529) (lf 107762877497376) (lf 1253511)) (node (lf 1433647) (lf 927853678659469340) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 9298276019115222040654) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194605) (lf 7674512144379207122956) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940559) (lf 3383707) (lf 990895283255083046) (lf 14026940559)) (node (lf 1515577) (lf 1135009369000722476) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 9372026979807314968678) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 6789095451536813932558) (lf 2056437) (lf 2056437))) (node (node (lf 12550627467) (lf 1144009971924451374) (lf 999903583497863228) (lf 12550627467)) (node (lf 12685090993) (lf 9298086850338686091310) (lf 12685090993) (lf 12685090993)) (node (lf 14967038159) (lf 16845553686) (lf 14967038159) (lf 14967038159)) (node (lf 2056379) (lf 7231862348601457147924) (lf 2056379) (lf 2056379))) (node (node (lf 6778363941) (lf 1117010363385823237) (lf 6778363941) (lf 6778363941)) (node (lf 14564270279) (lf 8855464078357723643962) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 1022425979412856888) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277089) (lf 122060555862038) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 7305739400187512029210) (lf 548875)) (node (lf 3288670247) (lf 1117019160351539302) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 136353133035596) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 124809335308356) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403029131) (lf 3408231) (lf 990888686051000356) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 15301640220) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 139653278580836) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 7231862344203410636812) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 126452897726492) (lf 990895283926171696) (lf 7748434236364146507923)) (node (lf 105016045559987) (lf 16643981356) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798001593970114710) (lf 15234859020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024117) (lf 999895883829346318) (lf 1024117) (lf 1024117))) (node (node (lf 12819112079) (lf 1035940073407561804) (lf 999907981678657598) (lf 12819112079)) (node (lf 11953832472922519257092) (lf 9371954891426951331886) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714764496) (lf 1022435873407041568) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1720444884563640382) (lf 999902481301864468) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597603) (lf 3260741) (lf 6125057710773940551712) (lf 1597603)) (node (lf 12416589993) (lf 102258474057756) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 117661569302606) (lf 121510062301325) (lf 121510062301325)) (node (lf 893003) (lf 16846028880) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 3375473) (lf 8560145024297365651492) (lf 918813498284261508)) (node (lf 11879702697) (lf 1117018059967332380) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556937) (lf 9150611998930776129622) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 101164465455116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677910037) (lf 1089580) (lf 114361021104176) (lf 1677910037)) (node (lf 4094009373) (lf 1144040757645852716) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930377) (lf 16845488142) (lf 136904298930377) (lf 136904298930377)) (node (lf 974935) (lf 114358739402766) (lf 974935) (lf 974935))) (node (node (lf 999903581619568782) (lf 1144027564110495822) (lf 14899773508) (lf 999903581619568782)) (node (lf 98531217821735768226848774) (lf 8855355991966666555450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 11006664740) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 122060555845652) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3490127) (lf 7969822190140798730272) (lf 1237127)) (node (lf 26941055131661) (lf 1035923578652311580) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364581849158054887438) (lf 8855446074954330406990) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958091) (lf 5903597691702104670220) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 3424633) (lf 990888686185218086) (lf 2214731791)) (node (lf 1387172460931514404) (lf 963865983540641836) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 680003) (lf 9298194964217533874272) (lf 680003) (lf 680003)) (node (lf 1085498367919587504) (lf 14765096972) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563877013) (lf 11678031918) (lf 999913478834225208) (lf 14563877013)) (node (lf 17114325167) (lf 7600977388355065577518) (lf 17114325167) (lf 17114325167)) (node (lf 15034196172) (lf 1022407285433204758) (lf 15034196172) (lf 15034196172)) (node (lf 136905641238745) (lf 84672327663636) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15100813457) (lf 16644087928) (lf 127557845188696) (lf 15100813457)) (node (lf 4899528773) (lf 136351925076026) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1130506872374657072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326229) (lf 990883187553255446) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253509) (lf 3473755) (lf 114359947362336) (lf 1253509)) (node (lf 26941189316623) (lf 1026932871938015260) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 125358687682646) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501005) (lf 5682272791614206427148) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879587985) (lf 3506559) (lf 7969849215037097885734) (lf 11879587985)) (node (lf 8120639529) (lf 963882476215304236) (lf 8120639529) (lf 8120639529)) (node (lf 122610110881943) (lf 9372081028500401651824) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 7674566188674247294990) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477275) (lf 12483354682) (lf 990900782289698876) (lf 33537319477275)) (node (lf 855787295642878112) (lf 125356003328046) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1843297) (lf 1022420479841370138) (lf 1843297) (lf 1843297)) (node (lf 208915598835772) (lf 7010510426915794632724) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1026913085091496068) (lf 1080987064797626464) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 9372026955618059157562) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 138003608961080) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 6936696432321592819738) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 990895282449776666) (lf 1204357)) (node (lf 3825541157) (lf 1144040758250029158) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386436) (lf 8855401037858544992332) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835899593) (lf 1022431477910601798) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3539303) (lf 990893084097576996) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 16912449564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901283135817486237712) (lf 139653412798566) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194343) (lf 90169349013516) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182728842672787832836) (lf 138547391594524) (lf 990896383437815856) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 1035945568885194796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348761) (lf 1022405085873045518) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549861) (lf 8560117990604973473806) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819062935) (lf 1144026464464650316) (lf 990910678028714046) (lf 12819062935)) (node (lf 125907840311491) (lf 9298194936729743179822) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976446263456) (lf 15235022880) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555359906676926) (lf 999903580813508628) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 172037) (lf 3211591) (lf 999889287967440928) (lf 172037)) (node (lf 1400875) (lf 117653515894812) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 131955220676686) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 15235481688) (lf 909355) (lf 909355))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 999907979933827108) (lf 9961448974183116652550)) (node (lf 132503030849681) (lf 1117019159478976540) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178579089) (lf 9150621006130030886998) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 103363488743436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797333) (lf 126452897726508) (lf 14899609648) (lf 2214797333)) (node (lf 16980091067) (lf 1144050653250650156) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454570648) (lf 1022418280415428628) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114783975) (lf 14899331086) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528777241) (lf 15033475168) (lf 990910678565584966) (lf 53328528777241)) (node (lf 127007486189767) (lf 7896134307331279798330) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132933) (lf 1022418281623388198) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 127553281785876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204805) (lf 3293521) (lf 7010609512704666730528) (lf 204805)) (node (lf 33538393350157) (lf 12482723868) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609573945547) (lf 9298185947122674466894) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056395) (lf 78074720927756) (lf 2056395) (lf 2056395))) (node (node (lf 3288473613) (lf 3375485) (lf 7010591501604692099110) (lf 3288473613)) (node (lf 4228325415) (lf 1144009971319816236) (lf 4228325415) (lf 4228325415)) (node (lf 48934106587159) (lf 9372081019704308629600) (lf 48934106587159) (lf 48934106587159)) (node (lf 974965) (lf 990873291411587086) (lf 974965) (lf 974965))) (node (node (lf 7969822190145161576596) (lf 1026916381478387758) (lf 122060556140600) (lf 7969822190145161576596)) (node (lf 17114325179) (lf 8412634127599762243630) (lf 17114325179) (lf 17114325179)) (node (lf 138553499295948) (lf 1022425977131155478) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933528) (lf 7010483405318030360596) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 8412679170193105797178) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 124809335144496) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277079) (lf 101165136543766) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384593) (lf 3375457) (lf 14899478560) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1144026463994478620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297806) (lf 138552827412566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517101) (lf 5903651734897633214476) (lf 16980517101) (lf 16980517101))) (node (node (lf 1543675923) (lf 2953019397) (lf 108862791794726) (lf 1543675923)) (node (lf 16711622809) (lf 1117004865827602476) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 1022399588180606988) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 7674584203072756809742) (lf 2056419) (lf 2056419))) (node (node (lf 18143888187405) (lf 1035930177937129530) (lf 114361826410556) (lf 18143888187405)) (node (lf 104465954111648) (lf 138550143057966) (lf 104465954111648) (lf 104465954111648)) (node (lf 193520556703776) (lf 124809469181978) (lf 193520556703776) (lf 193520556703776)) (node (lf 139104127525053) (lf 91269397528596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6912598055) (lf 1035953267547095140) (lf 6912598055) (lf 6912598055)) (node (lf 8560262142083443769540) (lf 113263388508236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227529) (lf 1022421581634715708) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522861) (lf 6125057707475405668378) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 104463939911706) (lf 1204359)) (node (lf 7046897705) (lf 1144046255204073479) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 8412724216084984234060) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 15235334214) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7010609514903689986084) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 1117010363385823260) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573325) (lf 138555109113976) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 990883186882166796) (lf 17114718439) (lf 17114718439))) (node (node (lf 10201768068) (lf 139647037456412) (lf 7674728336952530599984) (lf 10201768068)) (node (lf 9224227823600260169882) (lf 1144031961552699436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900403601495359512) (lf 1022420479036063758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147495) (lf 103363622961166) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966841499) (lf 963883579015348302) (lf 14765506622) (lf 14966841499)) (node (lf 1026930679425286276) (lf 9298276001523035996206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811075) (lf 1022420480512458788) (lf 811075) (lf 811075)) (node (lf 3260675) (lf 999906879348441108) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1220741) (lf 3375437) (lf 7969741125347505913888) (lf 1220741)) (node (lf 3959775243) (lf 131948911886364) (lf 3959775243) (lf 3959775243)) (node (lf 8707800064226900869260) (lf 8265105228598277226574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355938164704931299370) (lf 1859804) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11745239183) (lf 3391859) (lf 118758262374436) (lf 11745239183)) (node (lf 12550824099) (lf 1135039055815114780) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 9372026971011221946454) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312604388730732592) (lf 8560145011103226118156) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972959257) (lf 139646903238700) (lf 7231979461982978293816) (lf 5972959257)) (node (lf 8523341883) (lf 102266258800686) (lf 8523341883) (lf 8523341883)) (node (lf 5570650139) (lf 1022431474555158548) (lf 5570650139) (lf 5570650139)) (node (lf 66527500640313) (lf 7969669061156398088212) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297089471455625232) (lf 15301640199) (lf 127556637229126) (lf 1297089471455625232)) (node (lf 127008023044291) (lf 9150512904345811009594) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 936839988602601510) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 6789122477532624715798) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3178841) (lf 7231979448788838760480) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1080966172666970140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858267791) (lf 9298194954321929224270) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 6493920523659648335884) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 3473789) (lf 8560118003799113007142) (lf 5436219409)) (node (lf 1396180759832100902) (lf 963872580610506796) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 12618104419557713788950) (lf 9372026978707803340900) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974931) (lf 6051207674188580175886) (lf 974931) (lf 974931))) (node (node (lf 3959660571) (lf 1116988374025961518) (lf 127555697705016) (lf 3959660571)) (node (lf 12819341473) (lf 7896134300734210031662) (lf 12819341473) (lf 12819341473)) (node (lf 140202833862863) (lf 124809469149206) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121531562716496056) (lf 87970862596116) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013887651) (lf 1008923973335646294) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 9371909862027747311674) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 16845766704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490077) (lf 104463671476246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646761) (lf 3490145) (lf 7010510435711887654948) (lf 1646761)) (node (lf 97318524510375) (lf 1026933971449659420) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412365) (lf 131956428636256) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 6493974566855176880140) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403094675) (lf 112159246352412) (lf 14765309990) (lf 10403094675)) (node (lf 34638710399003) (lf 963883575726948396) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976533143) (lf 1022408384273760268) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 7010510423617259749390) (lf 1859763) (lf 1859763))) (node (node (lf 10478020865789331144716) (lf 1116994971095728186) (lf 14765490236) (lf 10478020865789331144716)) (node (lf 5570601027) (lf 8855401021365870575662) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212065) (lf 1022408385615937568) (lf 123710025212065) (lf 123710025212065)) (node (lf 1139548160517701820) (lf 96766955749396) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 127005338427555) (lf 1080989263955099748) (lf 127005338427555) (lf 127005338427555)) (node (lf 647243) (lf 8486430127586663841868) (lf 647243) (lf 647243)) (node (lf 66528037642281) (lf 1044959920737026108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178801) (lf 6789149501329412243482) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 999895884634652698) (lf 90119)) (node (lf 1035923583015338118) (lf 1144039658738401380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 123158993305676) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404873) (lf 1044959920871243838) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3457381) (lf 6789194542823244169252) (lf 1812062219)) (node (lf 131403519221903) (lf 1144027563506122780) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434513) (lf 131956697071716) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 87970325725196) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 117656804573212) (lf 8560118009296671146032) (lf 14161207443)) (node (lf 11584834534455803985946) (lf 15301640236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076798002144061571222) (lf 124809469067276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 91268994875406) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805764239) (lf 13691297868) (lf 990899682912272446) (lf 10805764239)) (node (lf 14161600707) (lf 8486511175887282241582) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1022424878290599968) (lf 123709890961569) (lf 123709890961569)) (node (lf 1720444884563640382) (lf 101165002326036) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597579) (lf 3178821) (lf 14765211674) (lf 1597579)) (node (lf 11879653541) (lf 1144052852743716988) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323589) (lf 9298185946023162839116) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052578913616040) (lf 1044959922079203408) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81000833945388945089052676) (lf 3506539) (lf 7674701308757696561188) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 1144037459110920220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353743) (lf 9298167937122211463254) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 7674674273965792755724) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642899) (lf 112155286667271) (lf 108863462883376) (lf 14429642899)) (node (lf 33539064438813) (lf 1144039658134208556) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622509721) (lf 124809334865934) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040503) (lf 107761669537806) (lf 1040503) (lf 1040503))) (node (node (lf 855771900466610318) (lf 1080977169192976462) (lf 8560226106682844512324) (lf 855771900466610318)) (node (lf 98530627489893313900199942) (lf 7896125300132025040954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 1022435873675477028) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 114359142055956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3408207) (lf 999895885037305888) (lf 319495)) (node (lf 12550758539) (lf 11677319196) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 9298122896727891165262) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 15571116136) (lf 1941675) (lf 1941675))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 6789194543922755797030) (lf 7600842263877932630150)) (node (lf 3825508373) (lf 837765192095219756) (lf 3825508373) (lf 3825508373)) (node (lf 1728595) (lf 8855464099248444571744) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 114358605185036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563877015) (lf 918829990421299246) (lf 104465953177656) (lf 14563877015)) (node (lf 1564859) (lf 9150422825756193669166) (lf 1564859) (lf 1564859)) (node (lf 190221015138330) (lf 16845537300) (lf 190221015138330) (lf 190221015138330)) (node (lf 136905775456473) (lf 6936669407425293664276) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813457) (lf 16107217008) (lf 127557308317776) (lf 15100813457)) (node (lf 8486466157489772093574) (lf 125356808634426) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 15235072038) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 999889287296352278) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3359067) (lf 7674737335355692335136) (lf 1384583)) (node (lf 26941189349415) (lf 13690830876) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 9372062995410194464846) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501029) (lf 990873291277369356) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 3408255) (lf 103365233573926) (lf 10805715085)) (node (lf 466985) (lf 1144016568389681196) (lf 466985) (lf 466985)) (node (lf 119311441748119) (lf 9298276032309361573990) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 990876589946519566) (lf 2007267) (lf 2007267))) (node (node (lf 102264984453258) (lf 918836587491065914) (lf 8560145037491505184828) (lf 102264984453258)) (node (lf 12685090977) (lf 9371873826633658515502) (lf 12685090977) (lf 12685090977)) (node (lf 17114587351) (lf 1022405086678351898) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 990882087907393556) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 1117010364258517078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 9298185936127558189114) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 1022431476971077688) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326241) (lf 14765178902) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 990893083426488346) (lf 548883)) (node (lf 3825541159) (lf 1135033558861054054) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 138552156323916) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 1044959921273897028) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3424615) (lf 999895885305741348) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 15435874332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 131956831289446) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735119) (lf 7674584201973245181964) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 136348368306204) (lf 999902483180912688) (lf 1220629)) (node (lf 105016045559963) (lf 16912449580) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 16845471756) (lf 1777753) (lf 1777753)) (node (lf 958565) (lf 8560081961807954444302) (lf 958565) (lf 958565))) (node (node (lf 14966595727) (lf 1117004865827602437) (lf 108864402407486) (lf 14966595727)) (node (lf 97926681079912863791333380) (lf 9371972905825460846638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 124809335013408) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1148555360443678942) (lf 103364025614356) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 6789140497428692369440) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 112155286667292) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 123159127523406) (lf 130306155323533) (lf 130306155323533)) (node (lf 892971) (lf 124809335472216) (lf 892971) (lf 892971))) (node (node (lf 112159649513604) (lf 3408241) (lf 104464611000356) (lf 112159649513604)) (node (lf 132503030849705) (lf 1135032458745249820) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579145) (lf 9298185951520720978006) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 7010609501709550452748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214797335) (lf 360455) (lf 118759067680816) (lf 2214797335)) (node (lf 8389107757) (lf 1135039055815114796) (lf 8389107757) (lf 8389107757)) (node (lf 136904298930329) (lf 1022401787740766228) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114800375) (lf 118756785979406) (lf 17114800375) (lf 17114800375))) (node (node (lf 999903581619536014) (lf 14362001413) (lf 127556503011396) (lf 999903581619536014)) (node (lf 98531217821735768159698950) (lf 9150503897146556252218) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280612) (lf 15235055652) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 14765162516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3178833) (lf 990893083829141536) (lf 1368199)) (node (lf 33538124898317) (lf 1144009971319816220) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920481182758551566) (lf 9298167932724164952142) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958059) (lf 6493893502061884063756) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 3449251) (lf 999895885439959078) (lf 3288473615)) (node (lf 1387172460931514388) (lf 1035923578652311596) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 14430134467) (lf 9371981940512506298464) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919390896) (lf 14899314700) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416458905) (lf 963865986695086126) (lf 114361557975096) (lf 12416458905)) (node (lf 2089151) (lf 112161863598126) (lf 2089151) (lf 2089151)) (node (lf 16913268957) (lf 1022408384944848918) (lf 16913268957) (lf 16913268957)) (node (lf 136905641238713) (lf 6051252713483388846100) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1335331) (lf 16643981319) (lf 1818844) (lf 1335331)) (node (lf 5436416071) (lf 138550948364346) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 855780692867924016) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162391) (lf 91269531746326) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384581) (lf 3490139) (lf 118757993938976) (lf 1384581)) (node (lf 34637904994319) (lf 1035940071326973980) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297862) (lf 126458199326806) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389500973) (lf 5903633720499123699724) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027071633) (lf 3539327) (lf 990896382766727206) (lf 14027071633)) (node (lf 8120639513) (lf 1008918473160097836) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 9372081032898448162936) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 990879888481452046) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 1026922978548154426) (lf 108864268189756) (lf 15944730714125)) (node (lf 104466222612656) (lf 126455514972206) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332287299617) (lf 1022425977399590938) (lf 53332287299617) (lf 53332287299617)) (node (lf 208915598770236) (lf 7231871355800711905300) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 125355399856260) (lf 1135030260460388448) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564335817) (lf 9298276008120105762874) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243913) (lf 1044959920468590648) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375405) (lf 990879889286758426) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 999902481704517658) (lf 1335429)) (node (lf 7046766629) (lf 1135039056419192944) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 9150548943038434689100) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136904835899561) (lf 1022435875957178438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3178857) (lf 999900283352317988) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 17046683676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298454544) (lf 136355548954736) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114734831) (lf 6936723446222775697420) (lf 17114734831) (lf 17114734831))) (node (node (lf 83572884127876) (lf 139646432673797) (lf 999903582692556848) (lf 83572884127876)) (node (lf 9224227824150620029082) (lf 1080981565829988396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769417) (lf 1022408384407977998) (lf 66526963769417) (lf 66526963769417)) (node (lf 138555110105316) (lf 101164599672846) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14966546583) (lf 13825064965) (lf 999917877283455038) (lf 14966546583)) (node (lf 125907840344261) (lf 9371981913024715604014) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013430876934635680) (lf 16845635616) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 9408965512754617893054) (lf 8560145015501272629268) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 303109) (lf 3227975) (lf 90170691190816) (lf 303109)) (node (lf 3154485291) (lf 123151745122332) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 136353267253326) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 16846094424) (lf 811083) (lf 811083))) (node (node (lf 9961593089371192508422) (lf 3506545) (lf 108862657576996) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 1135033558256893980) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353737) (lf 9298194958719975735382) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992432) (lf 7231979437793722482700) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410069) (lf 131950321729580) (lf 127555160834096) (lf 3825410069)) (node (lf 16912982202) (lf 1144052852273938476) (lf 16912982202) (lf 16912982202)) (node (lf 1117012018962432152) (lf 1022420479438716948) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783959) (lf 127552879132686) (lf 17114783959) (lf 17114783959))) (node (node (lf 53328528777233) (lf 15033491552) (lf 118760544075846) (lf 53328528777233)) (node (lf 127008023060679) (lf 8265069188806141919290) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132901) (lf 1022420480646676518) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244301) (lf 5903651740395191353366) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335877) (lf 3342673) (lf 990895282852429856) (lf 335877)) (node (lf 59926672416781) (lf 963872580610506780) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858300559) (lf 9371972923417646891086) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056363) (lf 5682263784414951669772) (lf 2056363) (lf 2056363))) (node (node (lf 5435957261) (lf 3391869) (lf 7969822193439333613606) (lf 5435957261)) (node (lf 4228325399) (lf 918836583665713196) (lf 4228325399) (lf 4228325399)) (node (lf 48934106488855) (lf 9150621013826612281444) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 999880490666328078) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 1035923580733145134) (lf 14765457464) (lf 1269787)) (node (lf 17114325167) (lf 9298077843139431333934) (lf 17114325167) (lf 17114325167)) (node (lf 123710025162959) (lf 1022431474689376278) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531563521933496) (lf 7969714097152671875092) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013838499) (lf 17046683653) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 8855401027962940342330) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 124809469362224) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326231) (lf 990895282181341206) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646737) (lf 3408225) (lf 127554087092256) (lf 1646737)) (node (lf 91277957880799342247591950) (lf 13825064988) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8781650092566125265038) (lf 139652339056726) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177933) (lf 6936669403027247153164) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 2953019399) (lf 114360350015526) (lf 1812111379)) (node (lf 136351858360472) (lf 1135019264605519916) (lf 136351858360472) (lf 136351858360472)) (node (lf 122609976631447) (lf 1022401787203895308) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 999889286759481358) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477269) (lf 1080966172666970117) (lf 990910677894496316) (lf 33537319477269)) (node (lf 103366442483872) (lf 139649654702126) (lf 103366442483872) (lf 103366442483872)) (node (lf 1585320401054597152) (lf 1044959918455324698) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054703836) (lf 7674638249566820237332) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88859811084653856798556166) (lf 1035953267681312868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 7896134317226884448332) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 1022425979681292348) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359023) (lf 6936714446720102334490) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 990906277566218266) (lf 1335431)) (node (lf 11342766245) (lf 1135043454465704056) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849541) (lf 9298167931624653324364) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063144) (lf 16845946950) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 24740957888523) (lf 3359083) (lf 990895283120865316) (lf 24740957888523)) (node (lf 62125695688745) (lf 1135024762163740700) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595533) (lf 139654620758136) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 7674638245168773726220) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 95666437472300) (lf 7969876242132420296752) (lf 1237015)) (node (lf 1548349) (lf 1035951066443415596) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584074776) (lf 1022425976594284558) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 990896381156114446) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819030159) (lf 1008919575154917454) (lf 14899724350) (lf 12819030159)) (node (lf 1026932878448541828) (lf 9372062977818008420398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811043) (lf 1130506871569350692) (lf 811043) (lf 811043)) (node (lf 3293443) (lf 8560172037099036901396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3440973) (lf 990883188224344096) (lf 1351813)) (node (lf 11745452195) (lf 136347495268380) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 8412679181188222074958) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 2056412) (lf 1958125) (lf 1958125))) (node (node (lf 13892722831) (lf 3424627) (lf 122060555976740) (lf 13892722831)) (node (lf 12550824083) (lf 1144046255204073500) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 9298276023513268551766) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074449) (lf 104463000387596) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5973155865) (lf 139646432804871) (lf 7969849224932702535736) (lf 5973155865)) (node (lf 69823216705583) (lf 7896044228741662457902) (lf 69823216705583) (lf 69823216705583)) (node (lf 23220338762) (lf 1022435872601735188) (lf 23220338762) (lf 23220338762)) (node (lf 13872496543863466164312) (lf 990874391325884436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10625756950164750401552) (lf 15435874309) (lf 8560262142076933308496) (lf 10625756950164750401552)) (node (lf 127008023109831) (lf 9298086856935755857978) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 1022435873809694758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 7969714098252183502870) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 990896382364074016) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1116994970222805020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606508239) (lf 9371981930616901648462) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194661) (lf 6936642381429482881036) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 3506557) (lf 101166210285606) (lf 9731956877)) (node (lf 1396180759832100886) (lf 1008908577555300396) (lf 1396180759832100886) (lf 1396180759832100886)) (node (lf 12618104419557713690646) (lf 9372063007504822370404) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 811091) (lf 6124994650483552600078) (lf 811091) (lf 811091))) (node (node (lf 3959644171) (lf 1135002771930857477) (lf 7231979464182001549372) (lf 3959644171)) (node (lf 12819308721) (lf 8486430111093989425198) (lf 12819308721) (lf 12819308721)) (node (lf 15101321423) (lf 138003608682518) (lf 15101321423) (lf 15101321423)) (node (lf 1121530463204868280) (lf 6125057704176870785044) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 8855446063959214129210) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 1022420481854636088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178785) (lf 114359276273686) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7379454317793767374980) (lf 3514795) (lf 7969741127546529169444) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 1035941170838618140) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 136354475212896) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 6936696424625011425292) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 113258757996572) (lf 14899527718) (lf 12013707411)) (node (lf 33539064422427) (lf 1135020364117164076) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804653068439) (lf 1022418279878557708) (lf 135804653068439) (lf 135804653068439)) (node (lf 1728691) (lf 7674593210272011567118) (lf 1728691) (lf 1728691))) (node (node (lf 10805797015) (lf 1135009369605242938) (lf 1044957171957956668) (lf 10805797015)) (node (lf 13356277955) (lf 9150548926545760272430) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 1022413883174158368) (lf 123710025179345) (lf 123710025179345)) (node (lf 9335178535360133824700) (lf 7969822183543728963604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 783718705347707014) (lf 1117018060839911524) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 614467) (lf 8855365009061525962828) (lf 614467) (lf 614467)) (node (lf 108807751488355205353373736) (lf 15235252284) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211569) (lf 990883187821690906) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548871) (lf 3473717) (lf 96767358402586) (lf 548871)) (node (lf 1384489) (lf 1080990363332509798) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 125358016593996) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 15235268670) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885804043) (lf 3539301) (lf 7010555471708161441828) (lf 2885804043)) (node (lf 105015105904807) (lf 14362001436) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843418185) (lf 136354743648356) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 6125057699778824273932) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 123154362794012) (lf 101166881374256) (lf 12013756563)) (node (lf 1414163272302936090) (lf 15435874348) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9076770979996205891734) (lf 1044959917515800588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991349) (lf 7674638246268285353998) (lf 991349) (lf 991349))) (node (node (lf 12819112087) (lf 13691314252) (lf 107764890763326) (lf 12819112087)) (node (lf 8338874188302428700867) (lf 8855446057362144362542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 1022425977802244128) (lf 123709890896033) (lf 123709890896033)) (node (lf 210015244697662) (lf 7010609506107596963860) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1335443) (lf 3195205) (lf 14899429402) (lf 1335443)) (node (lf 12416524453) (lf 1144052852877934716) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 9372026965513663807564) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 13959454800) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 990896382632509476) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 1035953265466703900) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573265) (lf 9371954913417183887446) (lf 123709085573265) (lf 123709085573265)) (node (lf 9372026984762097385646) (lf 990893082486964236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963853893275631750) (lf 113258623778860) (lf 990906279042613296) (lf 963853893275631750)) (node (lf 68723570860077) (lf 1080990361923141676) (lf 68723570860077) (lf 68723570860077)) (node (lf 136903762043081) (lf 1044959917650018318) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 990900779202691086) (lf 7986798679) (lf 7986798679))) (node (node (lf 999887088542466190) (lf 1117005966212005966) (lf 8560262135479863541828) (lf 999887088542466190)) (node (lf 98531217785703672605851654) (lf 8265060181606887161914) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 124809335046180) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 999917874464882708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3440975) (lf 96767761055776) (lf 581639)) (node (lf 837765199679471754) (lf 1008901980485435420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 43435743043599) (lf 9371909873022863589454) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 16846225512) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 3375481) (lf 7010555472807673069606) (lf 1187857)) (node (lf 4093943829) (lf 918829986595848236) (lf 4093943829) (lf 4093943829)) (node (lf 712787) (lf 9371972933313251541088) (lf 712787) (lf 712787)) (node (lf 132506789224625) (lf 118756651761676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780629) (lf 927837189676056622) (lf 999906881764360248) (lf 10805780629)) (node (lf 17114325179) (lf 9297996778346138517550) (lf 17114325179) (lf 17114325179)) (node (lf 139103322218701) (lf 1022401787874983958) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905775456441) (lf 990876590349172756) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1843361) (lf 16107233392) (lf 14765719640) (lf 1843361)) (node (lf 8486466157489704943750) (lf 126456320278586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 16845684774) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 90170020102166) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3391835) (lf 108862389141536) (lf 1646727)) (node (lf 26941189349391) (lf 963882476215304220) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606491847) (lf 9372081009808703979598) (lf 131406606491847) (lf 131406606491847)) (node (lf 7315693645) (lf 999880490532110348) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 3441023) (lf 7231979452087373643814) (lf 11879456909)) (node (lf 466969) (lf 927853678659469356) (lf 466969) (lf 466969)) (node (lf 122610110881991) (lf 9372063008604333998182) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 84671925010446) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 12482723845) (lf 104466221613116) (lf 18143888236565)) (node (lf 12685025441) (lf 117659421818926) (lf 12685025441) (lf 12685025441)) (node (lf 17114587343) (lf 1022408385213284378) (lf 17114587343) (lf 17114587343)) (node (lf 208915598835820) (lf 90169885884436) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 92370051022980) (lf 1144031962157006934) (lf 92370051022980) (lf 92370051022980)) (node (lf 14027399365) (lf 9371972912422530613306) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 1022435875017654328) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309861) (lf 14899396630) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 999900282681229338) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1135033558995271782) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 139651667968076) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 15235317828) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 3457383) (lf 8560081973902582349860) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 16107044892) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192721) (lf 136354877866086) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735087) (lf 990882087370522636) (lf 8523735087) (lf 8523735087))) (node (node (lf 1946329107) (lf 136347495137287) (lf 103365904662576) (lf 1946329107)) (node (lf 103916399648923) (lf 17046683692) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348809) (lf 1022398488803180558) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980582645) (lf 96766553096206) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966841505) (lf 1117004865827602439) (lf 990906279982137406) (lf 14966841505)) (node (lf 11953940559313576148996) (lf 8855473078959908634670) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976714764448) (lf 1044959918857977888) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443678910) (lf 7231979442191768993812) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1089541) (lf 3342661) (lf 6936714450018637217824) (lf 1089541)) (node (lf 15637881001) (lf 113254932512796) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629957) (lf 125358150811726) (lf 130306960629957) (lf 130306960629957)) (node (lf 909411) (lf 124809469689944) (lf 909411) (lf 909411))) (node (node (lf 112159850864772) (lf 3441009) (lf 990899681167441956) (lf 112159850864772)) (node (lf 11879702673) (lf 1144039658134208540) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353741) (lf 9371972927815693402198) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 990895281510252556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825410071) (lf 125353251864620) (lf 122060556075056) (lf 3825410071)) (node (lf 8389107741) (lf 1144046255204073516) (lf 8389107741) (lf 8389107741)) (node (lf 1117015867454570696) (lf 1022405086275698708) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130791) (lf 122060555796494) (lf 16712130791) (lf 16712130791))) (node (node (lf 999903581216882830) (lf 14362386518) (lf 8560226107782356140102) (lf 999903581216882830)) (node (lf 127007083520195) (lf 9371864826031473524794) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598382910851810972958756) (lf 16845668388) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293449) (lf 1044957169273602068) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3244369) (lf 999900283083882528) (lf 1630343)) (node (lf 33538393350181) (lf 918836583665713180) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920480632667160590) (lf 9371954909019137376334) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859787) (lf 7674485122781442850828) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 3187075) (lf 8560081975002093977638) (lf 5435957263)) (node (lf 1387172460662915092) (lf 1116988373152940076) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 14430134419) (lf 9298240000213807661152) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367650955440) (lf 127552744914956) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14563942553) (lf 963865986829303854) (lf 999917876880801848) (lf 14563942553)) (node (lf 12819325103) (lf 7896125293534955274286) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295948) (lf 1022418280549646358) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641107641) (lf 6789122476433113088020) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2617548835) (lf 16912449541) (lf 15571058792) (lf 2617548835)) (node (lf 5973286983) (lf 139650460008506) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 936845486160740400) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211543) (lf 96767089967126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646725) (lf 3539291) (lf 122060555943968) (lf 1646725)) (node (lf 34637770743823) (lf 1080976068271767580) (lf 34637770743823) (lf 34637770743823)) (node (lf 8191291231262545068174) (lf 131955757547606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315497005) (lf 990874390789013516) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 1105925) (lf 8560145025396877279270) (lf 14027202705)) (node (lf 8120639529) (lf 1035940071326973996) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 1022395190134030348) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 87970459942926) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025429) (lf 1026922978682372154) (lf 990906279847919676) (lf 33537051025429)) (node (lf 104466222612640) (lf 131953073193006) (lf 104466222612640) (lf 104466222612640)) (node (lf 193520556769360) (lf 1022431474957811738) (lf 193520556769360) (lf 193520556769360)) (node (lf 1711436585663037500) (lf 990883187419037716) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 125355601207428) (lf 1144037459580928096) (lf 125355601207428) (lf 125355601207428)) (node (lf 15638077641) (lf 9372062984415078187066) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243881) (lf 15235219512) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440941) (lf 999887088541499418) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 103364428267546) (lf 1597573)) (node (lf 3825606697) (lf 1144046255204073477) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 9298122895628379537484) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905372803273) (lf 124809469542470) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 3228009) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 1450033) (lf 1035945568885194780) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 138554572243056) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194319) (lf 7010510422517748121612) (lf 16175194319) (lf 16175194319))) (node (node (lf 83572884127876) (lf 139646903238684) (lf 8560145030894435418160) (lf 83572884127876)) (node (lf 9224227824150619963546) (lf 1117010363385823276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769369) (lf 1022413881966198798) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023543) (lf 990895281644470286) (lf 2023543) (lf 2023543))) (node (node (lf 12819062927) (lf 13825515598) (lf 118760007204926) (lf 12819062927)) (node (lf 918844288368394372) (lf 9298239972726016966702) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 104463537258516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 565253) (lf 3260743) (lf 6789149504627947126816) (lf 565253)) (node (lf 3959791659) (lf 125351036813340) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 138552290541646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 127558584336488) (lf 811051) (lf 811051))) (node (node (lf 81605370723237347941498886) (lf 3539313) (lf 999913477492047908) (lf 81605370723237347941498886)) (node (lf 16174686353) (lf 1144040757645852700) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 9371981935014948159574) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 990896381021896716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893717) (lf 138547391594540) (lf 990895284463042616) (lf 5972893717)) (node (lf 1564735) (lf 7527109347266800336942) (lf 1564735) (lf 1564735)) (node (lf 9150593986187843141784) (lf 1022421578950361108) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16577781975) (lf 5903633724897170210836) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297054836503805968) (lf 15301640197) (lf 14765572166) (lf 1297054836503805968)) (node (lf 118211393151171) (lf 8412643141396086767674) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644037) (lf 1022424878693253158) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326221) (lf 6789095455934860443670) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598021) (lf 3424599) (lf 999902482107170848) (lf 598021)) (node (lf 33538124849165) (lf 1008908577555300380) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945543) (lf 8855473096552094679118) (lf 122609573945543) (lf 122609573945543)) (node (lf 1663147) (lf 5903624713299868942348) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 3416479) (lf 990893084231794726) (lf 3288604689)) (node (lf 3825524759) (lf 927843783054671916) (lf 3825524759) (lf 3825524759)) (node (lf 47834326425623) (lf 9298194966416557129828) (lf 47834326425623) (lf 47834326425623)) (node (lf 958547) (lf 8559955861018387841038) (lf 958547) (lf 958547))) (node (node (lf 1946378259) (lf 1080959575597105157) (lf 1044957171689521208) (lf 1946378259)) (node (lf 12819341497) (lf 9371864819434403758126) (lf 12819341497) (lf 12819341497)) (node (lf 140202833862871) (lf 1022435872735952918) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521802424) (lf 990879888884105236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11476983971) (lf 17046741118) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 9150548933142830039098) (lf 7047028805) (lf 7047028805)) (node (lf 135805189808295) (lf 1044959919931719728) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162395) (lf 103364159832086) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384601) (lf 3440993) (lf 6789149506826970382372) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 963883575726948380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 125359358771296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 990876589812301836) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 102263507337244) (lf 118758396592166) (lf 1812127763)) (node (lf 1531963) (lf 1144026463994478636) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1022405085738827788) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 8560027918612425900046) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477261) (lf 1080966174076698682) (lf 118759872987196) (lf 33537319477261)) (node (lf 1597507) (lf 8265105211006091182126) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 15234973722) (lf 123710025212121) (lf 123710025212121)) (node (lf 1139548161054703804) (lf 990888684977258516) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127004935774371) (lf 1080989263820882020) (lf 127004935774371) (lf 127004935774371)) (node (lf 5302231115) (lf 8265069198701746569292) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 120958896332860) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408175) (lf 999889287564787738) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3309887) (lf 114359544709146) (lf 1597575)) (node (lf 11879653543) (lf 1144050653250650117) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 1022435876628267088) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 24740957921293) (lf 3391851) (lf 999902482375606308) (lf 24740957921293)) (node (lf 62125695688721) (lf 1144031961552699420) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858316945) (lf 139654889193596) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911023) (lf 990888684440387596) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 102263507337260) (lf 990899681972748336) (lf 10256777027746147745798)) (node (lf 4094124077) (lf 1135030259721961516) (lf 4094124077) (lf 4094124077)) (node (lf 12691900407449987383320) (lf 936826794463068174) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 991351) (lf 8560145012202737745934) (lf 991351) (lf 991351))) (node (node (lf 14966513807) (lf 1008919575289135182) (lf 127556100358206) (lf 14966513807)) (node (lf 1026932878649892996) (lf 9372080992216517935150) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 1022421580024102948) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 107762072190996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3457357) (lf 91270202834976) (lf 1613957)) (node (lf 12550791339) (lf 138546786959388) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 8486466157483194499150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 1818723) (lf 1941731) (lf 1941731))) (node (node (lf 113811198713999) (lf 3473779) (lf 14765293604) (lf 113811198713999)) (node (lf 102266595197074) (lf 1135043453861691420) (lf 102266595197074) (lf 102266595197074)) (node (lf 8855446076609906966672) (lf 9372062999808240975958) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074417) (lf 107761535320076) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893333) (lf 139647037456428) (lf 990896383974686776) (lf 10268893333)) (node (lf 8523341871) (lf 8264979110216524578862) (lf 8523341871) (lf 8523341871)) (node (lf 23220338714) (lf 124809469132820) (lf 23220338714) (lf 23220338714)) (node (lf 13872496543863466164280) (lf 999881590580625428) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319065) (lf 15436128358) (lf 118761215164496) (lf 1319065)) (node (lf 7896134315035445444742) (lf 9371873833230728282170) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 124809469280294) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260687) (lf 990879889018322966) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1106053) (lf 3227993) (lf 8560145022098342395936) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 1135009369000722460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609573945487) (lf 9298239990318203011150) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389533805) (lf 7010429357724455305228) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715087) (lf 3539325) (lf 7010609516003201613862) (lf 10805715087)) (node (lf 1396180759429300246) (lf 1026922976333217836) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 12618104419007622332438) (lf 9372081021903331885156) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1666396741098553426) (lf 7305586271203111387150) (lf 1666396741098553426) (lf 1666396741098553426))) (node (node (lf 10404224881745549475850) (lf 1135002772535476270) (lf 7674701321951836094524) (lf 10404224881745549475850)) (node (lf 12819308705) (lf 8855364992568851546158) (lf 12819308705) (lf 12819308705)) (node (lf 17114603743) (lf 1044959918186889238) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 6936714443421567451156) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 1080981567239487574) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 9298167921729048674362) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 1022421581366280248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211553) (lf 990910675344359446) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138699) (lf 3375461) (lf 999890387747520548) (lf 1138699)) (node (lf 105015240155303) (lf 1080977167783411740) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412361) (lf 138553498501216) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211047) (lf 7010483400919983849484) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 229381) (lf 127554489745446) (lf 14161191059)) (node (lf 34638576050203) (lf 1144027563506122796) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804116066455) (lf 1022425976460066828) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056518695862450) (lf 990883187016384526) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805797007) (lf 1144016568860000314) (lf 14899707964) (lf 10805797007)) (node (lf 13624713411) (lf 9298122879135705120814) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 1022418281220735008) (lf 123710025179297) (lf 123710025179297)) (node (lf 2089087) (lf 990893083023835156) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 1135032459349426276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 9150512914241415659596) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404901) (lf 16845865020) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260721) (lf 91269800181786) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 7231952423892539605018) (lf 155659)) (node (lf 2751782949) (lf 1080990363466727526) (lf 2751782949) (lf 2751782949)) (node (lf 927853687049044106) (lf 131955086458956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915977) (lf 1022431477776384068) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3359079) (lf 7674638258362913259556) (lf 9597722763)) (node (lf 131403384938639) (lf 15033171996) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 138553766936676) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 6936714439023520940044) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 125353251864604) (lf 7010609521500759752752) (lf 14161240211)) (node (lf 1414164371814563866) (lf 16107044908) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076798002144061472918) (lf 9396051980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 990888684574605326) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966595735) (lf 1026932874152804428) (lf 990900782423916606) (lf 14966595735)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1022431475360464928) (lf 123709622460577) (lf 123709622460577)) (node (lf 210015244632126) (lf 990895282047123476) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 1597587) (lf 3227973) (lf 127553684439066) (lf 1597587)) (node (lf 15637749925) (lf 95660598984732) (lf 15637749925) (lf 15637749925)) (node (lf 130306960662733) (lf 9372081008709192351820) (lf 130306960662733) (lf 130306960662733)) (node (lf 893027) (lf 15235416144) (lf 893027) (lf 893027))) (node (node (lf 79174300680324) (lf 3285391) (lf 999903581887250468) (lf 79174300680324)) (node (lf 11216124826914660876304) (lf 1080989262411497500) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595473) (lf 8486529212276024311894) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 999900281741705228) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 360453) (lf 999913478297354288) (lf 1253401)) (node (lf 68723570860061) (lf 1117019159478976556) (lf 68723570860061) (lf 68723570860061)) (node (lf 136903762043033) (lf 15234875406) (lf 136903762043033) (lf 136903762043033)) (node (lf 974951) (lf 108861181181966) (lf 974951) (lf 974951))) (node (node (lf 999903581619568790) (lf 1135020364721520718) (lf 14765555780) (lf 999903581619568790)) (node (lf 98531217821732469624815622) (lf 8412634134196832010298) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 1044959919126413348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 118757188632596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3457359) (lf 6936804522011184791584) (lf 1171591)) (node (lf 26941055131685) (lf 1026916379263352860) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920481182758551622) (lf 8412724217184495861838) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056431) (lf 5534662810227242549260) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 3408249) (lf 7305703377987562766374) (lf 1140973581)) (node (lf 7852040213) (lf 11677319212) (lf 7852040213) (lf 7852040213)) (node (lf 5839151171) (lf 8855473106447699329120) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919587536) (lf 122060555780108) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416393365) (lf 11677319173) (lf 999907981276004408) (lf 12416393365)) (node (lf 1564847) (lf 9371783754641110941742) (lf 1564847) (lf 1564847)) (node (lf 138553499295948) (lf 1022405086409916438) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775325369) (lf 999883789603913748) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15100813465) (lf 16643981317) (lf 14899937368) (lf 15100813465)) (node (lf 1646665) (lf 131953878499386) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1022420481317765168) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277077) (lf 7305658333195195957270) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187973) (lf 3440987) (lf 990906277968871456) (lf 1187973)) (node (lf 34637904994343) (lf 1008918473160097820) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439662223) (lf 123159664394326) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693613) (lf 81373255860236) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 3473791) (lf 7305766428382346068006) (lf 14026940557)) (node (lf 991289) (lf 13690830892) (lf 991289) (lf 991289)) (node (lf 135804653084887) (lf 9372081023002843512934) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007219) (lf 6493974567954688507918) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 12483338298) (lf 107764756545596) (lf 18143888236557)) (node (lf 12416589985) (lf 123156980039726) (lf 12416589985) (lf 12416589985)) (node (lf 1144037465621446862) (lf 1022418280818081818) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1711436585663037500) (lf 6789149498030877360148) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1026913085091496068) (lf 1035951068658057312) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270277) (lf 9298239979323086733370) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498665) (lf 124809335210040) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227943) (lf 127553416003606) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 101165404979226) (lf 1138821)) (node (lf 3288670245) (lf 1144040758115811430) (lf 3288670245) (lf 3288670245)) (node (lf 59928551661581) (lf 8265105227498765598796) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388457) (lf 16845930564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403045515) (lf 3506535) (lf 96768029491236) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 16643981340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553310987325458780586000) (lf 138553901154406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 999889286625263628) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946361877) (lf 136348502523932) (lf 7231979457584931782704) (lf 1946361877)) (node (lf 103916399583387) (lf 1008923970718318636) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 1022399588314824718) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 999900281875922958) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403111055) (lf 1135019265209892940) (lf 114361960628286) (lf 10403111055)) (node (lf 112713432342723) (lf 9150620984139798331438) (lf 112713432342723) (lf 112713432342723)) (node (lf 1013431976714698912) (lf 10738229280) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555360443547838) (lf 990896381558767636) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 106501) (lf 3162439) (lf 7010501426313609642016) (lf 106501)) (node (lf 8560118009301034123428) (lf 360476) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793800333) (lf 126457662455886) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 1044959922616074328) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3457393) (lf 107763145932836) (lf 1171471)) (node (lf 16174686383) (lf 1080990361923141660) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556881) (lf 8855473100950141190230) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 999902480764993548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893719) (lf 126452763508780) (lf 14765391920) (lf 5972893719)) (node (lf 68723570745373) (lf 1135043453861691436) (lf 68723570745373) (lf 68723570745373)) (node (lf 1008925627905540248) (lf 1022407285298987028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130775) (lf 14765113358) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 14362001415) (lf 114362497499206) (lf 1318945)) (node (lf 118211393167559) (lf 113262180548666) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 1022413883576811558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326217) (lf 14899380244) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139269) (lf 3260753) (lf 101165807632416) (lf 139269)) (node (lf 26941055082509) (lf 927843783054671900) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 9150611994532729618510) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 990869992742436876) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 3219847) (lf 96768163708966) (lf 2214731789)) (node (lf 1387172460931350548) (lf 1135002771930857516) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1761367) (lf 9372026976508780085344) (lf 1761367) (lf 1761367)) (node (lf 1085497268139327664) (lf 7674512145478718750734) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14564139161) (lf 1008901983103090734) (lf 118759604551736) (lf 14564139161)) (node (lf 140200551866543) (lf 8265060175009817395246) (lf 140200551866543) (lf 140200551866543)) (node (lf 16913244364) (lf 1022420479572934678) (lf 16913244364) (lf 16913244364)) (node (lf 136904835801273) (lf 6936696429023057936404) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 16912523388) (lf 15571075176) (lf 11208532131)) (node (lf 7047028807) (lf 8265105217603160948794) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1022431476434206768) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227927) (lf 990893083158052886) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253521) (lf 3318163) (lf 14765260832) (lf 1253521)) (node (lf 34637770711055) (lf 1135019264605519900) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 136353804124246) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 82472767504396) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 138547391594503) (lf 104464745218086) (lf 1204243)) (node (lf 16711622825) (lf 1080976068271767596) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 1022398488668962828) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 7010501416418004992014) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025421) (lf 1035930177802911802) (lf 999913479102660668) (lf 33537051025421)) (node (lf 104466222547104) (lf 136351119769646) (lf 104466222547104) (lf 104466222547104)) (node (lf 193520556769312) (lf 1022435873004388378) (lf 193520556769312) (lf 193520556769312)) (node (lf 139104664395965) (lf 999890386673778708) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1368103) (lf 1144037459715145824) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 9372080998813587701818) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642341) (lf 16845832248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457325) (lf 87971265249306) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 990896381961420826) (lf 1138823)) (node (lf 7046832169) (lf 1144046255673950320) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301387) (lf 9371909871923351961676) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803241) (lf 1044959921408114758) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624369291) (lf 3260777) (lf 101166076067876) (lf 13624369291)) (node (lf 26941189365777) (lf 1080981565829988380) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858317001) (lf 139654083887216) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194287) (lf 7674593209172499939340) (lf 16175194287) (lf 16175194287))) (node (node (lf 10000416900) (lf 139646432673799) (lf 104465416306736) (lf 10000416900)) (node (lf 9224218816401005428890) (lf 1135024762163740716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691792317210438467608) (lf 1022418280012775438) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523817079) (lf 8560136005003482988558) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966546575) (lf 13825064967) (lf 122060556189758) (lf 14966546575)) (node (lf 8412634141899923931268) (lf 9372026949020989390894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 1022418281489170468) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 7305793440084505690132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3342663) (lf 7010510433512864399392) (lf 1155205)) (node (lf 3959808043) (lf 126450682658844) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 139651802185806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 1802339) (lf 614443) (lf 614443))) (node (node (lf 9961593105863934074886) (lf 3359091) (lf 114360215797796) (lf 9961593105863934074886)) (node (lf 1080961229026295952) (lf 1117024657037197340) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609906966728) (lf 9298239994716249522262) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488242360368) (lf 999903580276637708) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825475609) (lf 139646432804869) (lf 103366441533496) (lf 3825475609)) (node (lf 4228341807) (lf 7600896323561772761134) (lf 4228341807) (lf 4228341807)) (node (lf 1117015867454455960) (lf 1022425976996937748) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 6789077440436839301140) (lf 2039929) (lf 2039929))) (node (node (lf 10625756950164750401552) (lf 15301910628) (lf 14899789894) (lf 10625756950164750401552)) (node (lf 127007486173379) (lf 8855364999165921312826) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474179749) (lf 1022425978204897318) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 84672461881366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3490135) (lf 103364830920736) (lf 204817)) (node (lf 90671650296583557193433100) (lf 1026922976333217820) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405666967751) (lf 9150621001731984375886) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023323630321834) (lf 6051198665889813790732) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436088337) (lf 3441021) (lf 999900283486535718) (lf 5436088337)) (node (lf 4228177943) (lf 12482723884) (lf 4228177943) (lf 4228177943)) (node (lf 12618104419557713788998) (lf 9371981942711529554020) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974947) (lf 81373390077966) (lf 974947) (lf 974947))) (node (node (lf 1946378251) (lf 1080959577006932014) (lf 14899675192) (lf 1946378251)) (node (lf 12819341489) (lf 113261375242286) (lf 12819341489) (lf 12819341489)) (node (lf 15101321431) (lf 124809334931478) (lf 15101321431) (lf 15101321431)) (node (lf 9187586568371679461560) (lf 999887088138846228) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013854883) (lf 17046683655) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 9298122885732774887482) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 15235153968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277083) (lf 990896381692985366) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646745) (lf 3473761) (lf 6936723459416915230756) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 1008919572671741980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 126458870415456) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 84671790792716) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 102263641554972) (lf 122060555993126) (lf 10134659219)) (node (lf 34638710399019) (lf 13825065004) (lf 34638710399019) (lf 34638710399019)) (node (lf 135804653068487) (lf 1022407284762116108) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859795) (lf 90169483231246) (lf 1859795) (lf 1859795))) (node (node (lf 33537050976269) (lf 1080966172666970119) (lf 122060556173372) (lf 33537050976269)) (node (lf 4765294659) (lf 8486466139891008454702) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 1022407286104293408) (lf 123710025212113) (lf 123710025212113)) (node (lf 1139548161054572732) (lf 999895884231999508) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127005338443943) (lf 1080989262411497479) (lf 127005338443943) (lf 127005338443943)) (node (lf 630859) (lf 8412643151291691417676) (lf 630859) (lf 630859)) (node (lf 66528037642313) (lf 124809335242812) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457327) (lf 90170288537626) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 118757591285786) (lf 1204363)) (node (lf 12416524455) (lf 1144050653250650119) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 8855464088253328293964) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 124809335406672) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42334217805837) (lf 3441003) (lf 103365099356196) (lf 42334217805837)) (node (lf 62125695672361) (lf 1080987063388209180) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 8486511197877514797142) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 999895883695128588) (lf 17114718415) (lf 17114718415))) (node (node (lf 118207768879251) (lf 112155286667269) (lf 107763951239216) (lf 118207768879251)) (node (lf 4094124061) (lf 1144037459110920236) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509769) (lf 1022431474152505358) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 104463134605326) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966841495) (lf 1026933973664432206) (lf 108864805060676) (lf 14966841495)) (node (lf 1630279) (lf 7600977394952135344186) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 936838889090973732) (lf 1892579) (lf 1892579)) (node (lf 3482023) (lf 108861583835156) (lf 3482023) (lf 3482023)))) (node (node (node (lf 122887) (lf 3490125) (lf 7674638256163890004000) (lf 122887)) (node (lf 11745452171) (lf 139646432804892) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 8855401038958056620110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 1859806) (lf 2056429) (lf 2056429))) (node (node (lf 13892706443) (lf 3506547) (lf 14899511332) (lf 13892706443)) (node (lf 4094107685) (lf 1144050653250650140) (lf 4094107685) (lf 4094107685)) (node (lf 8855446076609906933904) (lf 9372081014206750490710) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 108861046964236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780631) (lf 837765197128482862) (lf 999903583229427768) (lf 10805780631)) (node (lf 1432213954964701230) (lf 8412553062806469427246) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 23220273178) (lf 1044959918052671508) (lf 23220273178) (lf 23220273178)) (node (lf 13872496543863466033208) (lf 82473304375316) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813465) (lf 15435874311) (lf 14765654096) (lf 15100813465)) (node (lf 8486430125394151096454) (lf 117660227125306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 138003608813606) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293455) (lf 87970996813846) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187975) (lf 3277145) (lf 104464342564896) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 1144016568389681180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967695) (lf 9372026966613175435342) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456911) (lf 3359103) (lf 7231970444888118886438) (lf 11879456911)) (node (lf 1396180759831953430) (lf 1080966172666970156) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 122610110882003) (lf 9298240003512342544486) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 82472901722126) (lf 2023669) (lf 2023669))) (node (node (lf 12550627475) (lf 1144009971790233646) (lf 990896384243122236) (lf 12550627475)) (node (lf 12819243169) (lf 9150512897748741242926) (lf 12819243169) (lf 12819243169)) (node (lf 140202699579599) (lf 15234940950) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089211) (lf 7010501419716539875348) (lf 2089211) (lf 2089211))) (node (node (lf 6778331173) (lf 1080981567373705302) (lf 6778331173) (lf 6778331173)) (node (lf 14027399367) (lf 9371954898024021098554) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1022424879901212728) (lf 1908841) (lf 1908841)) (node (lf 3244321) (lf 118757322850326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1006739467) (lf 3391845) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 97318524477583) (lf 1117005965339246620) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434569) (lf 139653010145376) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523751535) (lf 7674566187574735667212) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 1089564) (lf 990893084902883376) (lf 10403111059)) (node (lf 1414164371881812010) (lf 14362001452) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 9076798002144061571270) (lf 1022431474018287628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 999890386271125518) (lf 2007157) (lf 2007157))) (node (node (lf 12819112091) (lf 1144016568994218042) (lf 127555966140476) (lf 12819112091)) (node (lf 14161584323) (lf 9371909855430677545006) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 1022420480244023328) (lf 123710025113761) (lf 123710025113761)) (node (lf 69826975227967) (lf 999900282278576148) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1035920284480454790) (lf 1135032459483644004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 9371873843126332932172) (lf 13758980291) (lf 13758980291)) (node (lf 136904835916005) (lf 1022431477373730878) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309873) (lf 6789194537325686030362) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p35776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d844b6896b266a01ec36580eb06e5350e99986e90dc237f417887551bde05241608d42a67f1ba43708751029e1d4a56ec32b15b94cf63d888cf0f994cee2c0854aa67312c499bc5471c7539062b38e40a66b25b44b59322901347ac40453338ec20cca998c51d0f57016c3d5885ea65f1ea4461884ca65b0d84364532b808e0a4a501ca01140601ea994c0e100f54c9e0a7807a90d71c84262853d10d621ec40c88e906064c963188788a6470ad4159807aa6431a5c147454386064c742a1531f85760ae495352c78ebe1a84963531d90362084436531b8ebe1cc434c878ca5d30ce48f75287a5d21e3242ac8cb10a9226e31c86b1250e226a424c87b10914c662d390bea62f03b403d531582b20c12989c82110354c46406930f916222328ebc55d23ad4c3619c82fea617204417f5309a42a2342983c6b3052a0a2a982c331241b1d84906530386621dda980c8d510e54bfe1d08e18908323444708840a4db165c93652fd8e3e1a143c052fb8742171a94fc879253d483690683108eeb19c43ba520f8cda027c90752f9893611ba960c3fd086922761f4807a90cb219444e92c0a5ef0fe4902c4c50a751dde3b087770ef21b9c90247d5919a1f5297ac7e125e71eac02d44d9898a1362978c5d10c3d1e8e3d187eaa5df19cc36352ed8cfe1c8c975c8df0f014ba63778310a5cf19fc3c052e58d2e1b2a450c8a10c714b8e349878aa5c3027c76552df8e661e2a3cec79d11a5237e46f88e30f461e74468886524d349a496ec6290ed54a0e1fb866925054b6e3b0823d06820c5295ac0c108e1218e43c929f10c61e043d186d125694b664708862a53f14fc29e862f253d1e1e3458786a5af1a4c3c8487991be238c3d1879d11a2219496b47a18f4221e296bc53f0a7a18a436a8764a52319fc948527da1f60b547f245318cd649f2296c52d00ee14c296ac76106a21e4a94dc3310a95141e3b0929a8a03141c3768500a5a71a34391833d0f054b46202840300554b3e3fa92cd8e3e1a143c152cb8b2e172a964ceb702ee4582963c34f0f194b16110821b0b754b0e2cf85a303f9476e8ed8780a58314ec36d8638a57f104c93188390db64af63d1889b0c714aee3b6863911a2238444d52b9855e0dba95bc7a110d54ad64688764a56719a4958d2ad0eca4abe46887a310c6237c8fe52ad87f21a2c36886d50f024aae25e853aa553235443252a788020ffc01552a58f0212f625e8864a54717842e452a1a4e6239294fc6d90f014a762d085a300554a6e1a18318a5331c843c0529791b220f6458883ca52b151433c8778a5271dac46887a311be4a463918780a51f1e8c46f8782a51b1acc945c8d311aa22aa944d1d111514a1e47088a8a50b1c1c3b2528391c61e7443288df0f4623443b286d50a754a0633f8782a4ff167438886750b7549f63b5927b91a249e63d188df0f0149de82f8f9524eb05c475d525d818208f41a6828e90270a6435a47f5a4ba237a3cfc59723b911162cb8813102e1e743cf87f51112228413b85cb088a18e2939c8cb111549c6119829904e149be325864706620c428ecd1d90c7149b61d085caa4b31e2492c8270a4d718e443488b1114148269048788a4d314ec36a8768a4cf18ac31b86b504ca112a932c237060d498e29d841324c3218c4708838a4bf218c92ec8e111a1496e45887f6a4b31fdc45888e6a4af07ec34e81fe8f57229c3d5525586f60efa0f3c03b0436079a13ec04b043a09f40fd52538f8a494646787dca49f033c0da40fd81fa03ec37e411980720462926c4df09ce1bf2831c3cd07ae418a921c5d107c6490a0f3c1cf03cd492e026838107fa0ef2230c46107020ef2566c4611599492634d83fd0cad490e0259242a48f012c10f807a822703e4089524581f2051c089524383fe00a41e0524189ee13c437e523f87be115425f523d809a0f8c03d523ba0e61abc83440a7806e029a91cc35d06ce445a91ac04b246948de10d9236a20f0d741b38363220d48de02581cf03fd48d60ff801300f548ce025821d0401000e00480030002016c1d187a5105f233441752318ebe1cac914522f895201ea916c7a311a21db2915c81110321e8c3d088d110d614f429f86d50c521db2914c6a106921e32913c75d0cea1c443ba522585de0bc403d522387da01ea910d2210eda23443d18811116e0bfc31a86dca443189c31586dd05fe22ec4658814a43f03dc08b521d8fda20ec90dd1e70c6e105290cc06f0a5d485e3518474a42b238440852138e460c1c908d1ed0f0512f63ce88e2896f12dc03984bca41f11e41fa8412a41b1b9c3ba520b902620643ce87a111c621ac3c0862f0a7d479e33691e6a41347b418151e38b2a1c2c33391e2a40f1d8419883430eea48163218310a40719e42a44281834e0a040d252018b3a16e28ffc7cf11861eea8fec68b07f247ee3c086d90a7547e61918235060547de1f38750a3eb1d743bb51f38e1247c6335832b0ecd47be3918784a3d347a43d188d10ed21b443c2830123db238c8f5c8d5102547a64088300a3cf027c12e51e58eba1dd28f1c1e10b5d15ce0d78572a3c3218c43287a30f3a234447191df8eca18943c051dd8f06476e31c88e323b3235444e51d78ebe0d2c3c851d5857207fa8e9c37b07ba1c3c1cc51d191c2237a566c3810789186e11b82351599186630c80790c35) (ReplayFast.packedGroup 6 0x22c44cf87f7111a1a54138936d0b9125be4e784930b9620447ad866b0e120cd44b7893f046a4d3a4b7c493139e172c4088f5b002619ac384805d00d607ec19a935103c23fe401d913912dd3d6e19a876d8b961db274ac1f10b912046190832b12391e8e3d188108edb1c2401e8921123624743b6892c9d0b1b9427187548edb4d7c331922c8b970174035801303f63fe401e892106864dc42e5832b007200ec48d8939125e0cf40f89079058a3da22e5c05d00d6004c0fd85cb1d0a0174035801303f600e401b803b0eda25444f8833d03e241e486e8e951ed2093c16190c506c243423b6c66b03c21c2402e806b002607ec01d8d930eda0b2416890808edb201c41088dd0ed93a1601c80370076257c5008a0f03c207c483c90771eb63a1448a816b02e23fc4814817b06c63f0416990748b9700ec48d8939125a24bc346833d0e461c2433181f10b9641e26c9c03b2155202e2ca887d100216ac16485df05c21d4a2e5c7670b2a236446b88b11196223440585cb0b920b641cf85df0b4e0b0c6c953758e0e4dce33187669ff3167c7fc53718e5636b29b7c8151196202c16d536d8bbe4dae14a86c8a6d320143f7c8b10fdd4d9e84f8f8b058644da9b2c037007a12b421f536382d6358a9b0c7d502b94d7e11b82fe880f105c20350359eb205ac7414ff98c021cb44c74f679ff23d9c0b29034a6bb3d649adce8302d63fba9acc1e1213d4d5e34a84a30d954d5630093538d221b228b1c1e1211d456e262853c9fd33fa48b148479162211a7f4c5a722b539ee7398e7b02d63fa2739c16502e239ca9a8c237269f0bfc916d22d10214d36986833924214d1e15e86fca66f08dc19b82fea65f23ac966530b846a0c7498651dd868e0dc28c2c2c91107220c4588804a27307c48404f9b9102232c3f64f978b92308c17f4f6b8c961b2a720d25b102d38ce7c682c322711fce47087f29c53081c6e04e1ba66e016a6f7c69509461b1a6d6c6930f19364e01c803d1ed63e5c2e28f9a95bb2384985498f8d2217624b6c72f0a421d42498c697055e1b22490c59d1241222e44588cb10892486387860b0b7121968c285a72155124e24989310c02177c4b6875f0ca6191c3b08add08ee1b14490849b10ca364c4c789389b27198c4c792b1124921962ca8a2312f6282c49a89a7046a1c7c342866707f2219446a88431112238c22585c90f1202bc13781ef051a2572490c6010ebe1d8449089cf0cca16543af87611b25263e01b803b131d342e4588882931f37646d6824f1a1524864c8898912c6263c490871f0d0a0c942984add892600dc01e89310c0225b42ca875f0ca2191c3b086cb08722b743318d938e0e259c494898313aa26f419282350d0a0fdc95d4add8b2a288c4bd8a0b131e1c7c34282af0cca0fdc49a895d046a0cec8ee49998ab616424a6c6850b8d213e0dc884f114e1f823d4c8c30f52016a370d32f00b5124e7208add1262185c323894d0d9625b44cc86010b4a1bd437886530d4e124c3a782b500f6050c15781ed0dc248cc0ed4d618b561d9c42ec8811196235a370cd611bde07f49a344939c521b843748e1b1b26035c39b8e3307ae04e42b58493109a230c42e851ca697050403d4e41888224c44a689990c8e1b2c56e875f0dd21b8415a9323244a1d54293852b1c814d2627284ed0355350e0dc8d430a35386e50689710ea9233642c87cb919a1f2a6dfc52b00f5356e987886892e3052c4b849998c8e1944023804d08de4d243a78d5b1b7e266245cc8d511721b726dfce291c36110c69449998de6012402686e90a0a266471984d31c35356e0248d60929b24c456e8dbf0dd21b846ad87550d8a25349124dc5836e335666a87ce929b38cc6ec86f30dd2194c3238049008e012c0268d611a5237141468e1b0a0a09a4269894ca6734ce4088885b90b61f1646787c4a6830c8456d533f86422b8a99cc3d30a394cde59087a69bd31f7c0dd4d5b9ab636fe25a93388f7f0a9405887ff10de1efa6adc74f0c2e4cdc2bd933f0092356c6df82d51bd136fe0258dbea66f4cdc24d93412693012c0248def1ac24d1e16a8dc4a68b03c408e53418ebe01ec2938e40a4a306d43d8d2510f614cfe2959335896a01ea999c8cb1015391638588bb919622ec36e4e0f918621726e4c7db0f6f23343db4d9b836e350e42e8cd591861f7a611d30f102d2c8646787b0941b05344b8c0e900f524c64b68add0de21ba432386e10d921b1c3a9933f045203b4498897100f6491c02685d918462832498c93112e300ec01e8e451b5a169c707493181da1b84374875304524cfc3af86f10c8e1d8403d9247003601342ec836106b62c846118971142224c40f0832106724262611ce451b8a171470d496d95ba1bc437486470dc2350c4b6860b0d921b1c2dc87530b7608a4076803d00f6006c590c22903c925b656e8647266a25b411486170d912b7637486470dc2185436389ff87d61d424b6d3351a864ccc4ff93410ec237f415a896c93ff350c99986470ec21b2c364860113fe37f41908adc92db25b4912832112d525b6190896c93ff11dc3af876119ba2f8c4fe89ff19aa01ec34284a7096231446118b2103da0fe43368235063a366c95f824f1b914d0e075807aa66b350c99986e90dc21d4c30b861526694d064fe89ff26454cd66fe9335063a0c8459053358c8e)) (q (ReplayFast.packedGroup 6 0x1cac3c548af8e4a239c45788e4a75b0ab4154807a915f4c3c42a88af09ae4eae2ef850b0eb14ea61a486a10f214e9e2a48772a74b19a43b253a38e6648a29d0d25f0ed14e7e1989226a73b19a49c7939ba4be1d929ccd30906054e5e4238868a72b19e48f253938d3e4b7a9c8c50f238d4e3e262938d87ee14ea9c5c69f0ab21e2a9c4c237064e4aea9c3c1af06e14e1611181eca7071c343a953458456187297dc3f90a754a1e06c92718f4e1ffc15352678e1e1872909c50f0e753a1611181e49ce708ac31049718e561a7c3c54845908a215426b494d84662282236c64908d9238687a85c5236523568ab8739238d233e1bd83c091970fdc450480b8e16202a2e5c88d0b951e7e347879e8f7f032c3df48c98d1e499a3adc0610eb516e62ce85b891871c9497d48c18ebe4a1a45fc3392425114620b8450917b1bb474248b782e639ca458c041268922be2cb894c914f08a44b8489f8d0649c244bc33724c916a62ca85a88b8f165c2e341e38066078a1c5c03507150e2601a8388871b00d41c640a5805e0292050c02f0141028e01780a2823b010408e40b1807e02c205ac03f016902ce01f80b2816f00fc05b41f3808607ca088c03102210e9602283a4874f01141d343a3808a0e8a1d5c04507550ea602283a88b93165c2e4487f91aa21fa44ac8e1113d221e4708886801b229c0064829914e20a243dc8a7112d1ff645387fc8f7b229c3de4835914e20d23cbc8c30f2d20ce4618894904f230c41347e791861f9a3e7c8c30f9d20864618832901f208440748079042201a3f8c8210fe1215e43d8856907f21ec41f47d990f61f62450c8b11141226645888ae9103232c46448039196200a416c8cb1101207e40f882c90a7207c4294837903e20da437c86f11312076437881c8fff21bc3ff47e990de1fa23f2c86f0fc91e564678794904b233c41246dd91821b72452c8bf0db9228e45e86dc913f22dc36e4639914a18e23d7c8a30c711eb644f863880b71ebc02d47a78f5a016a3d2c7a700b51e663d2805a801b1e64006479b8f3600323cbc79700191e563ca800ca4130cec3468159046e4822951c67d0b2e4a8a2d5c5950b5516b62ca85ac8b5f16542d74381809a0e02227c04d089d3d6e2d08f5aa6e31d7c9b84dad8ebe36b24c7c59f131d267e24d899e927f19cc49f53658ce64d92249c75d09254b5e3af92d68eeb1d743ba52e38ebe4b8a96fc75f25bd495e0259256a703039405352c58b3a4b1292ac04d24a94976351925ca52b1d7494a537f8d164a62566c04d159911860268460a48b00e492252438442490a089c03902254df604480a6a4531d7c91441fb809607ea0fec04b03f907fe02581fe8407012c10143c1809a0f021e2c04d07890efe02683be877b01341de43c3809a0f0a3c7c75f0f1d1e363af878c8f231d7c3c8478b8ebe1e2a3c9c75f0f2508060258200a3ab012c8ea43198ec20c62055c0370155076e2d181da870b16841c241178072045a061c047018517762cf85dca43f00e490f412580920492054c037015102b601b80ac822b00e408a45bb8b3a16ea2dfc59d0b7d176e2cf85da8bb3167c2ec45d78b3e175a0f2c03b03c907b601d81ec83d300ec0f441eb807607aa1cbc03d072d0e5601e8394873700f41cd4399807a0e621cec03d07390c463b0831086271d8418943158ec20c5218bc761062d16f62ce85bc8b8316742e0477b8eba1dea3bcc75d0ef11dce3ae8772924319bc49052c380964b0a8e9c03d23a54dee3808764a6f309441268e90a6ef024c32b48d391aa234c3b353738e76231c46a88d30ec93ece1e085a107061bf2735ce6b1e6a05ac7d9532f8dfa0424997536d8c9e090c12086fd0997132c266802aa6a3415c8b8856b22e94cbe327932ea67304d401a9338a65f193404c929c88a311442bb84b8889f113c1c0c381077d4c0637186eb0ea14b3e023804b051944e6387860b0ea1437633381e104b1434602685008f131a2438f8788a0eb0fd423c844aa0b706240d085909e3f3c7c13490ee8b731c3c8fb85b8a05340140b38ea09fe31cbc28186e50ea91d6e09085270e5e140428183df07060efa3acc7590dbe1d6a7e0cdbf0b253e5e75a8f8f02e2416a7adc3e107ce0e126dfc5291b7d3a560b281711ce9364e0a181410ea935862958590933f1a541fe847092df3ea40b88ec6927f1a5424d86ca90231a5425386ca89431a5430a84a10d8d0176036806b00ce01a44e7805d1262180449f881112dd206e40d8821265d25be036806b00ce01a402e89310c0224fc91889cf007a24844b7866b133e25ac50082350e120ce49a7499f9262177c38385950cd607846b0497da3a221f24b7c06d00d6019c034805d1262180449f9231139e24bc48e89390e120ce4967803d12424dcc496493f855e1a5c11e8341246a0a2a446c91b066e24723b6c5970d121c9c74a45cb925e246c48e85970d121c9c0f882371f2d0176249805d26e2273c2e58811007a2484384876d0cd622344a8896b140208cc19d934e911b273c24985cb102201743b6937103c2223449f895f0672364a446c88d00760784855476da6e2246c2e5876d111b0cdc19e897c8fef4c044694445838a0dc202ec05d00d6004c24989cf0b9620440fd8ff9066a00f44908f5b0cd625bc4a8896b13e208cc9af859703e21c9c3448817088a) (q (ReplayFast.packedGroup 6 0x5556a068780aaa7131492f46cfa6461b36367863b0d99554633984ad0d8d230e2cb88c2aa9f1c343ba554d8a1e0b9c8a7525f8eca497c97d554b8ab21e42aa4c71b0a1e4dcaaa3c63311755516399878ea7d71a042cb85e927d5550e44388d0aa83236444c86b0aa7f12dc8e04de98f5237a2a9ec5ef0e7554ee0448314a493167c9245539868a1e32a9bd5150b5554d63c1863105fd54ce39a85d6aa6317f434886c6aa5f06fc2918590aa5b1a4c96f53df83864f7a8fbc39d07d247daa95c22703d954a697d92b711b61daa41fc83f1165549e33f865f090e1ac2a92c23505fd548e11a8a26aa430a5435948918cfe1c5c2f788910f05547e2ad858eaa3b19743b5551b8dde0c5a43fc87f115552aea5588e4aa3317bc2d595150e79545e2f785a8aa2b21fc46348b58fe222d2a89c65d0ec9544638483210ecd543e9448780aa1b19743848764aa1717148e64891a5121ac2407c76d03e2224440782dea7eb18249fa85dcaa13185c02e807aaa0f12fc30083c2aa0b1d243a186fc823f009400f811f2941540e09281038206040437e5501810e036c05347c1906e1f0221fc63b0c9210e221bc43f0c8210da20fc433083e195aa7fc3c906ee04443e48388a9fb051408a54fb8b8a07caa7cc141043e0bcaa27c52d0a6e01d4a278620a9ef00bc0698798a9eb16c42118396a9e7190c32a843aa9e300940108162a9df03cc0b281108fa716043654473906e1f4a236c46d08e553b634c8792903f15ac8e347b58712207c3da54eb81da1302a74c4290981539e07384bea9cb0f8c1e154e38c76192421d54e19612143c57f47c9903e1f22a6fc14d0a69537635791cea9b701e403884bea9b317841c5528d8cba4a32a6bc3cf0f51535620c842b0cad534e11683ef0e9e188aa68c4590185533e0828089061a058aa66d30f1145532e2db8398a993041437e54c781e20442a62c1d303d1530e10d81faa98313b409254bf899e14baa5ec74f05e552ee2908124a973022405454b780fe02cc05187b996421ee205ac07f016916d62da8398a96b52cc450881705fd52ce36b94b18f0652be8f682fea95b088c0f4528da51a1d923e7c12b294a03d43dd87cf0239227601e889ca957220439e54a98e36143c26b54a78196032481f54a5810602caa51c0d7019a3b9a88dc3d707a2446a437c3d71c451e9e3d3886f0bf552862658502a93f08dc13a48cf87ba233aa4ec88111c9526e9008393119d52662ef8758a92f0e7c26e54958cd61daaa49c149023152463fa876aa91f0aec18b548d81c602b2a45c7c50f99522606d80aca90f1a343c1548590060b2aa41c643062d520623c8c10a8ff084c979547d869e08f496386ef063151ee3808768a8f30c4c18a86ef0c961e32a3bc23d063151d61fb8414a8e74bcc42f8518a8e331b4a37c50f192551b63868750a8d719a43b554698c960c62a0ac50b282949663469258a8cf1a6c39a83bb0bad51960f0870b0b55518e190935ea85f0d14198942d285e4792a30c71911755126a248304a8bf0784164545d861a1bf2a2dc4bd0a7d516696886568f130cf43c4536da6da0c5a93ed27d22ad50ae3c787910dde50aaa10c69b2841503e387940ea8af18cc29d54558e561e3a1a4c6a10691501e3879406971b1a345c6545386720c9c435c15910d551469d6828ea7e71c249f9544f8e6a17729ddc6692775478638491e1253d1e160ac83390f09513639a85d8a8971c9c0f8876d26234c4416c48798b2e1c9c45d478590f21e12a24c6370a7d2536347894ca88f090c18a54458bbe1762216c42d0cad510e19694418e121da2a1fc89511a150f696c853ea5eb4bd40da543b80f250e603a8536a86f4c7429f54358e024e92a19c32d063e2f9aa18c21f040150be31d8643118150b636f86e70f1a50ae325831096570cb41948b2a86930d243c954298cee0e62a13c6a30cad509611a83048dc30f6410c84918dc21242942c6632509508e04580a6a81f1cb4a075421877611aaa0fc6fd06fe0e52a0ec7310d321e2aa0dc3412799506626287210e0249ee8f0853b0c5218bc93d8764a3bf21cc438879d23a2477aa0bd1d10a7618bc3c054158bbe1d42a09c021057950462ef839f0bad503e2ff92c4a80b4adc29e52c58bae176c31d869d258a50140fd540d8fea1d9aa05c69d0bad50260e981e4a80f1cb42ff87510ea6142c17784d7073e175c2ed863b24ae50160e785baa8070dec1de540190ae22929d9c54527654ffe1f083ef0bad4ff645d88670a754fee29486070ea14fe6834906508863bb29fbc22103f54fd60eb81faa7e70cb43b353f18712207c02d53ef8cea1c443b953ed87c20f8c3a853eb91861cec835c88711891846835906509a63efa2dcc6110b710e4e33b839324014fa645c88e2a7cf08f414953b58cea4ed29f2c70d27060fbc3aa53e38f3a231a9f0c3f527114f7e2528590a7bb009c1df53db845a18729ecc7030bc61cf29ebc28f052208ec0ff53d589ae4f4e42a8866a7a31ffc3d353cf828e04529e6c23d06214f2e9dd853ea793078440553c781fa04529e2d07320d61ce482753c38f4e1ffc15253c189324efe2a2858e91ab23548e753bd9fb2134c8ca53bba4be1d9a9dcc66b0ecd1e563ca87b8a76f1f2c3cc53b58e224802933c72f00ea149c3ac92670ea94ece33c8772a76312641fe846aa75f) (ReplayFast.packedGroup 6 0x8dc45f5695814e10dab49c6910bad5a4637686e50ea1531e09494c68a374bcc42f851aad1f19bc2dd54c9877a58bc1e04107820e5322b46c07f018e028ab45c6770b755a2601a83d125e55a1e00c801102920fac03d55c9ab92028ab42c56b03715a0e1f0807aac4b020cb12568182ce00bc06b963d825658f2b3fc7470e9a03f2b3ec0451bd1216e1ef845907791466088885b0a310ea61d4883700b50a161428656abd7039caf5567ba9ae1eeca5256798b0659de0a68536aceb11cc1d356738b8607fab38c01f014d52f60a794bcacdf17440ff566d82d65962b35c3e9073159a621780a8accf053c3a783ef0a65599607180a8a4a7494c0da566381c6029ab30c37b07ba0e52b2fc425097159761f3852eacb7034c20680a2acb30204051455f8e66157cb104dc58256371408e5657845a01eab2ac64108e9594e03f80c701655946305964f8cde1b22b26c0ff0249592e07b89caac931a7c3c8564787d6161c29a54d7808a535ab22c011003201eab21c1d305795906007801700f558fe03780730a6d58f602092f4ac7722e444492caac73001c05156378e5e1cb41e05635808a0ddc9f85633845a187ab18c4a51b7d58be34d85d8a9df04c4a77562d8116023432b562b87d6050c274852ea9970fa4a65562984de02c2b13c21b2b05589622180b2abef00c4afb562386ee17141d2445f806e038c03d445388a6117c32b483187920ddc1d18389104a20c2b10c69f0f25587e3808766a727157c9c9561d8cde37ba234c46308d2195a13dc27b0506195ab0dc4d30239097e12780a484af095c315825eac3300cc097804107b651fab0bc3c3078a01ccb0ac0230185584e0a48114a43301cc90c5611845a08942dd560f897e12e4b06c6730879582e048827b018558260db92530221581e1ee84672805488e0769222ac0b020c05848b7916e394c0b48e5aac07134c6ae5601811e4a723e7c0c90f9d57fe6b7856b1ad957f62b58de4abf734bc6cb8ddb058a34c2af4c0c91a3d38a669681351b11382e2f48c809c0f381c70583d11c45369eaf48e291b4d57e609c81311a7557de97987c7022157d62ce85a3295957ce0a48536abe303640658d1eabdf0f9c1cc4d33863e2f1a697d5ef1a660afc69755ef85820b0c6cc55ed81c2021caf5c429015157a6109820d1b29381e1ec83d51c0d579eaf3817302d234aaaf3cd3302ca35a2af2c0cf01ae33faaf1c42f0735578637191e4abbf388c2b58e2eabbb021c0614dd5909a123a6d7cdaf1baa08246e04daf842e08346d755ab87c256aa716ce210ad638b2aedcd3b0ad634e2aecc6c527b5575e0b280f32671575645088170609574e55b8e429123196c4484ab78b3a167c55b55d18b0a1dca0a2c14502311f663ec8818ab9f32142f08c8c919b04744668516ab7703e408b4ab7956e56ecae6c5e90bde2a92ae5c7b7016157263d881b6ab8f16742d195929bbf378c6ef840d19f51efe02182690f7d360e2d38d82ab8b04ac08e55c3808a01046a855c181aa49c2adfc6eb0dee167c2d085050a0611541df55bd9c8638c439c8decab7716742cf8aaf0bc62a9aadcc0bb08e156de2cf85a303fd56d618295b38c6e1502ad8c59d0b4656be11381e8ab5b16742d08398ab57167c2d084e5078156a659080a0ab4f38c4713856b1b215696210839787ca0e5aad1c2d51a8d56866d38d3f058637aa55bc59d0b3e2ac65548ab70bc22ac2acfc147023156762ce859f151a2a2c2f08a88ab370f940738425098156662ce859f00ca018c30e55979b2e169c6ef54e981ce53a2acac0e7097127fe37586e307da27fa9f6c6eb0dc64fb2ac9c22503d1564638585a7059138566be8d77058634b26acce151c5a134c6ac558f821a0b2aac6c59d0b3e01dc03a861cab1721b49898300aaff0fe429f54f987da1b14a60c0ed097d1dee388877aa5e319fc38b878293730f8c4dc45d38082174c76f47ab8f56145a795c63b0c860a3a694c1d70579272e0a194c09373088497845d586f60e622e9c0451e4e563c2ea80431e06011479392431e6634a479589b900ee01e4092802503fe174ca7c49b99a523cac0228f2700863c0c9218f33137204940a08f130eb2272a4dcc5d5008a3c9c0138025078256342e9c0451e4e010c78185d30dbe474c387957f1e4626e477b4d29808a3c9c0218f030baa050c1f081250a6603dc3a6870f1dae3c4c0f382c31ded17560218f03008a3c9c6948d272b16050c27683e1024a009c08185d5078113f627a84fd0df9562eac580451e4e563e27c8f30ab173cac0218f03008a3c9cac585d12b0a3cccac6c0431e0653e6a7c8f1313971ce44e5558b80863c0c0228f27119e3c8c91b92431dee16fc79989b98b4e26e2ac4c21f03fd561e07b813d024956162e885d50ea1560e0e781e4ab03087411585daa9531314a54557f83d2079c11385d8aafb0ae41208310aaf717749fb85d6aaf317041139200aaef3fcc743816b1eb955d60a48112aa2f1c0ca8b55398e5654e284eceaf213a093c88555738ce612ac1c7843896d32b1c0f08b68aae31b0c35f8656aadf012402381acaadb13142a0556b868a4b5aab4c6cd06ce1d62ab3d22500f6185c3ac55658e461e0aab1d279118955860f090beaabf08940f6555d8a12050c29b555b8d22180436355598d2654e2aabc721098a49ea9ddd3bb271d)))) (q (q (ReplayFast.packedGroup 6 0x5a962b296a4af77126cbdcc3fd08715ede20d8656af6b4edc08e56218aca5882bd9c0952ee939c60bb8e70af630ee4abd5773adbe0fbcbb9434f869e4f32bd7c71d11295eb634c85d6873b0f9c1ce57ab913221dabd4c56529d95e9e01e803b0b815e960a18508af47017c01557a18b2e1a1c1fc88a0a8c3165ca304807900e2372ba8c55b2ea152ee29594baaf3f1c3cb93579d87b21ea2bcdc6a308e15d4624c975096472c8c2f08b28af331cb42eb5797869a5ca2bcac6e70dde1d5abc9c5df2f2319dcb64578f87ea22823fec7fd0fa14f86334868f27c15e3634788a0af17012c02685dcaf130fdc209578783e2227a2e4c67d0bd21c642e455c98102033c0b395c8af0b19dc9004827909a209c1c557838bd21c6439e57818cee16f2bb4c5972ed15dfe07e8116aefb009c0149346aef7165c34388a0aef31a1c95e57778c6e0c1245ac8b50d695dd60838162aee701d431157718cb617bc358576f88f61ac243fc87f0d615db689a959f1f0d5dae96c8540aa8f551c2a057698e4a22eaa22c11b0a111f9692d889904e21acc0f794448f5b20b43d6479b8fca1e6abb3c3e707295d9609a851aaec70ff421d57618e3a22eabafc09f0cda096abaecf871d5a05c4829575b8cda2282bacc17720a55d5e1fc8540a0d707c48355001847a0c52218cf75200205ac74e441d883a10c432b5477869e51daa8cc65b2a315d561fb8540aea758b4054575187fa4ad2ba7c0e501595d3631d974b8c9210d2ba4c6830d655d1e2ff97458e5a1762b95d7272e560e52ba1c027022d5d06b169380ae7f016c429848eae7b1c3c2ff940f2e7716ec2df83dd06f619dc1ca57399efa402c0b58ea4877301341dc802aae6f087c0fe573581ce4df2b99c5e119cd5cc644388a8ae5f17a466b572d8092011c0d55579aaf21884900572bae4e01e41f481e50b7541ae38c867d0bd21724835873cac77198412d48a58e52165c1d0963b114a0b5c42b84dcae53156c06081a8ae4f1704abc81e4ae4b1c5c3908c6eae4719cc34a83fd133e11aca8085d508714ad635192b4ae4308f41a68318ae3f0ff4339899f2a0210ea31cc3f70c724c4c98a52aba5321314955571d9d624054b8dc08901555c6611b880d83e20b64138925b10195c5e85582551d755c5668588990b5609343595713817611b2604ca8f1812027c58457118bbe0a54366570f82360692917c4af245d5c361938325145d5c2e2f794ab25e15c263388dad0dbe4792b83cbc702b22a32b82c671160d5c0e11990dcae0319942ca81e104660ca495e87eb23cd5bfe395878ca62307c498885e30ed95bf638585ef2db14f2e1fb93caadf718ec36f878caa770fdcb7555158cce1c2c2f796d92a2a5192743c09f06523a1a045c0ab011654eab7cd49d25e15bde1958233053247cca31d0dd0fe22372a06d40d0f054cd62599334a61354449849462adeb17843b656ef838a0d1c1b75525863a5492705c5ef1c155b66173871d0e7958ee2cb963aa89f0fbca2755098c2a54229b6c76126d94afe1fb92bead9f1974b7755078af6541ab04c1312c11146609a8518ac6b0f24b1a53f58dde4fd29f5c72527d53ece0268fb2a4c70fdc931534d8e464d32b62c3db2d89371607a8dc4ad331c5cb4c411f80d2047a407c727101d526e33b949aa96718b4a59526780ee499ab58c67f2ac959be0a096ce827f012409f5625819a589212fc0d104bd588e1ea9622ac3704bcb0d54b7818e52daa7dc20d29f554be2ab952ea7bf156c9ef53fb8e5a4fea9ecc71927b1591e0a196d888470fb421154f587da53d2b15c3e32d61582e0a69646ab9715ecb1554bd845a52f2ab9c2212cdd54c61ff9572aa2f196ca8b48c38d0e230aa53c66f2a6116d61f485b4816b031c05a54a3819a529a458c0d929451fe609488b0854b032c15295cb0ff1577606f960a8ba700fc2e945d587ba175206dc0db2bb95bce1f395aca9db1cc4a76540387ba500a227c3df089d124e31f8492a4ab0f7492a56f18d460304149530d846a4c32b77d40d2ac95bb63068392add7056429f56e98c5218acb758c75160219ac3308c7d18f21c443ba831b06622f0454381592dd15bae3338b00add314fcb73d31d06095b9629f96e3897a1e0ab70c6250c5652c2b6fc3ef0a6d4c9e1149326adbb0fb436296db8456188ab6cc4ef02495a2e1ca968b07315b5e1eb80d90f315b5607380acada70fac29956d187be11541e156cf85e61cbc09245db8e6a176ab66c07900ee07ec0128124ad97010409787a8ad931c3c2dd4287847e0a1c9bb56c78d4611bab62c2192d8704ec3d456c1ace20452002c035104e1ea40028388ad7f03949be56bd8c96195423a56bb8f62493ab43c0e7085252e2a83c45509ca541c29a45b182925a1c08a4423884616c41ce56b981c2030a911c22b2445025604b80950cad5ade1348a26ad6b03b411586c5056d5ace07584c0ad63173422b83bea987073ca6156af88ba5ab607084b8a6871a541fe86730cad04fe09f934290130b7c40482fead571ccc6d6528ba5161ad2b54c70d276550fea1f93f2ad4f1b943768754917b140439788bd09fd0a461ef83be85130a44325828884eb1a0c13a56a58aba158c61c477b8cea1deab51c6010eb150a6a14843aad43236468585aead3f0abc990569d863e0c02b4dc0e326f95a663809554ad2f) (ReplayFast.packedGroup 6 0x1b2436385d7056a0ecc25c52b9868e4ae2c55c3eb097162a63c787910dbe18ec8f25523846e548abd6c7312f595546256843b086e538c1ff966b2aa118d6433886d11764c4c31a8304b14f126c23558a5863a2ccabc1c0772f055ceea61973ab1471a848eb58a182e252dac4fc54b2389627634991d6b13738dc45d58998cea5e9ac13c5fd0b791e8e3d191e6af8701bc25c578f8182485abc1c06f09755dc61a58dacae2b1a0424086b0ae1b21b4989980d16655c2e1c385df27695b96399834b2f855b86173873eaa5b1554a9655b38d021204bb84b4ba3d64aa4ad944898a1e31c2174d2e905d22d2c47191eb09115b6634a846ead3b1b6c9c6545989021ad2978c0cf25e92bce32f8af296975c34b7048cd8d2a5162448c12f1199120e24184468f570564b4e44899616610c54844858cd25e3a175c7052db10ba6174848505d6122454345bb846a1984450448986724bc447191eb11ca220499988e7108e19fc38e82e70e0a5b64bc182d90e7e177c54581ef0a1e2a14a3385db2dca609c539839f0a72120422342eb86721c7417544858b760ce438e8485151a1dd491386df0dfe4ba454488e505ce4ccc44082d92db24f640f785df131e2a2a242c33905d7056490596e485d316ec19c871d0ad24a549138b4b0cfe4bc447288812e2a28bc573892b124e2c0c0ac87032e162244a9e981505d60ba424284890f555c5635386612e292d2e38e8b4b160e2a3417a97072416610a5a5c5bb169662645178159063e4052c4ccb4b0b761c7418e96ef296240540ac8a42969716ec38e81532dde2d2c5178ac7312f0c7ca584b4ba52a0c74a58971d1486027c5a54a35863a0c7c51a553d8e0654f2c4ac481090e2fdac49c0d525e95c562dd83390e3a08d4c49867f25e24d34473832315121c0cb8a5893951a0c8ca589165068e2db2ba5d4b116d9547e251951e8f3719cc25683ef07ce5d2caa841e38f36078aa9ad53530f16246024812126695b9618386310c6e5b92c47c3f92dd56236a2d9878b0af0c7418f8a388b770c6cb7085bb30ae4ba2c45c50f0ad962261ed87a8ae530714b94585791c647acc2b5887868e1112c42d31311d6206495b84c50f06620e3178540b0af0c6c9869857147961ae256986aadfb0d1c14556e18e3a1c04b7056bd8bd2230aa59c67126ad16ee38285ba96d30d1cb5e45bb86360ce438e94b31102200ca5882e72db20b242ef81dd0b7649fc19c8b6916065bf45834b69afee078464145bb83ba19c4c3e85bb16d1620636d8540aeab0564baa58378d2a60dac3fc4810ad961f63388930b0e708d4c39554782b2551ac3dc33910d5615e19c9856b0f31a2c3c15877868e069ab70c3392dc161d67c58f5902d205d47a494b91ccd5b4eb69814f0b1961ce33f934cb0e3190432486c8b0df1cd434e85d8b0db01c403782f2b0d719cc3ec56d38b1a5b4c2c7586986e609f41b65867895a1b32a66c597299a1db2c32c54f0b19618e2ab952f0b22147c99158618c061cd434883b30bad5bbe15796eeb0bf06940d3834701b55a5e34696968b37166c44a43918cee4a9c1c8802aae530d1cb94585d853228c2c1ec06f30790e461c88434b0b70ca4c2cc23305325d7ab1dc2370646027c14c82ff0f4658eaa99c69d2a65615e0ac8300b0ab056444b56e1adc25034318934ead9f19fcb6757158bde5c52c29c8030591614603782b6b09f459485582c51f296136255838f0869612e024804703455216a4288d6b09314dc2825847a402598496258458e665f0abfbd7f725e1610e191930cb08308d49a6583f83e2205499982d8b07b04840de97d0b07717a438e927311021724168873cad7b158406096bca8230fd43589411088d60e603880b927ad229634388a4b06f126c97756bd8d46519c1dd92172d7a11b41fe828f07da0abca7558358bd2225cc19cc230ed960c6498982f851208849eb582d86565032c15c3ed097160a611b97f4ab6756cc1835827a5d25f4c472862d117560963b2945791ae234445d92d928ad608eadd811705760c4ac10c2352eb70fd4bad581f84420802c0ec1f10b91606e2f485c6b0331c5c97358178d1a60568ad84bd897a4a62c09c67f25316046157893eb01f02540b157d38f022394be988e2ae47126cb91580d86465092c05c59f0c32390ac04c65b053251947cdcf9b21b959960449664b00f0a541708370b00b567c0a2836c91070784a328883059d600e2ea84349ebb07841948f5c8fb30abc97241798fb205e2c00c71729615ffe0b28fa6a9630cec346823729615ff632a828eaff719c43bc57f9a42a21f2bfbc8e323d65492bfac68f07ea4af2bc6c3f92f195fce06081aaafe31a34b4c57ef8cde4802bf6c39107095fae3458780aef3165cbbc57e98d0a4b2abf3c33b290d5f9646d9442a7334e643b457e3846e0c12660c5ef19815f8632d88a0afbf087415b45bb8e2216eabeec09f1d415f6eb6a974f0d955f663388772afaf1a34a0657d591025e0abe9c8bb2552515aa9ac4bd25f552ce40a95348dbb52cc36e88bb262654d64729534a96718d4a5957d18356069c04780c2814b01fc06380a4af9f0f9c29b57cd87c61402be5c6e50a115f262cb83f92ef15f1eacf8faaaf8b41bc7d581711d915f0e2b1878e8a8705642a157c1861e195ab8fc49b2e3d5efe399856325a95ef6339849b2ec5)) (q (ReplayFast.packedGroup 6 0x66ec6d559e183c22b42cefc59f0b3a08b430f99dd80ee0bcabfcd4652ff25492cedd36912fd676607299d7ac82029aceac3ef33a14d8e9b199d382e2059c69559d1845664face7c6450c7a0d8436559cd8c8a18f499659bbb3764cfe195933eb397191431e86cab393193431e84391c4e3424706840d18195e8e2d185a100ce5e8ab0fd61f0e79671e11081fca6c74d8c69659c5843a4b0ace1c59f0b460acc15781fc9a6b36746ee82c31a69670637586e30ea966fe6d885c51bc136d66ca85a71b6954468f9951115c5360e64885e3193535de6c18d76ae675ccc66e59bdb3762ccc18e8d98b37733740f08b329b470b0c6d159b98cfa1a0462d59b78872153acdac321059166ce6d58dd7049e3422cd8cdab1bda0b0c6a059af84424b0acd6c59d0b3e64a603980710c395cbe2cf85a13251336e2cf8cda964716742cf8b2299b7336c2f785e119c9336e2ce859f2e5e336acd5c6af1bad66a60f08b2cb34f07846d553698e1608d40f090dd26d20b22704cda50b4e3822cd2c75507de4d12b00c0ff2c01668e1f7861cb3430b04161909ab33f58fcccec3eb097d60261199808b3370fb4c9f59998a4251b2ccbc6430c961b22ccacc97193617bc64459938aaa1e3acc8c0cf026205c40da532987d64ca2cc7d0bf2262093c765598d8cba4ac2bf4d2fd25425fa2cc5d0331d06093c82259898302472acc3d06f238a15ac8df5985a25242dc1278ec2b2f365e47645983807200dc01d8f651d2205c481959818aae0714be84911865224429dbc3d5276d65fea428766b2fb19a438085e92a824e92cbdc6150c2e01eacbcd06f02e2059c7d581132045595631d9654b2ef126423653738e024dcacbad1c1236e110c798597389024702cb8c06500c214ba97cc695009a011c1fe92f8b2df15b4439996da5524bdacb5cec3203a05ac7d159698d16634acb3c5e1178965961fc92aab2c70f841f5846ab2c31804bcc595f865a64ea403c32d2886201c16759058cd66412751c3e1139613b401383bc9d2f3a5c751995d843e07eacadc049009a142216fc71f03e24b4c19e88e711ca4c3c99982df2fd1656631b825cb2af134c7f25955825204ac7a059538ac2069ab41c04d2d05654607280ed29e549e693c8838b29f0fe49028d5b24d94c2e47191eb2615653692a8500a3df23a48f7594b8d123902ca4c229056d60b6335982cb28f08a4c3682b6b10b19ac1978766a72f0fe497b939708994e7619692eaa64b05c47554b4b8e124e72183c4c5310a2d2c18388e326495d5e2629756af370ff4bcd48b58cbe1a0c14c88b52ebd05e60bc8304b28b0f7c1e0526d8e4a49b2ca1d215266d60fe393983eb2830c8c31c57e18b2a5f82916d22d060964fe2cf859d0c3d52be3349788a69f52bc3c186d1269d64f619c96b0b27719743b35939864a08d440c9314b26f0564a1247af8b2a19941fa87ae9c830cdc99b81f11c8209c2c9ac2b904820c62c99c1e11b3964c696c91d10a7e14f431786d90f05620e8e892d9098a620c94c526d8d0e49b2c97c70928ad523e08b95bb291d623633493f2ae770224015526587f26232908c6d90676484493252c5834e023c0d5449d893a56e22fec5fd258a5cec2ec4dada63636b466f58a787fa629a977c69325dd64b6193934e869315741a452138e36484abb7c6812edd64ae348957ab2530f8c1df494d8b2a2532c93c54b2395649632a8434b247447c2d3908eb24358b4053591f8aae1b9436f85230242140ab0fd3e32c3d5be62ef839f2f5954f638b96f92a79503619e940cb23b0ba45e0576f8bde5dbac8dc25d01a20962c8cd9170ae20354067825ab22f0364069825ab22b07141b6484f909e1252c89c55709fd505e96c9416b223027c764494d8cce2532c87c68b0d1a2cdac86c32f064a2942c85c71730325274a9e529f82b24a7ac84c721153116262a78588b20f0ce45a1590584664762a22c2372f194b8e2ae92e29fd33fa484c42df85be0e7ca22590386762deac80c8d123a24a42c7fc5e1118563f607684bab1f70adc1b858f1869663c2c7cc7f70ed163de1da8508a6c34d843e158f58d421e329b9c7190cba17a49b945c98cba1724aa18764adc75b8c8ad58f386a263c62ae878ea9571c5ca559818ab9f320c64985e31915382e70595ceb1df01dc03a861d0eb163b630586ccb1d711acc74c3e107814e6e33486d90da24e6c9c6565787da595ac73c3f72555639634f91d6b1c719b404f926292e315944b858e18e42637e96c91d10f0218bc90258dd890219742b687f70ec9636e1a59370b1b30d2ca2a58d787f2635634592aab1a71c5c3c058d191a2474497358cf87d611b2c66c3ed27b5632e46891d125a54b7e2b192deb193030423758c7843a075413c81fa8f271cac3c958c580fe02c2c61c70d0ee5487604f866d24396306055971b04860c5ac5fc01f00de0452c5ec329230962ee0728436b0a747cc19581e130a6235aa13c23d284d5f26be488d0aa77206495b953ab17349fcb1385d8b09b0ffcc26580b8b3a602abacc1712eb1047e030811eb16f1c84c3c57e98e3e5fa2bddc6732f7551963339464a87f1c24a1f483f907e5e228c2c66728ca07848c258b58bc63362c59d7d101be06aa4b7c96f20d9308e99b8c23303960fec1f9336b163007c06158af824a007c07f80c3035162b639a869128ce) (q (ReplayFast.packedGroup 6 0x57ca6e3c63d0dc61dca6dec0e7085202b25c5c047171536ce2cf85a13289366621485489af3168c2d080372e7535a610e827f2585359604080d101413546463873a9a9f021c9c04a258526336c147419b8c8a18f4ce1819b335e1b220cdc19b0c7a24c43ec82213335066e37586e32bb2066a4d4c5e30bc2324a0cdc19b0ea524f6023804b052503de49e8ded01ee0b442cf85a3144a03dc19a893d1352390c6a6c6450c9e16742cf819b05160abc68c86189a970b5c6a64961a88a236207bc0f712c20d5c7024d198dd616742cf86e3334a1d4a66dc59f0b4608740ff4b47968e012c66d4b23964635f266dc6450c9e0d349958b478df256324b0c961068e26a45a34b8b8072168c2d0808f01f200aa5a3c6450c9e0a2c0cd8e02935324f4375863d0dc6177c498875319b525864b08ad113522e742ce8b8b0e0e292cc4288d91a16191431e94650bbe1b24cdb4a1182ca65fa4d4c9a9127a37b24d4ce0501ee0cc44b082e7068e24f4375859d17162d1c5688b9b2ff2177c9c1419b8b3e168c11081fe81ef258450889a901ee37c209ec7db036903de2cf85a301ee36cc1a3820281ef24f46ed82e50b3a168c16a8d4f01ee066c03a813d03d234ba07bc93d1bb616742cf85a30b4203dc69795b103d237e403c85c51be6048c1e0419b832206140cd8d691afe346406496050f6e1f6c0da81152bcd26a64b086f913523544a0d8d4a9aa32e741968a4a9a974cfcc528bee99b3352c6ae85c51aa1335e322864f2df92e5e6b28d4505aa359a591d5a31af128462cf89a919ce25845c98a11068e37c2508c59f0df2506c5918bc4935318f4af0496192c209844d481f1068628424d4c59f0b4628924b0c9a90b3e168c130820312c2370a508c59f0b3a335c2d18b2903d664ca4d4c9a914220c6c9af8817261e1db45cb4a118dc624f411b859f0b460984101859d0c7a479466c837306d606346de81f119ae339c55a870714213366371863d23ca26a411b82f50b3e168c13082030b3a0a54afa8b970d1207c472099bb1b292e5e2ce859f19ae5fe45944b23864e2ad2512c2031b852846331992c93531bac371893d0bbe1d4caeb4961978a07c45a3493d9352390caec89a90c8a167431e859f1646258449e86c919c207c4ae399a91b2924f64b08b2333920b8432786f90b3e0a541ad8311127a33845f487270d120cdcb8c493d845262d40a782f30df26724327835b06220a54371863d23ca26a417086450b3a1b1c15a805d07d64c8c5018a25127a0cacced496196462e5c37c99c90c9e0d6c1888229052a1b8c31e91e5316a053c170859d2bea2844179896119b22fa4190936916592586371863d33924794c5a89a90c8a1b1c49882b500ba0fac4b09224972f2c8c371863d33924794aec89a90c8a16742d186c919b6677c5cb82ef337a07a45f4832133523662591d9c92bb21a9c59199b7337a1b8c31e91e51b8e4bfa591c59d0dc618f4ce491e525fe193c37c859f16460d6c18899cd0642659c5f259cdb39237ea6e3d33f1bf52c8e59199cf0656371ace4c9a91c865764ce4835506c226a4ce699b71b8667a470259dfa5fe33a2ce7c299164566de2ce859f17262e5c2f08b8ab16b26a437586e30ea266dcc5a59c98c8a193c1b08355051566f6322864f0df2506c1a08361051566de2d1859d135218f432286c9056607a437c99cd0c9e0d6c18886e30eea6792c5accdb1c855cceb998d8499b7336c2ce859f192662d4670486f90de0f6c1ec8e1c90df21bc71755a58b3a1684ad257339af217146c65599ab32390ab50c6630e0e5a8494255d98b3e168cac455d78b3a167c6c18c88ab33370c2e28e18ab1b4a74b9052ff8b3a167cb9952cf9c8638342d38daaa53b057c0b0929c998b3504aeb8d749353677c3a7859d0b3e26a49ed83ed198a4bfc1b1859306aa5664cd6822d2b1a2274326864f0df218f4aec8333259e0c62aecc59d0b3e26a49ed83ed2b3266b4116958d113a331437193b3015a672297fd9df2b6216742cf89a927b60fb4acc99ad045a563444e8cc50e9e18f437191e525fe57646fd59a9b3523362aecc59d33c54bfe371863d23ca193432786f906220c5c1ae8593259f4df4cdb4a118b3a66f45f749a9b3be1d3c31e86e3259e57644d482f1056a673ccf049a98dd6191432686f70b3e0124023804d142211bc28289a925fe2792cd3c199062d63360f88c90a59f677c30a8cc50e9e167c2d1822d03fe191431e86cb26ae5cbc96798cd0b3e012450889612b7e07c44f28dbb1a96134c6db58cdb3be185466286450c7a1b2c25a89d524494b3e66286450c7a677c36584b50b3e168c11681ff0c9e1b8c967828b05e20d54cf04cc5b3ce0cd42ce98cd198a669c2ef834117be5fe458f59e78c8a669c327859f0b4608b40ff828b319a167466285df05c21be431e86e306c247941888b1f0e16334499f9184abb316742cf95d8b19b6334cd355d987da5762c66d9df0e9e167c2d1822d03fe1914327859d0c7a1b8c17898cd06b60d541ae92cf051a4794ad380e107da54249ed58cd8b3e168c11681ff0c8a193c2ce828b33ce0abcc6659e984ce375acf0d1e52a11669ead899a72b62167c2d1822d03fe16746e18dab03e267845c559a78b3a167c66b99a71651679ecef95b10e9e193c37c859d0c7a1b8cad3836323ca0c44cf2cdfb33c7) (ReplayFast.packedGroup 6 0x34e669880cf019233b40ce8d029a6303246988d269a6f116414843078e460c1a148c59f0b420a42698cd4f171534361f6906299ff0ddc1d14b8b81aa375a0ddce0d2de606ea486c3cb25e521be1e792f2837738342ce85a12cd606ea2f3c6eb0dc656320f4c59d0b4636bca568da6837706ec102890d0b3a168c0f495d91b4d06ee4868e0d1c72569443785e70b3a16845c58e1d0376578c0a38d01022635bcb40921f1aa906ee5c595ff1c2633fc2f38e0d1c72569470e80d71c5e16742d095f91a7600c4a6b87df073610bc0dd8d0099ff383471c95a50bce06bcad34b8b9c1a38e4ad285e71a62179c686890d1c1a38e4ad2886f2bfe359c5c581390b3a168469b80310f4a2c841cd8e0d1c7256942f3856b1c5a04e4204842f19fe05c4afe968d032e347a69bc5e71a1a15ac4868e0d1c72569443795ff1ace04e4170859d0b42576caf181470736368c6cb8cff081234ae3d28b211b413436706859d0b4235f47068e392b4a179c6988e391c1a5694437890d2bfe354c6b385e702720b846b68d711b2e34243d28b211b42343469b92451ad53436ad28d0d028e044c6ba4d0d9a7234ac2218d0d032e34f26b8cd711c1935b671c8e0d2b4a21bc48695ff1ace179c09c859d0b4200c43d487df0376578c68441bb8bce05c40dd4d539ace179c09c82e11c1a569401e859d0b4256b41cd806500ee10bcaf28d970f4a016c5908853091e384467f8da11b4635b40b880a32d1a000c68f84d32c02354a6d0c1672cb1365e019802f3169359eaec973a9a7f05946a24d31818a57a4af280872cd12e2e706859d0baa179c7068e392b4a388c06b95df027221bc70b80451a6234140178b8b1bd134c67068d711c7124367068e390b3a1684698890d1a7e578c6824d4581e657da69fce0d1c7234c448686eb0dc61d5c2f397192b4a21bc2ce85a1073617542178cfd1a0233fc67d80450e7215ac06b8d3f243e33bc01893309a7f33f40228d010dd61bdc2828cf109a6278428d4d318b3a168c1028d310432084c0f48d969a6308142cf85a31bd6082c0ff8dc0921b36842f397191c1a38e4ad2886f121a2e2c2f380cf005e38342ce85d52cfa385a5c5c5e71c1a05c40b38d3f265635ca486c5e71c1a24345c5817102ce34c49958d669717383471c95a5121a36842f380cf005e5c644378d452cfa3782486cda10bce033c01797191c1a38e4ad2886f0b3a16844868de31a7656b41cd85d500ee1024709811329ae35bc3d981671715378e2f380cf005e38342ce87390baa4cc402295c3243e34da6d1cd39022635b2486cda10bce033c01786eb0dc61d5cb8c8e0d1c72569443781711b461ce44868de89b43179c7068e392b4a577c6d095db1bc637946d1ce0d0b3a168cad6807903d2368a6f1c5e71c1a38e4ad295df1b42576c0b88e2d019e00bcb8c886f0ad6378c10c95fd2bfe384402287a50f8a531c0c98d52abff351470655fd8bce05c47068e392b4a033caff95fd1a8a3842afec081005e16742d094d70f6635f40514da18bce033c01797191c1a38e4ad2859d0b4256b41cd85d500ee102408995ff0102059c05187b31b42535c709856b1c2136866d082192bf9348625899ac9717028cb4680811a422e2c6b758b599ee571c67d4da18432084c6f195c71b4162965428a8b074229cab9dc045008636dab8cc139026e3792961c2052586369aaf4c0d72bd1580e71796031c2d352e6d88d4b1bb9294e1748a52ad8703d44484d7d88120e6a2f3c5e71b2235f469355e18af238fa99fc5a30b42011c043802b0dee1be40c1817d021135f60c58e3e94f7011c991490f8d8e574a2f3c5e714f63834ad683e50b3e110492a85a10b3a59ac48796f30dd61b8caf08751156d243e71184431c2d23de47b82e9121d313eacc89da94f7179c6be8e0d267e38342ce85a12cd602bc322864d2d8611bc70b86450b3a18f42cf8a7b189e29e2b61c6450c9a18f42cf925508e256ac36393012ba535f67068d7d267e389a831c59d0b3e418aad1c3cd2d85418e36293449afb179c1cf864d0c8a02bc23b846f14e5315e1928766989f17843638a7c8bcf383462b85e7189e362c6b8c59d0b42578a627c03f015e1bac322864d0b3a16843718cf5005e4d8c06396f31b163624ad28d452b3e418c6c3846f1b0a0e6cb358d7d0eae110c2048d8d02761ce462745e798ae38342ce85a12b4638e4b7995a51a8a179c6b8966b2bc25c646fd816f1a115c6637586e32b3e0d943aa96fdab7a324cad8ce433356389a6b8ce0d015e38e46a285e71ae21934ad2864508de1bacb7e8579031a56c2b7ecd3d02d6340a6b8cd452de61bac37b84ff030e14126a2c59d0ba9179e67980c7005e383471c95a51ada00fc05786450c9a11bc6b584430bce56b4706803d0dd61bdc37c86f10dc6019499781871ae1179e6b595a51ada5bcc6b783d70dd61bdc2ce859f0b420e6cb35921f081235cc2828d45025e134c61d85e718795786322863d0d8d568e70680e32b4638e2aebd1ff0ff156c63c68566ab4710bc056558d8eaa4da6322859d0c7a167c30c99d10d95315e62b8e3e9af3012407f8d78a67f0f94ad64c5783023642627c59d0b3e315c62785e78bc2179c248532b81f256b403b8114a5ff1ee40504e418dd61bdc702c049009a1412701c0f5023937ce1b199c09be309ac1524ddb87d6))))) (q (q (q (ReplayFast.packedGroup 6 0x24a2016cde1125208cc3538db712c600b46b789fd1b66282c6db8a1b0e2e1a3467c833d101900b66db896311de37844948233007200dc016803b03c243743f6882d23c651941ea89f1211e3d94748836106ca425ccc190330266086497849f18076427a4b1c9290076335c4b1909f03c226da4b1cde10d1a24a41198cd71b6e0cc44b18cfb0676549440b94b124b61c5c38f827113f636244f849639bc21a344948233066200dc01d803d0cce378c4b181e119e23a4420590ae9bc733f4009800f1252378434682330ce20cc4122875d0cce00dc01d803d03c233c48478dab07e655c421c49639bc208cc4b190dd06762b743f54de199fa25226ebc03b007a5e026e9d1d13279373e19586690b2a07846e991e323e623643f78dcf1141374e41688d723e5373e205825c9b6f36dc4944dc38d2265826ddc325269d36de67e91f311a2474496989489b6719bc01d803d304d36be01e89211ff227c26d3d2e70feb1fd4a894da38cfe1aca6cbc671318536260f78ff89afb0a5492e4d6f807a27f44908a1299fb35f46b78cfd00d2019c01d803d00d601b44db8cd712421c3cb9e89cf138616fc2e092350cba19fc2ef863b0c8624a48f9832b0e122364b678899066a4c1a6becd891afa35bc94289cf2d52260c47f8929006e00ec04f8d469b17059c0b28e669afb33f46be88e7107a26c46c48d8b132a365c4b3823d069a24a494289cf11fe483c4c186792609365e4948cfd11c647ac6cb4d8b91c647ac67e8d8b1252365ec2188fe9b17239c6858d89002601ac4b3823d069a5bc40ff8d6f0e5a01a40368b69125214bc8f99465139e177ca364d8999fa23448e88d7d8e464ba43c092e712ce1a2c4e18d55132924be4998ff9125d35be6b789c90e0224a469389b71afa23448e88cfd139200ec01e8d890b7a19bcc0c89c29b1335f446b88811ade27243808cfd0e2e177c6c2c2e70e7935f66b789290cd64dec4e44d77a3a265a26b8c33112ce0cc4008800f0076058c0ac8ff69adf273c4e48cfd05d2259c66b89b7066224a4a0d95150dce1dd44e14d6d9a5e3e026b5c67f31cd359ecb487f52869355e01b803d1d9a46ac20691c29aab0abc92e4d53ab22478a6a5c6d925cd351e0f08e909a7b23448e898189a731a2caaa4d318bd227c2697c701058a0b0cb0f4d2785ce614a692c66f0b81348e2ca8e449a3f07847434d178cb2198c32e97a713e93456262865d2a51344e33493ca9a2340ac162904699fb33f491889d49a1f562c29e4cfd99fa2752681ce5b1e9e059c7a14d01826e3dea67ec069002a01b44e498a30a6e26c49d18353275226b498d85650a1e26f41e08995074246ca67dc96b19ae25ea67cc2e7143533de03f80c725fe6312678c595257a1fac86e4ceda8ca0c747cd4cd78e22626266ac37700b620dca5f83a29953037cbef4ca784420f8c2e8861c9717057c15d972090b303841ef84592c2a0efa151c26905451d5e66a81b48aa72204b7040578e4e533200bcd5f0aa6216467b885900ae5404b6a84291716015c42c96d508520314053801726fa54046538553006e16742d194ad1a1a336c6548a7b1b661d5c6f34ca99a1a1bac37183eb029a4c8c1af8753097e06b42b0960a994f015c42c96d5085254042a98367171737440658d2290b3154c02b8ca710b22e2c01b933e90b3329c2a9859d0b462164a5683652bf5216602b950110b1329e2a98057018a59c4a7e4b8b86ce2166af88d15019a373a02cc4550521015e684805701a2031c68a84731af6062c6e9405780b2015c53d8db308e606ec1c3859d0b3e343442c8cdb06ce351c6c48d8d2e6636142698ca72b8e35da42cc47319b62c8c6548d5f05aa370a3abc6eb0dc61d5c5c588589953336c1af8d4a971706ec1c3859d05aa36dc6e08db509a61ce46544a7b8dd61bdc5c5850490b3379416a8dba80b3016468440579a12034c71380571a12034406380c507d6154c0a688591a2a011c69b8a7b097e33b466c806b001e56dc66b80c299db1bac37b94df0316142266cc6450c7a65ec3644a7b90b2342406880c71a2a11746e948598aa6015c68480c710b234dc693485986ce21646868cdb19b233b453d8d251a3617146894ced99b600ec01c8ced337e0d946974ced9b820b546f548599a1a16742cf8cdb06ce216453d803b007227c4ad081bb070e169c6da959705aa352253dc0471a1a05341f586eb0dee1b8c506875329be142453d845d29b521666878d1305aa345a2a9c4731b21015e684847300ae01642c385811b1501660698e2680af342406986eb0dee015c28285030aa60a4471340579a1211cc6768cf100b2015c6a385851aad01666c485851c55015e2b480d1018e11cc02b8059037633dc6888d7b1b0a34346b4837709a65ccc1d3882f10b2145a67bc5851c7133c668480d308e6361c70f85791c4133b668480c701a6167c2d08db3078a347c2338e2097170f7cadf447380b206ec06780c9171634c4af28ced1a1a35a46828cf91a6e33f41bb85c51a7233c469e8cf301ea33dc67d83a708e6571267dcd3719fa133c2698d031a0215ec1f581490a5d33de69880cf1a7233c402c95e5019233b45c58d6919f234346828d3719fa171467b81bb06ee011c0628cef1a76134c68083eb264e0b5467d4d3d832e340a69dd6750ff133de0dd859d0b3e00ec4f885a719ed) (ReplayFast.packedGroup 6 0xdc01d806b04c6255c23d82b7330a246a131c2630cda08cc20783f51252017400882c708f6284c8f988d92ef6507450242c780ce017467e806b056e01b401684090976003c0618037058e0a64242824f0bc63932163c66d0466019c02e8cfd00d60adc34783f500da00b420484bb002200e401d8f73210e373416382c523b25d6c45588d90d6a1d9c509440f80ce017467e806b056e01b401684090976234c20785e304c611243c9426380ba004449982631269234e494805d002211ec23c8a13126627a4384832b0aaa4eec4ee479380ce01b402e802d081212ec4948011224a15742a34449925200ec135824f0891178e67e8039006e004c01d8e611d163a6c16182691d2d103e033805d19fa01ac15b868f07ea01b401684090976003c0618011007200dc01d803d1e4239347788ecf1e0a112c207824f058a0b1c42188d31269121602e8011142619a4384868f00ce01b40168409097624a40078cfd018600ec6cf8ef1274a23644688485305209b44ba8351214511261a590a284c7197c384876508f6197c34783f500ce01b402e802d081212ec494800f19fa030c009806b11b2234442388990d6a1ac42ef85e3089234741cf97f52f5a098c0fe8efa8bc711ec32f8cfd002601ac13282692fea07ec6dc455f8caa10e2034c2992e0500b6016805d0abe285c2f1806913da24e4008802d1446197467e895f0d0647ccb7b88d91402226435a86b3090e177c6eb89908bc700b467e895f053224e2034c011005a157c5118cfd12be01a40338037007a01ac03685e3132212641fe8439127219dc195823323e6518c50145e380ba157c0168cfd00ce00dc03582b712725f7448a455f91de1594488855f0d3e197448e834b19fa1e4c4ac85e312f12476384805d19fa00ec01e806b00da4b54bdf86df0e2a1cc439589e30c4228244ac84c50b7e165c0f888b913f6222495149118e6e157c02e8069007200ec01e806b00da0bcc477834b2c425ea436f87150c4216fc4db896705ce19743828d6d2a31178e19b93088abf157c02e897119261a7c034806b00da0d2c9c991d705e627744f4853505ce143c89d455f80ba0cd42af89dd0bc633f44ab826712e2324c34f8069002601ac03691d703f60bcc4f4853505ce51bc86948f586965bfa2f1c34b0d3e552c01d803d2c421b7c395806d00ba01ac39886210b7e157c4778d1713621c2402e876511a24b6447a8c9313ba27d42f1954891eb1c2447a8e0b251923d667e862f0d0648144a548ef80ba00445098cfd12ba0d2c2b2945529da286c67c8a0b0e0a41aa00accfd0026005403688f48b974f8c1754253aa4a078490a880a80bb172c008805d0ce618ec01e892104a600b467e806900ce004c035806d03f63fe4199953912be288c49c8a03132223bc50745cb805a27542e5806b00d20bcc1a296ab313a26c403680690a662724aa689ac8b97094c008833284a7094c008805d0c7600b42e58911144624d4a9c831d12f52446016832106562474a9c893891df08cc3448dce8b9701ac67e801303f63fe4008805d0c7600f4490803b0d4e00b44778939123624bc496953903e2172c83b85a721bd23be0358cfd002607ec008805d0c7600f4490802d00d2019c01b803b00da23bc5018daf12a254e40f8896b1d2641dc127899491df00ec9ac4253939201ac03482f311de01ac03482f305ce44da008c01100d200ec03582531222258c84f82c305e644da4b1c25313e12446129801100d200e403589631f15094e008870d23ca47d433c82530a9123be48888ee937b44347508255211d265611b994a92cf178c69848ff8e16517a008c8ff125250bc4b38929285e00e401b8011001e00ec0ac81631fee3d2473b82c302e2403c1b18fee93070564a9d8304925300b44ea488d83e249b2129c253111a00b449489d4911b273c12996a919ae00b4033801500d601b44ea898313861cac9c5888d132a12ec4de83bf0c3a11ec2f09999235a0e844d6488da71633f4009801500da1a6444649cf84a6335c016806900ce01ac0368a0312931cacc7849298e564b8a129c25319ae26da129ccfd12922724016825311fe24a44e789d492534a544e1831b0bde602449449cf930624a4332942f04a6165411989c312ce1a0cca04253805a094c4ea88ff130650bc4b38929046e0cdc3d145e38bde178c50249078ce21a4c36448f58d321cc4446d41d0aaa0ef4abd480d8cce33c22a1c33b046e150a3d1c32303c21e8ca9242538a8a4d92016c9291bc200b44468253120e08cc33381e1101a23d2446c067005a33f403582b704a600e401d89cf211e3de416182c5220a44341aa8331111a445a4e7cde1005a094c483806719fa01ac15b803b22c5241e0338cfd00d60adc66b8039006e00ec4fa892d0532423c7bc8ea1139e0b0c886910506c6241c0b89044939f00e401b8255058a3962485c16b2009094e6db89ce805b36dc4e7802d125237846db8039006e2034129824f1d62399c19881e1058633ec754833b06aa3aea129c929005a20346f08233006e00ec748825311eb00ec84f833119ae37846b8890711ea242c19d8add29621c3438a880a9217378447a98011215203601b803b26f100b6016831b101a553c4f8c06900d6258e48882f311dd244601c803b057e0b047b248ef807200ec84b82c51f0520366db802d1222)) (q (ReplayFast.packedGroup 6 0x487441685ae8b5b3684aa7802f006a51d441d89c1105a16b26d0d6a9130116b601980350bc216b22d7c033006a1c2c2d7417982b205e2167c803059d367e94b94ae9b370bc43ac415d81ea05726b2c0d10412386c6b24cd98402080c03c8029077d211639283a10d0e0fe42628845088d003e0078cd89b13003c9944b47801e2d1a6b8c00f253935be007997a9adb003cb4146cf801e1b3a466c00f1199358600798909aaf003cbd84d45801e618a1c8c00f07210ee600783b89a63003c9174d2f801e4cd209fc00f027d34ae00793269a4f003cb184d1d801e488a68bc00f2acd33fe007936c99fb003ca5044cb801e132a67dc00f275933e6007932e99e3003c7e04ced801e36fa506c00f1419229e00788a699af003c98f4cd5801e4c8a654c00f25a1315e00792a695f7003c9234add801e48f2015c00f005501ee007807a94471a344f84a1b9d3a4494206911c942f07c45024a1387923352507cad515f60c9c5164a0b9d62093c84f4a09867a641a502d26d254262da501c201286208843ac4a01837e35824fec00f07d64c5a2fec6910bf92436022890c8bc704dc2f147a3846a1e8a4fdc0452b4527d632d976e93e31c84b7149ed8e1662f2492d6f31249221623d888493d31d84a1349e3846a33b24eec66b18ad275e384995e93ab1a34908449d87fa12722e4c7010b91273e19b983e93930f2467f403b87c200ea4e1c27f195126de39598f293631ccccc949ad818e63124d3c673309926960208fe49347051c0a487588f3f1c7c3cf49a18ce655424cdc7272621120e340848293231c2c8c249898e0a5eba4c3c7052ec125f6381951892f70fb4a834979806a58d2486c0d7121925d620688ee92c7258c8b2922712ce078485581ed044a25ae111836a92cf0ca452b4963a2ca489cabe81eb21565c5c12691172d7e0c4c18a86e70c8647924afc32727312576c6593a492b307bc4884957b03225f4a8b49538e1a0184026804900ca1b7c372984892a318ec320846e854708249e882a292971b7c3728504928b04e409b873e9287233cbdd49399b36145a01bc6731b863fe42cf849326aa556c01b98c7249655c249ac60526a524ce0079224925f003cb2b43a3805e34aa004c7bd106a02cc00483a2925b003c10f81412bb2012c0d4892d03f607fc92b872d0206049427c84f30dfa54cc15e8607047a5142496d5d90282087c01281d72cde049427986fc871b0ddc1e4838c925300bc0638798924b05241f385372cfe4f3a48ec0cf01ae3b0a48dc3a12951222e2e3888b088d245633c870d0eb20d848f2491181821a8c1a693e691df033c6d048dd806200bc72a48d38d022264423847b282122161fa8681088d220e135826921d51fc67838efd04ce3c6a3f6c66104660a6412c44d5991207843858667046a0c7426a9465110621f444292150fe20c1412e816b1525135626a8c890cce327417a89d72a220c7411a81e10e16199c46c88d711a2342c3f78803242a478c12c991b04ba66d4167830507aa08540b581331a8913562ef831d046a32240f0870b01ee1d7426a99951b0619c434886c9052a0acc86e81ed0fda1fac40192152e820b3c1828a9302d63a4226ac75d0bbe0c7411a8c8903c2199c38688d311ba1c54397872d18e632442f08c9730fa2dcc99b8337319a1a2440b881510124c3c69184d525952376385859501ee202c3a886fd242a130c99b889516e61c9c3948c9118e61a7427085d691a70c7464481e10cce1bbc469880b32862dca469c00f0bbe0c7411a82f51912078433386ef0dce234cc3e8c97332a1784648880b0ea61d4434e85d90bae485417883e103f254941829247057a0cd40a981c1017204040d148d399121c2c64e88d31a4e326a469c5df0e161bbc373875305c2614a3c9c2e711fd19a67c581711d61180e011802702c5178e0b3924e8b7b0384a68438987a60e2225dc0cb01a2393a242c03328fd00560b38014889304bc08e440f890e11ec5d942c78e1a177c2f0875104c71cb45e241fd90324c4c95b88dd25ba1502036c23d051501ae007807b264e08ac3a940678d3a5d1cb13973c80bb19bc30596c8807b003c024934a807713b44e58027078100e68c68eb5081a460a01bc6730d2212ac30186c6805b5234ba7836e802b00bc067963c80270d2c98d401180ce3cca007c0151252004467e80390076098c163931b00ba004c01b800f12ba250c4a9865d005a256438c8fb11a5e4302009c03b007a16fcb7d85bc801f0174009806b19fa24a4163931b03fa019c007405d92520b1c98d805d002600f4035806d0c3a1884b7f863b2f3d019e8ce826f21f900de49482c72636098c00a805d12ce019c0168a090bc227ea016c2c7125200b402e803680cf26242f08986801f0b1c007806719fa00b40618f1d002601ac67e8929058e4c6c0fe800f00ce00b4061803900763c0477a8ed504ce0b141618f0b1e2e0d8478842c7869624a201bc067006e00f403694552dfe18ec324843f087a15dc25f426380ba270a00ac02d04c601744d182c7090e266c033806d081212ec494806b002a268420789a50c4217a46ab440f929224a2163c02d04c624940168cfd04c6251402e89a30d0600444d386690e12019c0368409097600dc01e806b04660cac14c82b71d3644646e6840b2575098e033806d00ba00b420484bb19fa) (q (ReplayFast.packedGroup 6 0xf3c3d34a0580ae39144b28b03140a30b45568aa5246204fca928c81148d30b658180571c8a553c0ac89b510324adc6cd937106ae14fc1fb83f9180a24fc6164d9b940a3222640c5df306528164b28e4500ae2c0c5448c81103626d231cc2350cda18e2443c1591b35203e40785a71c65203e7c982c322811fce36686c90d2a62aa3cfd079206e43b48728f691df2084c2d383d5026200fc3d34395872a0d84742875900525d9a1cac6cd0d920f9434a8395097200a403881e480af553c1988965178a39146cb86710e1a015c30593b512621e7c38f8ad7167208cc0f887f31bde25b45d78a05177d1fce2a4842124b20a54c76479f80ae182c09f954f09a30cc45e64057aa9e0cc402b813f179a015c33889312a9e0cc44b28bc51c8a0c6c3428a5115ae2f0c59c8667046607c42688ba1306e2ebc1fc879e89a308cc0f0970123ce0fd43f58baf0fe61a549b58270827f553c483835726e1015e2ef954f066225945e28e4506361c34443813f00ae1d5417084d12896264459f44d1a8962b0a02bc88712ca04fc501954f06622f14722872f2a56177c56b8bc316722efc38581e1101e07c402b84d120f504fe443952b068e19c43ec82af0d2e098430a86172a9e259472281790d4e60bc023950101c224cc6b78371024e071c09f8e5d138e5abc8539189222644fc75b89a52326084406883cd2785221e44392310e86553c1988965178a391418d870d179a2b5c5e1871f0d0a199c0f0928f1015221eaa783310e86177c4b28bc506361c3456b8bc316721db433381e1110e202a72dcad528ca2ed2722ce5b0672391272ec6150d2e0abc3ec982f0962011c72e4e459cb60cd419e954f0662259459c89691c89396e19a93712a9e0cc45e6833526e219c44b283371cb618545b98697055e1f64c17804701c239766b78933037a0dc272dc337066a4dc4338893116e5396619b8ad09c8b1a5cc3e82af0c2a38b4c1c893306e138be8f592a902b25ddcb754e2d837a07046b74e2b9f56524c8e24d17a64a3e124a2c3f70cbe121c4a2853e8393155c2c641c78392071c68b8d6f0a52161c3674d178392071c68b8d6f096655a2710c1f1329d387e11b833b0605386e0ac8327067247a23fbc5710fee1daa709c32915c538360b98e829bcf0cc46f2c5492ff5378e1db83849bc30aec0af83128f270cc491387929baf3d440ba8e5c9b9b0b9c38e873e9b07375c0fd47939b9a50bc3c98b0d03c20cc43869395181a0d0cabe808b1b062a4a6ebc21f04421d4a3c9c7931b9b50bc6444d8383d63a1a3c9cdd703c250bc1988c9b05ce1c743c9941b0dce1dd46e64793a85e326c38e8dd70cce1c2c2ca8b7304661e4c4c389891146219c43e978d1b06519461b8c730bbe66544a3849b271e30323c9cdd7285e2dcc1198c9b0b2a13146398d83100a1e4c1948a929b07199c685978d28ca30dc2ef94671b05375ea178b0c9b9f47d43bc86e7290537364be8c96916b08cc45a4dbfa4c214fa6dcc4550acd2e36342867f17190dfe1f4837f073136de33886930d8d36ce09783cd09a6145a6d7c159063e5bac9059776928b15c40b397888dc3035c39f873b128a1b82449c6810902224a316c62f0c5a4ff23dad65b081a1ed26d0c59d0e1e1bf26cdd40523dd2f863869206942f21b4989980c93a70d44a1549cd8e5a17fc3878752938f0f7c22c96ac938313942b349b582b247e24d1cadf28ca2f824c9d20323c926061948a5892cb553c338872d0c024d541b0938292bf0cc494a495582b2257a4a3c6950ce21b1a493c75d0d2219c432b48fd8ce21b2a253c4a72b7123b68ff96528e831c0ca9b8740912715b4bd586b0910b0564b73487b838206f403d48398cda1fbc41e809f2435201e14c974890031784a3245c787fe0e122d7c02f006600d40188f631cae10bc7b041c3868a4dc20bcc179063627340198031038619ac2d788f083871dac46b8709038516be38488068b5b1974a48981282f30c6c198817889b7182c3634179805e00c447e892712ca08d40bc43938c5214ea167d0c12166171484042cd9cde3b142698ebe838700cc01882ce837f06fc0e1807a800326ec2d680011399014e07282b6809f07142ad93df009e1642000c9c70002014a02ad96d1111014e4a489d2809f127c49940018002013c4c940518e1e182cc3396ed19aa14ac6cd404f938e26ec2d789b5009e1c7c4e092e711c61e743848838809f182cb0e40018b5e26d44dd89c710020e84342871f26fe239c98785c70bbe239442a88472fd20b3438785af005e00c44d58001009e22144c088ed0cee0e4ca4d92011d7e3e7c21289a3235e1abc8918cfb128d013e2b4804f00a2015402985fb12aa20cc43d87df10be136c16b81b9038a0d1c82f4001938e26ec1d086850e3e4dfc473930f0b8e177c22085af0002013c02a8053005e1a9c490866f126217ec46788931d7e1edc06d80b11e4d147638493ba89b7014402a851d09b526ae19e8a16900326ac166c5210e5e1c3c3aa82e10ea2177c342871f0b2e00cc0188709059a2014400930f112a171c261839f322516be4dd85af0b5a273241dc74f06e520e647e9885124d16be01980352d4116b64e385ad1b4200bc01a892711fa26d43368329244e51d4198883912ca4854c9b45adad5216b43328667123d16b64938da10b5a0c6c47e8033006a) (ReplayFast.packedGroup 6 0x553c34a94931c8a1b2c1ab8f950b4a54ac85582c32285003e12c85a51c8a553c0bc83310ce21a9c3ae8409001e110425092f9127e126cc1b972330220d841b2835719aa54ac0938207037637746ce8d81338a179c6ff84732b565cec10883d10921081e34a93432e825eecb35802300520912007cd972d5209642d28e452a9e25940bc83310ce21c343ae82970c2a54ac12f94bd0e8a0d8c1aa83612b3e0a149b8919b0ace0a8c00790ef20be465402181390ad642ac7ca918b222e463c10383cd01aa10a493a92f4801f1d7438689652a9e0cc414b861504be1d1439b8d971c8a52f41b1835506c219c4b54828526e2466c2b382a3099e003c874903721ce43141e6813901aa350a007c29704be52f4aa7836106aa4dc4b54873712ca05e472282590b4a54ac3ae919b0ace003c38683310c2a1d14151959f0c2e0b8c28d400f85e23904ce58d21001d0b8e26786fb05c61414014803d073203141ca451b8eba1c344b2954f06620a5c30a825f0e8a1cdc0bc8e4504b21694a9594bd06c60d54b5493712336159c15184cf2b3e0bc430b86fd06fe0e5406289332c825dd4c2543958086462c1ca90a11f1a46041038135079a146a1cac3c9008642ac7ca9195040e5d92171c6fb057a048c28242a389e20efcb97977c84ef009c01482bc84bf19c4b548d97052e097c38687fb2a9e0cc430b86150eba2594722805704b21694a958119122a0b8c1ab819f072a177c0bc98db033206842b382850e5e1d544e08a27018a09dc21797f9145e05647b38043200e3ed48048ee11ffe65541e482a2944f01ecb22801b2ff20af45178159172e493248ac35926e2159c716872f003600643aa82bd1a6a49321cac25f072a553c19896a9052e185c30a870d0ff60b8c161891485c70dc415a82e319a92816b20964502c524563ae96a91b2e0a5c38687fb02322594338819f050a1a267b882d51e7d0e566cb870d2d521fec12c85a5052e54ac30a861712ca19c43ae83950852676436586930ace1cbc3aa84e9050a420416a8fc4872b0e5413bc2b5096209da1cad6a91b2e636c2b3870d0e5e1d5427487fb072a09642d282972a56185430b954f066219c44b2875d00f65904b22804702c61a2413b836506ae068a344c7fb0c2a185c03d801b0d76105c34447fbb1b6159c39785270ea91a2630a8617338e636c2b3872f0eaa149c2749641048a195c6a482d51b290e5614b867112ca1a2213bc2972d5209642d2954f066219c4386875d0d961914349843f0ace59ac1bf872f2ef9097e12c85a5052e54ac30a8d9708123914aa7896502f20cc433886a70eba09dcb3585d5084210bc20d95ad0046009c01486030fb2091408b99c70cae0e5435e891504be429c85890b51d1e3fd483e8359008a0f2c069820b074640c212fc21104be444c8908e9f2006449c1ac80450796034c1d1904284bf097c1618e6484bf084412780d1054e1fec590825f058602047a34915a1263dfc8a391491d4e403486b9101008a0f2c127816b1ac909de8ab870d04ee1cbc3aa891504b2169414b952b136b0b0c85f4915a9263eba1cac395026604dc7c883591ead0e5689f8f7f06b204c48264277922a09dc0938119072a3dfc09a914c872b04cc09d8fa484ef0a5c12c85a52a5642fcaa78e45072a0d640a282771f210e5614b85df04b2015c72283952336487c0c897f9145e05647a382c320190a1630b828504010e564da8394850b1f6472e8417050926d6add8119022e01bc00f89a5834a61dc061439592ca553c7228259052e18541e185a52a56185c1ca4915ad520a5c30a852f029a050c093954f292625941e182590b4a54ac30b8e45072b05e433886a7072a1a261a38e5c850b1a5c0cd8284872b08041ca89a50d12435c8a2913f209a451c1038357079244040f095c08d131a2416a82c31edd1a261618f3c872b424c83e82d51f850a5eb5482592a9e0cc409f8297072a4e0c3ac872f2926159c344881b80f201d429746898b4a07b485f86298c52169c7cc82c3228918a67d682c322a90e5617782f106c60d541b086cd095612c403d82e3ac8a59040b1984a852f04fc6cb96a904b21694722954f08421b34159836106ae24540f6938329261cbc2b38f91214e09de161913e84b3015c722954f1b2e0c6c502805d0c164ed40ee829704ee08d40ac89b5102e20643f792b705c61084c76829504b20b96314853e85c7015c13b8e45052e553c50286710c1626d440c92b706364ed41c3805d03ba205c41c815905c655fc5f842e38c160174b0e839484ef0a5c02b8e450f56015c502860b027e19c44988e45262623ac13b8631046e55945684277902e4c3c92d8a050c1604fc338893100ae3914aa7896502f20c6c3538a27165224ec56887270d1207c44e789950eda09dc96582e305ca206a513d31311d619c4502860b126239144b28a27259a2b2a513ca4700ad206e06583cf24e10a5e502860b027e19c449880571c8a553c18d8965052e289c51f8a3710364cda14bc671140a182c498954f00ae548c722831b05fe1cdc35389652a9e0c6c0bc8057140a19c43058931027e205c9878297262623ac7228ab5259a292255ac7370d4e2594aa7831b02f2015c50286710c1624c409f8817261e0a5c523c723262623acbf34297956a245c52587270d1207c44e78995052e1db496582e305ca)))) (q (q (ReplayFast.packedGroup 6 0x19d48fa833510260a5431c802d0cb2190c3df8b0312ce1e4c188948f0cfe1bbc15d91f70fe61d543a883670bbe368c45587fb04aa092c6d49033215e47640ba840b14d11fee7418e6702e62a223f9c3790ad20cd42c185810a4215d4a5d836d2cce1fcc3fd8e911d7a3b0c7418e671cde084c1e880d702e604c40208de88ff7095485f47f3a182095476647bf8e1a4794913867523ea0cd44098639123e1efc2c185210aea0db4b3391ce8f7f0cd43869395005a18e433a800f23ca489c3cf8813123e0a5432c8643101e1efc3c983150cfe368c0a988ab11524aa48e887810db214f23dfc79f0e1a003c8fa9395244e479431d86410c86196419a86390cea1fec3aa82f105c20a54b7f87bf0cfe200447392fd178a181cbc58cfb0fe6146a3fdc2950dde1cbc396874506224d141b68bc507da0f8c2bc867d0ff611ac35988ad105a49cc72d98ff08f62e8a407d0c11d9a1d643a8825506ce1bbc39690730622203c5e2491f8e1a47d419a91e50c86489c9ca85df113e1d4416389158dde0c4244fc39d292615d498c8f9d058a42ba409c63b066a5bfc40945a784aa169c581481385ea0ce426a480f96062b7c51485e102ea45fa405ca5915be347c5d448019a16226435989a28ff742dc8b882bf22951fce0f09465213e20b44c088ad1b451f960398079056d1efe5f48be515c6297c16389ec8f5742749bc9130881f103c5d28481173d1e7e19a836f038a19d23c3d005203a1abc81346758e1a04fe9ca813e8ccf0304795466585e20bbc49996452c82058cab74639866a489c0f682ef12d518a6191863889ab2c3426a8bcc8bcb1cbc2f245e79e5226b476145e5af9a1d422d4c6430c7624f228dc33d15850e5619c8e5886f300d4019802f1d110bfe17f8bdf066e2e2217fc339067a2cf2171c33900ad0b660ac981485470ca484f42638cc20784405880104c504fe2a491f480af015c47191eb027e5494151831b0602056451542a3a3d65494515831f26be2b141a39164827f015c473930f11ca003c09f8aeb15de2b4c3c98331244e2c0c391870b1a460a8c377872d28362bb4b7a8ac485471e4c391870d0662479432c863b244e003c5778b030cfe239499988e711324c3c68582a305c20b6c14b81ef05b2176457685e12dea46741a08ac485b32c0c48f8aef1246177ca6985a90d661ac41bc820901b2122c16c812f27e10b661a1919485471c3419891e50cb2003c57787930cfe23a43d088e711321d549c1850b0bbe1acc14a8373035e15ba09fc13f05462f14198834312c50a8e02b82a311ce496c685880117420cc4913978712c60d045a842a3801e2ea419882a30dde2f82151d227183e4744386825f065229b209fc05711ca4ccc4738d0b001e1c3439682a3027e2ea460f8793066251948f285df0c764e0c2ec82e103de0a5a151c72d0e1a19d42ff9846827f1984396805711ce1c3409f8ba70f260cc433f91e512c618ec1a08b51053208cc3f2413f8e5a015c472933311ce496c68591d10e1a097ca32831b0bbe47949c1863b05c217640f7889f027e0a5e39182d8827f1e4c5d692311669015e09f805712e23032142c5e12ff109a62a493ee84bf199c9e442598e5a097a09fc723001e4a04603405780ae04fc5fa87870f2630745d2952510324adcb7292f7181d04fe00784b700ae1c3409f831d046a549440b92150fde09645fd866104d22ffc918872b16924f2414c87ed17ee077493f85ff32962fe2134c00f30e62fea12cc057001e12dc09f87872a4a206495b8259001e623c5364259aa4a206495b8259311e29c212cd52509021a0440c92b724620964c478a4084bf17fcc5c42598cc2549440b8899102504fe007813f0f0e1e4c5d48bad09020d2c8c7413f801e2fec09f8b9e80af003c577805715a604feb58879280af015c18f8a2a80af003c577805715ca04fcb588af4827f48c4562935f10324adcc478a2a80af5ac44b88af4801f04fc12c80571c8a553c18d800f03be28bc1fb82078f560564a1b400f827e003c12c80571c8a553c18d8ae703bf5fe4a9285df102e20543ac8d0b10060b846a9413f827e0d1c0ef413f84be205c134888912ca391402b8259001e081c09f85df2ff20a14576876d15890a163328af7158e2c141fa82372ef5097e7228057001e365caa7831b0ce2097c17f4269827e177c12c8e4500ae5fe40ef954f063647ac9af8347158d097e2a487ab0b021f64a9141df9b2e003c0ef85830a91077e09f87430c2a2594aa786711b2e391412c800f03be081c3868371055e0ad412f972d2fa2364c66a425f9b2e003c2ba8548827f19c46cb800f027e09642d282b303da2594aa783571c8a077c1ce9493101e42aa09fc9652a9e19c46cb8e4504b2003c0ef93830e5e04fc49882070b4a0e74a4986a70d9a5b542c087f300e203840f682010ace18a4845907d1d1e3bcc849821500fe1efa0efc5a5073a524c39b81790d4e0bbca5e836306aa0d840f689310d9a50c4b6a85810fe60314070879f04be09a40ef905d0b4e4162134cf930b4e3e320efc1e103be010c09882690b4e443c75995c102e2179451b42699d72445478e81712d6d097e02190a9205e3d7c84290a11dde0f5410b813104d24f0a103c6712a9e1a5410394bd2659081e33882071bde003c2a48d96840f365c1038581001e1522103c2590ce2) (q (ReplayFast.packedGroup 6 0x121c45a8b39068e02e49c193e50eaa177c28585272a4e33ec45983710f4215ca05cc02d0662294418d8ad7001e2f1c16f89851782121c26888b516720d1c04f896908121cbc386875d06c20d8c41f85df0ea2149449980b90cea4d24b8d940b08ea3b0a4c2c02d0662294416f8ad7013e19b4397870d12da14840e285570eaa16441aa847707da24b41fb841302a636fa41fc65f090e20fca9344d1adca134401648f5907a5e22171c26918e90b7e01682df145e003c546833114a20c6cb72987315250b7e16f88f52dca00b41988ba105c6303247ad6e505be1cbc01683310e1a14843aa8ba115ce2614606804f30862fc440c92b7311d207e1fe869b08dd0b7e47a881f05be00b4198831b001e05644f689a3311e0fe443682072626509412549ed868e5aa41fe856116d2030435192b52f1e127424b804d0e5e003c499938324ce3474c1749a395ee61cc6184981aade06b40d380dd00f507660ec824512d7007c15e492396da5c1c49148f5801e207c16f802d0636056447a8b6d12470cec4ea8d0e91eb23d4c398ac691eb0cec4918e1e903f0b7c33c98c3005a0cc418d800f0eba207c9c984d5161a03dc64b823502b20c1440b87ef0ac223d45b982990fda652c0ee973d192123d61fe88f492cf08d414c994a903f0b7c016831b2dca2c3461b823502b25b9cc4746a982b2623c4369313301a0c1411b8ac685bf00b419882df2dca2f3216fc02d06622b5c0078bc70cc21c34b548bc10e5e1aa4397929112ce2ebc1fe872f2522259c5d788e90f42238c95488e7113219fc2b08faf103e142c2b6856f08ee059495a94210a7a2ce45e284c305bd207e3a887550bbe0d8c358881f20e1259e47487a111ce2264c3f94152e29259618d987292c707b4a9582ef270524b60d480e10cc923d635192b511ea195a491d1ed2d6123d6210823b2f3d2056025822100f5204e7d7816520e11fee06093d68d53524cacf87548ceb0a2449681a288eb12dc26094eb0d4660e2163d5250f46094c989871511d64a04546402d805a11d44b1402d8e1a479431d92270d520b1c01688f517c900b616386a90ff619d41fb802d0e1a479431d92272a4a206495b96eb11ea2ab2163c6a90ff619d4016870d23ca196416395250f46094c40a87150e561cbc69184c515390b1e3fd8475001e0b1a354c7fb08ea003c3548813058f29441638bc690271fec354922717850b1e19481e1244e0b1c8bf952b213d0b1e38691e50c76489c9ca85df058e1784a498bc510261cb40f385d88d5319d4016870d23ca19649139395001e0c7411a9525102e4c4c3f788eb124616543d197f904a64374465872d0d521a1455749239246027c0ac971c92475ac455347fb805a19d41fb8ad7040e28ba33ac67508ea00b438691e50c86489c9ca87fb145629a40ef892314991fee3ae870d001e489c8f2863d0cea259c3fd8475272a25945734967aefe567c08c872d31dd25966028813865207847ae8ff32aee0594a46902c8ff707b4a9582ef0eb119d623a802d0e1a4e5400786750ff6204c290896312ca29945268a2b14da1c84985928092cb05645d049638e1a4794321892386860c523fdc02d0e1a4e5402b87930e1a479431d939523ea15d49d78bad02b229c233ac70d23ca18ec91391f50cea1e4c4098575275e135233ac02d0e1a4e5402b877d005a1c348fa9395001e160c29085750a5604644b18fed202605cc7a344758e1a47d423a9575272a5c6c91387fb0cea160c2ba892312c9258e5388a6d12c629924b2ca2f2ac22a224b1c67f13e11fee91381eb004200940e987fa915b074c0f54253863a094a43ec1070dfa20b6a09816288eb11d433a4813805a1c349ca805690031a0c340867d16b511d623a922710021e4c2ae84d4900322b438691f508ea15e44009245272a5c6c0a9802d244e21f40cc8557102620b434589f1150921f638691f508ea15e49138801248a4e54b8d8153005a06645f088130dde28bc3a885df326221f4a328a88915b156c23ac8010e1a47944568475009e19d249ec4c515fd248e12a89231d1e0b14732492382ee05d47ab491f894a127c03d44758c8218ec023804d08e922b6386922710020bbc0f69245005a4e54b8d88ad123e0d6c3d58a2e923f3e448b082c5214d22b638693952e362004922802d115a4b247c848ad915a1c349ca971b100249140a9802d06ba0954194872324ca2bda456c70d23ca18ec9d79227113f1e4c26a482d94f228b40ef8a4e9027204c73e905102ee3d42409cd1702e6375a0efc31d03bd203e40f91c090031c349ca91f50a9220042bc880b83320db2400c70d23ea1d6440083ed272a15240e285909003003c91387590e1a1d54396934506d605fc1b947fb97c2058a3f9c48708f229f23dfca9f14ce11ec53b479f8b0614ba31cc33d148509567578f8902e24152125c33915ad00b63cf8639066a1c349ca802d244e47d433a824b1d6260147c582550816415c0b88a8884ab427c0f08254881715e48be4255866a60147c5802d1d6209541b3905702e228ba12ac3353229092e19a86750e1a47d431c9395244e003c12582550816160c290857506da599c44f91ce88171c349ca922723ca190c19a800f005a18e4409824b04aa202c18886ef0eaa1d4417085df2e0a27b4546425596060ca4553424b8e1a47949ca92270f3e) (ReplayFast.packedGroup 6 0x48642978075029a63ea12ccd2311c902f614a8370805b02f42d2870b113e0964016424ba14a44f41618f8e805b00b4198824b01722bfc3908ad7063624f436e4259817a169444f825904d200b419880b9177e0c6c386981311ce4744685826284d300b405e85a5113e259412c40bd84b202f4549802d145e0cc44b28a50817b096400c80b9005a0cc418d8269177e2b5c5e68bc30e42198433f89cd178a02f46b584c517425aa41fe8bc130264aaca0b9815115e18dc3f5887111520e7c142847705c6177c4038b39060f1a8cc6442e38eb249fc28581dd0ade059c12e42858ada4eac3584269817200b418d8269050a040c6394285805a0c6c05c82690e46097a13bc159060d09a657f987b1619097e11a8159060a206495b8dae84b300b4198800f178e00b4007801906361c345838c97261a4c4c90a88eb0072322c39689cd04be320a01cc3392599006600c800f005a0c6c05c8039151a31b40818b0684a719fc16c41df8d461fea01cc019005a0d54170831b0072094c0ef8a9324624c6c52189cf1515094e586923126362b1c4e78b0483bf00e400c80b9005a0c6c11a81df00ae31ca0efc019005a0d841aa82e1063648c4b7f931b0d3e077c3548b5683bf08d43308299066e273c99b8dcb185e5e3440b403980320ce401c4103846a015e0ac8305263a456a01cc019005a0c6c01c9873145d00e601c801912ca00b201cc0b9003200b418d886b15fd006601680190ee20d8c1b0835501720cc418d800f0e1a1d745e38ad700ae2f34081872d00722f0c2ff8259281e480434d9402807319845df870d098a00e2081cbc7177e2f1405e867f0e1a1d74c09981511ce054c92d810316720cf4bc34103818219d205ec67f177e65945d74057977e2f1c17092310e565bfc98d8b3928621a7c5e2896303e20a645d785b90742248c863401984d24fbc386877300321bb4261802d06aa18ecb7f865901720cc418d80bd09aa015c01c824a817b4fbc3868773005a0d5431d96ff0662135419c826880af00b4198889f06722f0a01cc595177e4f2438587211129006601683550e1a1dcc31d93ef0cf218f417880b906621d740ef839d0e8e1d3c37e85d90156006429783e107d6175c142803900ad0066016870d0ee619e4198875d0c7a077c3a386fd0bb202ac13b82ef27de567c3a783550c761964321836306c20bc417080b90636003c29480bd08ea0a2c1428f97148600642688a6904a628aa00cc6fd0bb20e7400c8125057a006c0818d8905c6068a081c0ab0f45006637e85d901560e7400c8103020e068c6c487a3943628bc14c8a8c850b00b438687730cf20cc43ae863d03be1d1c37e85d901561e8c14245d9804225aa05ec63b0bb2175c0eb8afb077a360c05e8f2a8f471d7438687730c7a077c3a386fd005a0d5431d96ff0cf2190c9f7836105de0b84198831b001e11d414587a309a20cdc19c8b548f4700b419883550e1a1dcc31d96ff32220e561ca882c88eb075c0ff41df83be09a601683552331077e007870d0ee64fbc0ef867904d264a4056896884d3003c016833101720bbc178835506c20d8c38687730c765bfc0ef87450eba18f413493ef0dfa09dc23a86072f1624cc17187a288eb1d1431d859307da4f6cbc5892f123e03841de8f2b27e9077e23a81de89a32f145d48ba709a22b4a0efc1df0e1a1d44396802d06aa1dcc31d96ff27de0b84198831b001e227c125833912c72f145e18bc709a317844c84285805a0d5438687730c765bfc9f7896283bf1c343a8872d005a0d543b9867927de567c1b183610662003c14284d11f2e28bc52881df15111346a4496d51e56164c2688bc0850b1c343b9867927de00b4acf836306aa0cc400780570b265b547cb8a6d149a29ac5348285145511d6016835508ea46624c2ca710672293223ac70d0ea20bbc01693ef03da1c343b986792b3e0d8c1b082f1017225a4b8d80ab015a5b54011801f00e6031483791c5024a58dc23a4969805a0d5438687730c765bfc9f78963005a0d8c178997892c700b4198889f125b0ce452849239f6609dc1e048b58cfa18a2459c025022921962b5901c907f121cc71482d8a362b8a3d1c981034602ec2b346898b2e18a20a8c1bd02a1199606f807a8ae71a247c144758ad604e48948fdb203a42dc8d78fa3041e01041e68d3e85c7041c41642dfa09e453c2b5914a858f3b1c810816b1f5109a617887452a0502e605c96e505be1024397802d06620c6c007870d0eba09a44b68521038a155c3aa858d0b220b841aa877107da24b433281530c0666b407081070356058c08d80212e56227c19c872326de0c02134c0b92dca0b7c204872f005a0c6c007870d05c60d541348963113e0b1c5438b0118ea0ce43d142c7881247dc16385730672219423a4573b0e62c0a163cb07190619b419c82c685c75b9416f8409005a0cc4171826909a90b8e39793830bbe02e416f802d06620c6c00782e3066a0d1c2688475124513465438b0118f258ec5b342e38e5e4e0c2ef80b905be10242688b0105c60ce4bfc44d18e5e1c343aa852727064f9405c82df081200b4198831b001e13445838a8d138a027c4918cfb06e252340e0807b0c26089c6a38c8289a31cbc9c185df01720b7c23ad5271ba622a205cc2df0e5e00b4198831b001e1c342688ad7178e25a452889851782))) (q (ReplayFast.packedGroup 6 0x3c72c89710696151ca3c919922f2408c8df82f9081d3a1e3a78e5c9d0341bc73fd17902d2408a73ec225281139ee7508ecd0d5e3b0a73cca61238539967328f788f171e2c738c55d0a5939967d886af1f45398e7df904f05aa40f2730c12b1d9202d47974e5f842a4bd23c5d4930f1539768df912f0d5e473272dd923226539661f584c08f171e2c2ae89710a921a9c25b8ddd0f7e46fa3c5c55d001e09a41f7872b0f16192c0c683630ea61b9c72bc319066501ae06f806a9cab3de43578fb09c9b41a47d181652039392e7249044916f22dc8374ddd9f5641bc0b2902291071e1c72281651f451fc644187f11bba4442724cf7902ca4012722d23b208938cea11841e95db007c576442dade610b270fc43700461004a14455f851e3cac2af4dd3826625e2576caed034935466a88dd31d5a059c8084dd382d2374a6ffcdff208137266e48ed09bff3a740b88f74948355f46f08a409bdf090c0154a258c9e28926eec26f2191354e38095529a4305c43df4b5580822d5267ac07300de14ca679cd211aa6420c1099102916f3a547a281671cc51ed60a782f2801722dc00587b51ce23d02677d36319ea674c677816519e5375e11586649ba705d473a4d51a0a63a040b78fea988f39b40b88f3a9107220c3f84c2d820e0c2cc074c19b12a311cc4a847b18312fd61a581a695632fd45588f5491731c1445c8d5097eb5d740ba81731cc52ac6bac8e8094c31a9c55847f397ea30b23dfc6a70f7e1fcc2408a60956357345584dcb87c20f0a6e4c1711c9d36feb2681aa9b7708d4aea41d183a207aa6d7c67f337133de0128202946f28dc63d426582624bd2124c24904ca33da681cd031e963d3415f8f4e9b53050cb264af38cba19845794d9d8cba5504a8e4d3f826234fa6cdd5f50446365ea0486fc99a700c401a802f1cbd2fee5fd8cd296ab01145aa4c2d985a3cd40968f4c94db08141008a6c9a43354c6904bfb81aa2fea669cbfb01b2034473f45f1806200cc0178e568bd717c42fb85eb19a5365616982d721a9364e2b280da9b0336041df4d898c8664926c1c083027936062d0977c9a2301046884d1f806a035c68f4d178082345a458c0d51161359635093d6974f2e9c4584bf582622fd25d3c0d9174d354e10b820f042a351c84a4d4983ca00a40e794c8816b01fc92787c90fba0a64ad440a180fe00bc3d480b50f660a640504d219a42351e102958314d9348610882192119347e1e88de89253093458140b592521edc05a4d17808a010c7e34d11808600fc76d4d0f8096087403d4d039a220b04161902c949329242824d0184760792660c133026a453a641c5b71a01320606980d71d05247648e80d31d052fc65f88c7a985b04cc09881291f711996023866492eb40147508975223d307e025807a980b30148e183cf235d30161ec83cb23712ff606380d31e092fee5fd80cf01ae3a6a5fdce7901a640fa5fccca9242d2f865f08ee7018e39e25fbcbf717f2034c0668e4897f339fc0638ee897ef033c06b80c91c99299e0998a6697eb04dc0958f369163528c4588f0497e317a46604be1819e032472546b987de14d235bc6b90c4a1ada59ec13116792f0e11f937705192e9e0658ee8974b01341ee807a972f007c0924b69826206d2593c5ef0bc22c9a5adc24f16052d5601f8edc96a3032c0688e4896930504b264b3d826a04a47dd413d81661edc09e4b29825604e479c486f808a21ba577c0e709812bb60a1812495cf24c41578f2a95cb04c40b2925329dd2b4e3fc948b298d2b2e1f084ed028614d2562c03527e1276e26989da956b0534b2e47ab8f560e5253cc63d0c9a10e253bc4432c4a1f044e4447981a61e643d487b70f66594c23c80a294e329c487f820f212129c61088215211129b65368a71042e082486c4a7194da430c106910294db082c10c8215219929ae86d820922091f260da8dc901610e363e4838c94d35d3c05386772c59299e10c979c949b35b41f7940a9493064c27f4a47843a07ea520d447005522de0058175116d28de649848709022ff2515c7350a09289ea2d98d2852f0b9c0f882969437027ca3a49e3868655f24c8c31d13c6601c4c847b582da05bc72a400b9cf6340a003d339000e002c3da440da37e3b2420691a68f171e2c0c6878c94173c34221912293db39442218ebe938b3b5c2218f9e937b084410a908e934726f44b5d3791415242e4858ea092d30ba455d49678a1e65ba4b2c22b15b9258e174800f192524be335823307f21a3c49788a110d2236497d86d523e124be36d86d324bd17260f885c8924738845e2491f82420542457ce2d06e12106240868107f2111c4209512913f158ca2a48958a9a45e2416c1250345209e26293d525ed15662ac964890332d1c4f444118cbe226441e84112e161ac23fdc14b01d624ba3d1c2351b751b8633f8235064a4d32354c48707ee1ad445592a92d3a476233ac0471b1119660e881e48baf0f5cb6145b9843200c409994d68b6f04d409c813b1e990e9622196250f820e92212c4252da9134607383e52cbd130e1e88827091d0b8e2db81e6850b134c078851884d3053429742639a462c0a0ecc56d0dc215ba016c07530a1003e016834b001d02e60ec865680332bfc6368b6512ce31aa007c019005a1cac9f2870d0eaa48c405c800f2dfe1e3c31d98c30aea) (q (ReplayFast.packedGroup 6 0x260222fc0152a023dfc00a83591a42038c293852508be395440a915323320b4487c445f9efe00541ac8f890a4e1494353959b1e7211042b0956f035a117c276820502f23a247d59153225e3cbc8da8a13234d22c66ee88b120de3dbc3ed87b70ba646fc7d59153225e3be47928031042a11fc97a4f7f802a54046908f891f5a0d0c1994f25a04652947974e89808a00fc7924a138266032c5094d219b8e1d7400a800f2c7e34840a6853707d60f9ca1180a7291a5d3420086790cad348600793ef002a1a9c69094890cf21dcc36f86e51d12477406d856107fa10d41f385d52ab93a261f594e708b214dc2b097a49a431a9c9f7800f2ee63e247c889818ac23e640d247b1801e14da356c1492d810056a4980148bc728ec1748a2889175b7c72e40159f361ec47c48f930bc6005474496df029a348200ac43707ce14dc0a68143116e2a1c83791bf22a644bc76490231fc6122c10a80148bc71ec47c48fc10a4e14942f187b11f1210dc35681890316060c7bf89808d5b178c1b881a12395178e3d88f890d5a3f0420484370bc60f9cb3b46ad8f623e247e087b11cba538c7c484090bc61494a7985270a160d640e0828f102a1fc472e85df237e44bc77a878b0d5a224c52246138e1e184c3a94f938f621a9c9f7800f1f253f068df8ef50f7d3e4ebb98e5c8f633e247cd87b09eff1cbc7bf87530c260dfc7c947b18d4e3f047ba84b70812178e5a8902320de3eac8a98ec92cda1ec42f14fc187d63ed607584be9f674ed493f83e7287250227d6c1a309d206a27d2c19506e13e8636f97ca936b3ebc4da91569f13472c0c08f889f3715848e54f998ac2048427698cf0a6d3e4e2ea85089f23667c72e4f8d98f6647463f4f8983320dc27c3c14d2dbe3952476cec91f563cbc4768fe29f0b454c7f182d521f123b647687f89cc32d447304f81af8a1e2a7bfc72f0dca474c2844e61af8a41bc730912e9efb445c7e682d322093dee2e88cd89eeb0384cce4d479ee61d7443e464d8c9a19142384cf39a8e33ca277c4e709de06aa7b9c76128b93da63b08f689edf2da40da81371ef93da61868d710df9029605287f89ecf1fe43e587db16d102963e687d116421ef4052829913593d8e16982d11f913d868a98fe31ebf0b4c8cc4f5da38253748984f579fca455c169919a8f171e2c7974eb9a31e452c1698fda873b4fbc1f38eb90739282635197fd2d8d21fe43f85aa9233282448c833717d924665048b9a91ef23dc48c4f55a5024a246d14f51a43e069a7a7c5a10b3e193432298ea8c7718ec321828a8d5f442c8bd86af22dd3d368108fa902ca41b27a5d423063125461fe895108693d1eb5f8ab09e8b3e1c7be82bf1ec53b068338fa102e23b02771d50f0d693b4632d86611605393e6f0811497033b44727816b1dc52c6e5c0829916353d0e01080a69e83508c18a4e95a0de3b240b39022937b26f474a4f3d87de55e430c4e7387de39ca79dc34b06e13ce61f5858729cd3cde06680d91e193ca667a97d09de307142964b27964e2c0a069c0d101a644a23c8c7910f1d2ff60688bfc881f3bc420793a90a5a33d41a58559038a5f440a198ae8cd319a482b4f2186965922708ce111c893c769ae8e779b1639dc7a44f1b86a263cc3c8c7910dde51a278bce6f02e23cfa785c211041642025f0c00f06652d465a88be09e0f4864cce4f0582ea05cc7334f018b0212da730ce611fc53bf6098812b1e7d3bee1ea83cf233d3be609881371f053a2635384b71d113bd68118fab02d63b22778c40f31b1348635384b71a412c6e58185e11635151e11487b4881f151caba840e9ddf3f6c87982d522953ba632c86569ce33b3483981711f61151e2a38e709c2339ec0b88e64937b26f48ac45478aba151a68fc1bb1bd2347c1e48e109dbb053c297497190360ada2a3c5470d4e48644b8999c9d9f03240678e50970706041b84b81970617845c045479d9e151c3a7840f0332060476d4ecf8e56103c0cc878d001e3b3c2a68edc9dcf05c47504ee182c20ae40154edd8e56103c0cc81810aca1e34a718d209db75afc1b84547881e0664395878d0a8e3b3c00796bf1ca93b3e0078eae8a8f103c2a392192971151e2b28ecf001e151c6904ed5a0d23b0c0b88fa29a4341bc76491bf1a423eaa767c181081d359698d8d64881f15742074eb9886e19e49f7843b07fe0e6275bc1d503f5103e20786a7243266744b8852c9d6705940b9901486130c24a82440f8a5a1cac90c9971081e48a47598d93001e0d2c3c68eb912660f9c75b4eb9869614b4007852d0e561e342a58eb9156a5d322e2c5c5226539562a58e5c910739143c3888302ca395275cc52d0e561e340d181430a5e0f9c9f28eb78a965d32759c52d0e56103c007834b0f1a3abe2a594e29d4f26f45354e9f86660dca5a8c0d516a13a5e2b98e9726b53a760b5816d1d613a6ea8081a29d2f15cc0b28e7782e239da74ad1592266470c8dc91ab1fce04b406c89789d273f9c7e686af1fb5171686785c522452e9e357919c916322c45d34e91a1de436c1698fca9d1f0b5c16a91429d173f647e582d11fa13a262a38e5c8f1752dc764440f8aba1a9c90c8e590a5a1e2c4b88549081e0d2c3df9479203645b48c682f914a1103e2a49219081e1e2c6a894890152007c1a5836d0346053c092440f8f161a9c2be852d2432) (ReplayFast.packedGroup 6 0x28400a86a706ca0d5c00793ef1ca65dcca9985dd0d4e4fbcbb9850b073a17047608e788b831a9c51b890b32163062216c9811f05106e35380151ba6003c729833106ae0d843ae828309ce1dbca49924d0ee20d9427284e90142142c2a4842d1f6654cc20d85c10bbb5afc74d441b87ce106c1cc827b0c063eb22e0ced10d4e10fcbd981a313863e3474b8a4f14c2224a216c4e509ce137c1f78e730b821a742ee841b04f210b22e0c22b1ce65b6c39a8d970b81351e34e97b297ff3e8c8a582c3216d0a0e8e585491ba6003c5ff80150ee21d743538e5304f6540414189c30ede524c1ab954506620d94050841b1f1a351cc3793b51b3612045278a6b94d641c26cdd1c31d8641a47d1817114c1351e00a86a707de39ccb6d944f0e6a17042708d9a97ff374c3b7801506ae0d940d58fad09de138c6a34ba7828606aa3dcd68d0f7226b2035c04700d51f3e7978fe320461f3c83744018802030a485c90b174e12045ff4e67ad7e3772729c7e5005a14da6e9c01506c20d5cc9384e9185b152c7b04b279ebe454a535cfaf02e23b2a4f6c54b1bb927162a597c4904b27140b889ec8f631974945951c8e1b1c3429b40a18d4e00541f594c106ca0d5c05087b1001e14dc03a856101da06ac06082b68f63005435383eb2982152c7cd40a187d6050c3d884e9324d005605088250d4e29acad883eb002a53a42ce859f0b46003c0f58e4333662c9a535c6a7002a0284b7986e30c7a167c7c38f3c9217121c5d3481f9e3e099c1358f028c7f44148948f792246447c79b8dd28bcf3e8c2f395d71fb5173e7e680a585a6445a050c0a1014a05347c496de874b0f2c1d243a99f2a3aec0b5901881a3242c7bc40a581a23e2479280a4861718fc3288438814b00542a480151f1202841f795f301a21a9cb6f80750c42053c1b897730cee102418587350b86050c09384cf033206545a885d30a961d743b78c2d29e2173434d85cf03ca667c7778e630be20294cba91311f8229ac1e583a888670eec40f40d18d4e00540508f8908660342527ca8314fe0ba4527443387de58fcb6f97730a9201d40a1842f086618842a5875d0ede64842e0869d0d36115c06d924d0349034600a854901423e24b6f814f06e20d1c35383ef00ea1884bb98e53002a57cc33b80d10a961d743b78e972c4e3adc2e797b70b81394e0508f8902865b7a669c3cb25e929ae10a8a6a930305c475440b59dce3de2052c4cf016a41147ac8e831f7e0dc405281951dd902d63f98371032a02d2356d06114ee419222bc2272811034620487f3099e1ab48228e8301a2115a356c6ad1f9a3a8480280cf1efd1ab606a89810d5a06d24c0c0d51e7e3edc7378fc72cd91ab63ed87cb0ff204747c980f51ca515ce73387f91cdd12162b981651f6e403c16a8ffc88af3d647418fef1ede3efa05acb5122623b2c05a8f3081433e2400a848507d657cc35394e9099e58fcccf96790a6e13042208143084e10842b086ad13022d440d5830b1cd6152c3ae876f014213ac22b97b28d5b3e2424286a7333e158400a83eb2c7e130421085370286053ca3396792be653a426784591f425e143568fa519a539ae7cc8fbe99a739dc7cc8e6a8d5b298435649c99f9241ca356d1331fce41cc7d880d51ecd12167448f89002a133c7ae89c91d260104b1f86ad26fa399401881290ff21f443e584852cf20d8c0c6818b078e33cc3cc8f371d7112167328e4511061f6c018848501aa06d25fec16b0f0d27267ae8e7b005e005474980411f12133ca498e6502521fe43e889c92cf20d8c0c583c719e62ff497949c9899e3a4c73287f90f961f6c73d99911c8920dea80937d035920962a5801480131fe400487d08f4b01143d2805b104a20dc7e140a199a602847509123223e27247864cd39d9a46e48d589c91e6502866698efb042e028400181311cce3e7476b89c9939201fc3e080b28007174c3d480030f321eec41780b313923c8a050c5d31f3e3afc7e08f27026202827e4cecd1f6262847994fc796421f74cc84ebd9d7a05c47ce4fc386ee53641d34fc19f3e05c475f4f9991ba01047418f5920e6411483081290ff2085c06893b6890b44a489980d707b21e64242820d211e589c8674f938fb61f743e58b212c7204727c8c12b03693e2600a8f87801e152a7bfc12b1eeb03d43ab811c9edf1fe499e966c9e7303d4ae246f5a69211b205cc6f5017134a62728e1881fb03f46944f25ac7e4df278dc45d1ee93b8633b9762873b0e7421b4e8989d23d72743c15f1dc139862ae8f1a990704c464144a78d2a129a403c661100d28963228a24965304c459449278b3e249a1ffc3ff2fd938ee34a98a69aaf08940f24a118e122842445c68711150e8e06783a29a431c24cbf4c4d8cfa65f260ec7351aad2e9e626847b183922c6765824f217d122e185837088bf2e9c8c74015802a567c00a814f08be005424580470a4a24cc00780e10e9e3952276d86d26f9122e00a836309da00540a7848b09da3a1c00a44ed802a22c4b9a84ec81ff06acb9680ff005522c600a814f07d614dc3a6874709da22c4690804909c63da471d8e3910f934861aa81aa9427110447648b183263982276c3551f59117eb6f853707d6397200ad49308be540400a445f88be348400a8f890d4e13b47c386a71f12005422f88b109db0faca738537029a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30cc2878c2896b701dc03784be95472f242878bbe90cb21947f74aa19d0615ac761480f901e41c252acfe921322d6c755460d8c1e183403d48ed8102020c728478b810637c21cbc49b0d2a593c1cb43e987d220523a2c74b0e8a1bf222ec6bf11d90da61b491ca884753042118de286d31e2c22e8a551b9e1e4c0078c7b2ff61dec0cc8c792dd20da463a4a558f1611744d6c00f1f190da638185ef0cfe6064a5588e705c22264a90836888bb1e2c4d68a5525b6159c2208aa12a02067422e8d5115460cf45224aa19d022a846e48d8294ab36e4a808d51154629542b3819d0182374c22e4db99b3e414c8b9813920223c5406481b90fb61edca5284410acd36ce5ee8cd0935b065c3c58193033226b44f18567088236248b990531fa63c548af813901920b5c16981b921c244d43ed821f0f6e07ec13080b69b1336e46e48aa0935b06640c98d9f22e6414c7e98f1522be04e406481b90fb61f7c3db8e0f1b6645a417f8261016e26b4220971b2d7e5cd4a018d892e9a0a3a6dcc32d1b7137b6c0b8b869b0745cc829813920a63c540648d8288bb11740d08467231a405c8c88fd7230e134c2eb4d83a0223c546c190529837639c60d4dd3867629125eecca304ee2f72519c1391fbd1b865508aa3146629543708a9e917f19fc45f4dc9865628ca6dccb1d06522a826cfcd9f06564d026cfcb1d063a2f7209dc12f02752ac62878a8481cf039c5584d979b2e06d209dc13b1f711f3e8248fbb05aa40e23c5d1cb0f9e1e2c0cf836d028208a4ac38125004a079485e917918070b147d547cf8f16067c1b7478ba3961e2c3e781a30ace1174cc34ab1adaa508ca6a47cfb30e159c6dc81a108821e2c3e791c51fc6134c8da48ed8d86300a3c5c78b0326472a3c5d5bb2396159c0cb844111da10246cf8ab10f15367eb9a998691db661c6cf85670882065c6dc91c51fc646d426988ec9b3f3464cc34d9b89a600226cbc13902563f7252eca5d063a28f20b9d06f02e63eaa52cd85714b1363619c8a289ae719743308a3c9abb2b041958a3e9a6f50cc190cab90642296209ec0c9027934a614c8b729a33039ca5c4341847a0d04b4f49d1b21a28ba1c2c3e507be0e12146c1f9051926b675689ad1e291cf652e89d115791c2e38b95630e791b7638586dc9a0b19fcc0a4ccb98e6143c64d4c919ade1d42258c4b1095601ea623c0772f8530660648d829807039cba94bf18c82192436545078c9e1be46b8850697c32e7419b8bee88e3540405596d5011a11c24b4c96919252e264b7937d1e990c2e185843f2f652e0e6238fbc92d325a452c4b67a04a3b2c0b58fae94c337247754a379d323db40b8903a93e73e3c80b816b1d6927461748ac08da32f7c66586d1171126ce66782e917b5260610b820f041241fa4b0c6772e4d10f633986550486362421e84b1014d042608499351bde0c62485c343034d22be85d915105863ea2449c6450c7a4da4363485d8d2e60c2408c3ef07d61b323d2c1bb07aa0f2470b46d185ce273a2f5c6730bd50ac600782b10a9638e2184c047009a11b2158c00f05620c2429385250da11bd68da950b21f11b5621f86c68da30d8415a8cd51a1e01242a58f848563003cb728309056200541b294930a961b44a8097c515191b461ab85610a9611042928fad0dea5afca7584091f010ac600a831b192e32542848c3085570aac158807a8cc70d44c22461397ba5a5c5c344a7894e190440845eb887e1b2a2e0d3750cc62582284d2ad255e1da220dd1d123f90c26b728308873b19ac36843098636142c2e085eb0612106c28486cd08ee0e745438c031602623404f8d9e8a130c24292872f0b82142400785510a161d3ca958e2b22a60b0c85e441b8612149439785c10a12003c2a8841b0d9a5b546058b0b1522321c04f81e11d8e3a3427496272abe39b474c82d51d49106e2e0841b17c10c265f085eb0b820c6c2858673127e4d5430983090d9a24c423b839d16025ba463b8c2b16ce47cc368c2332f910c262e085eb17c20c24309c673001e1cbc29289d108361b34ccb893109622dc449987530dce0d0c2a58613067a465a20dc00f13a21d3c36a43098a4e14947c3874f0c16185c3398493001e0c6c285841b0d963abcba699d701c60dfc1848370883711dc258841a8c270d0c5c183188bd71cbc2e0800f0a4a0c6c64e86d10bd61b3423b8509161a2a4c6068c890cd647cc04f81e111b220f43f7995908251426249870f0cde1424b0886128bd72c348f9885d0bd51b561a188ae8da3003c2e08c9d0ce624fc9aa8b0d192230dc33591f311b2342c2f5893116e608ccbd045eb8bbe182ca328c888b8300542e08be10bd62c1c8f9866b11a247449698b6d24ba4ac461845eb801e005464a45c1802a325a284c05d0e1e2484a04941e883735bc4d9839d8ada0e7443886d50da2505a1ced8f90ad90a0e0dd83871c0e36347118d051ae65a046ae40a1ab3227ca00ac015014257d42ce859f0d4e0d841b283571a32602c2f58283037600d42ce859f0d4e133c6d58ded1b22602c7138213026e11cc5f884870f4a34a471f42838d4e34641f586eb0dee14dc0a18e53144a34dc78d850881430a0c6e980a1002a1a9c0078e531f361d743b885610a920ff413d979a8507374c14184e7073a0054353800f2452394a1cecdd30506524c20d84e509d2) (ReplayFast.packedGroup 6 0x241458748d3883a1abc1a1854d129e234c11e869706820abc92e828b2a02159cb13912d1d8e093c85d48d391a6328c6078b750e122572469cd8911a61a345c38b4b169d253e58e8b0f16962baa469c72111a51abe63c86af129e10724a8c5ef28c9253e007939f18f631d4a8a8b008d5f253c6508ca30cfe1c2432e832d0d5d253e63c8d890e42291463e49058e12555a469d2eb18352336384940c915f0f64b9f48a58cbe234a20ec9ad0839218e262863522b5204e38286348feb0564bab4787898a5d523b5cb750eda327a333c0c10cce21723a4c2af24da230c0f785df0c7624c220ecbc10e92107466847499c3631fa3a3c1dd2d1d1d0e4d98c7a8e3f1c043fa98188dc31e744eb46c18e4619fc3c0832711bd1abe3919554883f2344a8e441d86722f72073c0ad014e039c20f841d0ce6023421a439dad4a328c5ba8b0f193e1c041ce98848c5b18b4c0a406b80d614b2328cd8b206918960bb8e0c80d701ac1a5895080d701ac5434613abce35fa305cf8b20ae059480a41098e421c7c64f406b80d60424007854b0b63524c6ee44858042495c147446b890a398a180d029208901ae543806b032e066408499712432159c22083012aea064c007846b0a963d1c1b096bf0fe63e5c5308b830b62182cb294301860231fa305c0c70f6e1f6c0dc82d3209516c61698ea48603054c0078c791a0a0c02235c371102224ca229c6250ed50c0633f8ca30cba218a035d8d900d509a62a4974f116d0956409902482e702d4822410782e645e2035c10900d60d0c083826906ae2a1c12a83012926002a180d50115da4e0212ac00f1b3e55d415a937d06ae0952134c10702122044134852f028605241808a87001e191a180c1a530be24fca444269950e042490c9575001e152c5c4410780d60d1c083921912e1041e08481070e9e0dcc0358343068e0cd418d899d001e1b846d9865d04d21dac50488d123a25ac2083c06b068604240838301001e152c74086e08603206c90c810700d60d0c1a3800f02120c6c2a5899d1cba16c46ee86e0820f01ac0ca810702120c041b9814f05de48642978d6d319d0c06007806b068e0d0c0a9833506360c0463c82698cba09a2180c61319a109a63b588d123a248541808bdf2d622f6a083cf0700d60d0c1a3800f020e0d546cf826885731e1c72281671cf509a6357899c820f01ac1a1800f02123a7a035c1092e5a09a415c87490e860fbc3a7822b06da01ac15786c50926182c30086c10d7a33540a181a7316608047a781072f660c3c186952b03b6233217fcdbf03510ae613481092e5a003c328806b055e124cc1b89050286053c0d381ab06da0ae4361846b05fe141c187845288d715448cb42b982125cb4134865100d62414c1b800f029e15440a486950d8e19bc9c288ae8483090415c81da80d71944134810908d6053c3a3874d114a01ac06087e488d719441348109129e1944134810908d606a406087e50a5d253e0a197f30059241615989fd0c911946134865106c2003c6c486b98a9645da328c2690212003c23581a70352050c092958701be577400f81010632030c15795010dc2191e2a588b688d736a47ab4269821209a43a7837084d30424134814f0e8e1d3417788a50cea1ae405d8f4f1ada567c48281a72a06191c328846a920b02ec366800f0a9639749be896f153d22960d48b4903551ae6084850b0d9a1ae40d3811b1eba32846678c490e424bdc9e984d88d731b3400781531eba32846678ccd18921c84262915b0e1254d443388a510aa348c6639407198509a61b881098a5a04243a7814d03820d8c1ae800f06ce0bbc6b6895104d2204436699971b8624cc33a93210d72007400d89eb120a27bc4a7869509360e5c196833d2ca202b46ab8a55220d25465fe945484d304241b3800f0e9e09a41f58e5518f1042608483430a5a003c0848359031a2542367c26b04de432a324c69506121904cb186ce8c83190432486c6956b0a9479649ab87de09a24cecccf153e32845ed8b850e4248224b2c6ef0ea50426084852c92a3367c8be41098212003cc9346b980960a244ce41099bde042232acfd922860b54877446f9e564b92084c52d0d7226ac1b581c10302062c0c3814d12a20c541898e4f0c96195437786fb021225942374951801e25442a68d9f1bc525460078269156a152c1f089509bc7457c89a82d31fa51ae64d58181029a142c71186b90ace103c98d94791bc65c249778d9f1129388e5fe85669c2f4594703d13705a63f524d5c9ab1bdf0fac1344bfd8a16103c2b298db2636378a522d2e70cba5242504c15917bd117e22f911682131d4c13499710dce3d6c08449e79cca2ff473d49ab935627667c3852c935737bc4d5856706ca062c50483e104d126aea498def148a159a4cec9e713b227bc4ce89ab129d29160c08e071bde0d940c58e17148a14b43a186cd1cba333c54f8b85067a27ca522ca4527fe09a270bc3650d362916522881b040129163f88ef51489383e3519423051d381e6f785670316381c071814d291a0ff4237881b1ad9381e6f7856703161194a468ab512a137be2b2840f06ca142c98d8de331b62044a6f4de39942312466387250742209a6e9d95d30d1373e7ef919505a6453a6e4cb29167a3d4a6dcc20b042a433a53cc1bb070e29e204cc243013112262448c989b07)) (q (ReplayFast.packedGroup 6 0x1cac5e28beb07425af4444888f2552212442b8541089a13740a980af023606b2136c55d283a248a11cc23918ba32dc3fa886d26266154c518b948473628c2ae8949283a08e465d8b7d04da32ca11cc23909ae16ee0ac87f5263a225a26bcc6118b209b60ac983484732d844ad823917210966084803904b209b45e9894917aa1c04a8988d9261e135cc518b3a89af2f545e9855d13dd09b64a4826d1926135cc518b7889af1c0411b833712a909b62ae98a3283a20042ae941d314619742078327038a164423b826d28f623644688899242a1ac42f48b77097b0564bf1426d96f611fc6584259821200e42ae82591292628ca0e8bc5097a628c2ae941d10020d2ca0e8bc509ae0e8432e859704da1c04b5e95432a2509b65a188d3272e09b48cd44d79772172459b44bd976e107e7108b4084b3042401c8949064e475cc78867b0d321a8438a825919261c04504841e88ff26544e7829505c23cea20fc32716ba131419b922084b30c9c32e82590e022bac3b342598cba0c9c000825911a21d9c3698c3304722e3c11b88d284b30c9c96c9215266e4bdc5af403984b2107c01c8cb9197e2f646228cb51b5e0c9c1fc85972a3a23642dd8b188073107c12c847f188632cc01c8bd68907238c954988e88ff107c12c847f17a666345d8447f8d8230fc6578039b11e4adc4748038883f096420f84bd19ce31945108bef19d208e61d086870e4a165c26283f90fea21a44338847261e215422684470906230c26b84dd0d5611fc2f696cb288a5e843dd8239016112f620f8259097a317c5f483270f4e27ac64947a797d20c9c62f8ce107421a1c3928a1514321cdc26283f925ee4e5c413886910ce4adc423930f10aa236c22388c324da13749ba83d9019a083409787a6897b2f3419384c502b254740fe88d125b256d220fc41f163631743458be7097a1fd258dc259083e36bc58d996517752c6e6d787210f02238c9548b1b0fea283e1918a0e96371c843c088e3255213140ac85410c6e4d3220fc25928a62f14342929911c64aa497b929911be0cbc507425984b22c6c5ec8cbf064e32e420f8c4507f20564a1e4b1b98e22c6c5e98c3f064e142258dc65d0d824ac45d84b0185d231ba12cc259021129163948aea8f0b05a4838425984b21e145228bef18ca0564b8687f4948b1ca454f8bbb0d1624c43c047858f0a29145de8be917da19746a94a458f0a2912576c3270e5213140ac92f724560c1431a82350e022cc2522c3270e522914380947b15d7234496c88d7098a551a3c2c7290f0a5064c6b8bb8953f0ce413b4a61898a056440992f6948b0c9c6498d1518c5282626281590c6a1fd24f5c70127424bda498d96d11c51b76a0c8c928bff0cf4a9a45c18b2a1702172c33306d9096626285ff05ca1ca436e8259063e61ec64e42598e522fbc12c8be28dbb31945dd8c5106720c7c36e45ff92ba0cb42ff8c5f30f62eda2ffc65d2a3a23448e885ff30262ef22ffc72902b2253a12cc25926fd14f61fc868125550b96396870f281e17fcb9e89cd27f608946a44109950e01ae084806b285e04241ce810905ca14f45e78bb331b6004c63d8bc5098a165c4c3886725ed14f608482e531b631ec38e831f0a7a319a2b2d7710dd61b7c52a834b0d261d7c49887d9055e0fb4c1c885d08a212e40c5865708423cec11d89612c6514f62628159102614f2172c10905ca0e762b28f2085cb319c5e0806b05ca003c63d8c7918ee05642628c2b07f215046ad96bc85cb004c084406b821201ac50482e5199227ac1ce81091946312cab58e2114c22e1a172cd8905c90e762b2956a85cb04241728a450e5631ec3808a0900d61da446892d92ad60e4c1ce8a618682065ca3e42e5821201ac172856514ab0d2c96b42e5821229143958c7b0e021da446892d914aa0b945e74a55a5b20b9497b8bb2948b01acbb881089413042403587312ee10e4e262839314110b960ac82e50b3101ae0358c7892bb13144ae92fa80d701ac63d810913d60d446338c7d2dd2131438095132aa6235c61597a928c231da3b5d81d2e62201a035cc7918fa27ac522854b0cba0424395835100d648c4a9c864b0ed6177c3a887590dce50b4387959f06c20d8c18c8e5d16365cd46ff4a4582121a64a9c476b948a1dacaa193f2948b282495b88db27e5282626288bb8a7618ce319896e8b331d9c46892d902b214fc31b922c898f166426388ba93df5074c0e8bc493d731f43848d9f0a96510446b89eb179e1314394989a93d7367ca20815911a2485496c9448933b1a6cba2410982122a1a20ec6350a81042620e81090f2604246688b1f0cd64fcc65284c519a21c24394945692df1ca4a1f495da56e5f924a7c709065a1d9ca1f88d10c665daa469c3f924d64bda357c7091a250a8e1a1833106261b9c3ba428b8d1a639a084c41d06860424198939f2afa31d458081e103d60a8a084c6af083a36244698673129e0a2c651866b292a14244688c3923a20ff440c8b750d1a1e04b4c8109006e31ea145c41d0d5e253c1a1895d047a1a5c1a082af24ba0a2ca8085672c4e663a4aec41d0d5e253c46987211b120d0c3b0895d02a66384468949513d62e1c283868d098a4aac94c83f307f22394625885509364d0c121896f12e3152cbde496faa02598c0d196d90236525a4aed88311a252546f6494f963a) (q (ReplayFast.packedGroup 6 0x47cc9f9865d165900de2d68057006d09b6c4691f315d100de5ac868d0bda30fc57c91f311a247442ff8bf3006e310419e826c806f00dc3c48c3c8bff47cc46c883d046619ac1fb809f2e02232ca578c3b0b2e11dca538c3c8bdb2d642e0d8cb13ad16ee0ee97928b5b635c3848721098a2bdca2b91f28b0f0ca45994543815602b4a80801f00de20b22a0c329162d1376632832b15f9127634e828e88ff1c246754057865a142201cc1090072006402b855b038a4f04007841f015a2b5c9708ba080af00641ce80190072015c0844323b12e2d9202bc55b038a003c9e0847f094619c43ec849d001e0ba46378b090c360c8c02b447f88fe258c64b447f88fe156c0e293c1001e12760ac8c0d193631cc58687870e361314191881288ff19fc2ad81c52782003c20f80ad05b2300457f809f1a0e18a220fccf527bd0ce62c68055af8a55d474a40198212006419c855d314650745e2805514aa2edc20f8bd280ab1574a0e8bc512922efc5d78bc900aa5af219cc019179a00645df98d7175d096e33082990466096a129c89907f21a045d18bd508f627d42088bd0803300e4084825300321574a0e91d714aa63c433d86df2766301c58386891915006619c855d283a628c0e2834b31520c6c353801902b21fd450b8ac708fe2c1219cc55d283a628c0e2834b31520c6c5ab847f185d094e01c8109001e12740078b010672094c00781c509ba4ae418d987a8a37056443144dd85d2324a129c253001e12766398483993630dc184c31f0611094e24182530cfe2bfc0ac83f9063e19846dd8a173101120e1298c28880b0c246494403890665a21a9c6d70e2e304c3148b1486730d4c5b9800f063e0ce21a9c353186e31cc26281590fea21b495b931308063034b5493b3252a326c37f831b0e3618d2201c159186e1a3c11b87af1912489c18d97e286a70c7c007972524110ce65ab8b6f2e4a29845b243098e3629820cac237067652d2028c5ef132100e60288bcb00720424c728194851b415c7588167202906560288039021206540e28c9d06125d44060855b0a9e0d1cb6a83390a8108ee11d828c869361d43128668861303042ad92b5080610140e283472e5253c407f42779d9245e40bb8faa832b06540288309193a05641a9868d13e20d220cac109007201442ad849d032a129424c854f0612146c13b82370e4e07c426e8a0321f113762c3852b09ba150c08a8025003e080c7fd903b02ce02a474c45439d0222dc18d94892e1e202226ed4f11a32044c1018a3686130ce45f04195821200e402881c5093a065428d4277996609dc6734195846e0cdc2ad858f0a9e13742c8852914020c240ca85ad126633b42a180bf0b7608ac2ef837306364cdc40b930f0eda32cc4358ce68b77046417285bb06ae4e0400545bb86e6220c18d8057196d150e2a1846c8b5b02ecb898543807606920cac3370ab61644294830902a6180c44b98e9102e4ec4cbb971324b619ec0578195126602f4a4f43b18d360ec4303979883eb1cb430481f52c5d127634d872d2f16156c0e2849d094a126424f89330a9e163428d8d270c1258bc0fa98690636327499b931311d64b4a24ec55b038a1a6c396978b0b1e16442a78529093a24cc67686092c5e07d419998688a8306acac38f968a372e7454f8b7c80a3042401c98e500a1137634a855b093a19cc251830914025424c1b40518072014408484d78946156c0e2951f03fa153a193c4a30ab607142c88309140235bc32441fd9c765c8c4cf94a72a02250a028c1fd021200e45e68c7300a25d44b948153181a0c9ca3588d1242a0c1411a8b0c80a32dcc11b833700a111360a09502883b16443ac96b506e107f601c810903fa2f1c63681c50ab610740609751068e5ca40d595872c9a01bc2a78b88883b1c84193974a83fb042401c86c1177e071433f855b03fa16b2181d8e7175509c623b87b083fb1e14c0a405d8e2e1c845ea4051864e13140ac81fd060500e60848039313a00e4084805106665bba028c05100ba2fbc5eb84c50e422d142ff8bba80bb014402e8b9d197e16ec632405d82b201746218b7d07f227542a18323162d0176390805d0fea4adc4748339316d01765b08a0f24110146084803900a201741388bd9177a2fb497b8701256e236cc428ae284e309c45d88b3b125e2b62138d90f283265945dc405d864e01740ac827116fe311465e868f07f21c042e08cad083a4f842268c16883b1b6c36b841c889b1c0425694a7196a165c9c4866b163109c65768c630e0229144ee8afc80bb0c9c284805d18822d6438082370676255202ec3270e4250649048b5e80a3042401c844d04e22f645de92f710d24adc46d8051065e2b8a028c97f26ea2f94490805d00a22b8c1c381dd10722eb2138c44d321e09c45d88b3b07f21c8c19e98792a6a238c36d990515b109c6226872104e2131497b953510d24adc41e88db067a135c59f8707310a146a26bc941124201445618387166a19ac50d42718e42643c59b84c5067a1e0c47388e324b64c3c954938f0a762e7c31b84ad006e2f140f8876d2e2209c2226ce1b18e630dc19381590fea48ac95b9939266e2b421a9c2e917310d261748cba84db1c5ca43425980f6335449a423996c60ba45af4039821200e42ae825904722f5c5dd8be70d0213141fc826d168a0d4c1a494ed0e2a) (ReplayFast.packedGroup 6 0x1e74954944303e907f619e8b5283eb13149c68c0a83c708d45644157817615a407b800f03c6124c0ab893f26860ad4a11897082af07e40ab8cbf1632305c26e866b07ee027c46c8d0b107a1fbc209841508ee0e1c49081f51959055e0fc81571666309c336809f098a4e3c931886908ee342c41e87ef28ea0e1c4908cdd03eb0784a32971104ad055e26e88d125b213140ab92050cd618ca0f1c00f03f202ec07b856903c6096c0fa8cbf13ca2c6465c91f311b223443f78899242a07f45bf8271326e2f62138c3470d460ff496d925d12224f344f482a90df63a1c8ea83b707620c1c211979884b70ff400781f9017603dc2b4833303ea32fc58c8cb923e623643f7889903fa2dfc48889e92c4e19dc65681e10a9642f20fed6f70fda201c2dd8cac83eb003c26281fd19d22cb433581f483fb003c0fe8661193a13140fa41fd898a003c599865d03eb16b495b88ba83c7003c05d81fd03ea07e42b4854d1bea13140f18af5184a309c330896e83eb02ec00781f503fb32fc58c8cb9182e197426e809f090e23d446c41f9865a161a0fac31b017615a4007854d098a078c57a8c25184e198471b896e83c713140ab938f107e4adc2d68ce882af2ccc28e8af482ab126c0fe410f8cb621fa086c3830789027604e8331007102fe05580ad2daa5d3cbed8023004201cc03886cd0d225cac30f40bd815662fc05640bb8212027401c81c50686003c198895f3046022c20f8348813b042401b98e50001019e2f4876a809f1a54a80899f08e1000601b80390212000426b8343038a156c027975100ce6192027cc9d0686156c0e2804f0e4602745be8b9517321314c09870502190276391868d013a324c65b8705067a13143c18e0127d1027639180bf0e0a02741948299021e02ec19e80bc821f1314c09810d9c7a4fa205fc68d0e462cbc19e823305321e0c88988e7005a496c17f80af04e902f68b2911706c2450a027c3430ab60714027852b02320bfca808a6a81770b9c65d409d8d1a2c5c59784c525320cf4700809c809f156c0e2972d009d02764c388e480af00a41e0404f809e1072000c109007200dc26b805700021c8c04e8c930e021b7419682e70ed2235c4688803266622048e8958f05d6373496983db11222de44ac82dc813b042401b84d700ae000405d8709021200e4a8988d123a2235c33f8343038a156c196809d03c64974033829504e2164204ec109007202740aa815716c902ee084803709ae241402b4067838a156cb948da92fe500060848039006e135c0fa8723120a000465786852739000632e80010dc222aa000c67f00720d0c08480370ab60714b96800108ee129424f86b5126602f2000c109007200dc0fa873700020d0c2ad81c52e5a110450085910b1e0bfc2949493017e02ec2a7893319da10241b88205043a088c14a938117fe368c78e8c8107b2063c3f98e9100865cfa02bc25b00720bd402b8cb90e1232f432e89d705ce0cb438e88d71a424ccc440810f021a0bac6e685f70a2e224443082db02ae207419f4057898a096c08481c5065a510c468805719260b9c38d89890c4e17b202bc4c504b600dc084865d00ae07e4033972902a6253a02bc0370072042404e805684b7042401b855b04b60c9c15a84a684b731cc2628109007200dc0fa8709288616b446c88d7256e226412d976919c1096e01c8343021200dc2ad81c52e5a096c23b84a50932127c49980ad06e20a5435b94990b02015212dc737021200e401b81f500020d0c2ad81c52e5a110450085910b1e0bfc29494930a9e02fc05d8409126601ec1b88205043a088c14a938117fe3c743288c81031e55b43f98e910c5e010c457928c83eb0d0c2ad81c503ea1264b6a854f067107d634d855b2e5a28042c8858f02320bfc2a780bf017654049d88ced1e3a0edc0fa815f005507e6392871b19c9078e5c687230f064b4c5bc8b7730762dea033c44128862364987806719722dfc65e981d1969019ea2188d70e12131403397691725019e262944311ae1c24bb48ce100ce33920abc65d065a1c043b388d123a24b4c6394155997a17045bd409d8686156c0e2972d17160304488979703f2058407f83b717f1015e32e803700ae1c0438d84c53049019e380865d0eca235c440871b1b0a1a0c380865d0eca235c40188d91132496c3f788d12aae131438d85f90bee17bc033832f04660a6412d98590d6a0274247884b0f6e594c13a827305a2253c0b582ca80cf200c262871b0e0224ec49b832d05ce253c2cd84c72b1e0b240ab81e280af197422084c500ae1a0c4828a1d143e11fc598832d13ae1ca411982990f62236446b88d10b36253c263928d0fde055c0aa83d930b6645c3cb8dd480af24145cd4037806e0424c518109007200dc2ae8351136e1e4402b855d06a21e440b089b7038a019c2c88da91e51019e0e2855d25ae12bcb5c97d105fe00b40a08f3a80af15740e298651b5262ccbe8986d1e7500de01b8c9d006e31c401b98d7186900de01b810900ae019c63992f7256e236c2d6986b09bb47ccc468af480cf071462284dd15fa1c2426291f311ae019c631871b15fa47cc46b866b098a0b9c4c385ed929e28446c740678e5221e46918c5b00ce314a02bc0571852510c39084c5325d00de01b85ed188a2dfc4978b188bdb30dc97b92b711b647cc58645ad91b6)))) (q (q (ReplayFast.packedGroup 6 0x7664978b1282f31cdc19687090cba120442087f70f6201140d7829503b205e41b741d9865a1c24340865d090263743d88d9d0fee0f6c10b81b3036251ca0e1c0bb00ba0764103834b006e070c12e92f710d2219c423930f10aa22040fe87312ee2098c5f394330809098e97b92d910e221b498988691132211c1fc86810902622c2238beb073e0c7cbd693150bbe097e315971484bb070c1a580372462636c1fc92f710d221b4423931304ba2f9ca1984bd17290976b7f867b04b9070e1a5803703864bdc4348867108e4c3c42a888104be07f6131827503fa338c3a4888d173109d666f891b1925098e1fc86810902259c22383a119c5097e398977104be324c38294a92df2484a12fc48112ce32620e1c34b006e070c39592312dfe19ec1fc92f710d2211c12e8dad1c422e5212ed31b0902111c1d08c8e84b743ccb6890f0840f25740ecc05d186a510c46892d9072507460a983f9144d055e157834702ab0ccc1b540bb80ba00dc2b485670ad2649a05bc31f0a3501a6262945680bb0e740ab806903b2096c05d856903a20ca405b849b302214b40aa820700ba31ca119c71704bd081e19882a303024d4205bc6710d2a02ec2b484412fb6379c103825d0e2e097c5d1809f07ee19b46838ecb04662cec0608347055e4c843ec8e511d4208c423b84550196638c95f8ebf016e132434287c1075508ce346823323b509761948c1717b208d44c14207997a2f5460983f704be081c3bf835283a3096c05d8569162a074412e8ad9066214b4a70917484bb0ba458c425b98e62bfc194825b04ba1c5c12f8bbe84bb324cc398bd484b74e7c6378c6d3032239c685895118d1076612e806902ae076412d827504c61c5c12f8bbf02ae01a412d81d904ba09d41318d5518e21c5c298868d16c9098e65d82631aaa237c9698b7a84eb2c5458b871723c24bac0ac868d15b23554564426399762f54384866b0b31097605d81570ad2098c05d806902ae076412e87170e0a51c46d3848884bb32ec64981dd8e121c8c6d341d9817615a4665826280d3055c16c806903b202ea0e8c31b0eba15a4bfd8775244e1b8c296854929c24d0c97c893f306e074415982b52172508c15f82c52f76453c7d38147113907661948b090e421314a0b88710a1e1c1419140698176055c16c82db0e4201a4287870503b2637c43888c50ada1cec23b85df128d076605d815705b20b6c12e80690e0a143c390844103ba1024262987b0606505c4bb897303b1077605d815705b20b6c12e80690e0a143c39081dd04c21314c3d94170fd621c4462856f0ada1cec39f81b303620f6410c830312ee25cc56f8ba9278609d212ec0690a1e15a4198852d22e901a6034987b179101a62b4939f066201a464997fb054645f429685490302126c9a840698cfe604c76888e711d21fbc3d08069064e15bc68298e72556059c5788c210c6e078412e406987fa19e440c8c85161201a45b743278a221434c0988e90f42239c3f78d0b1da219fcc7392ab13162bc44c68c210c6e0feca3291e30be664649f843238ade05a431641d990e223140ec42db82ae0b6416d80bb0a1e15a413143038e42131433f97d285b71c84262941711a2510c64c42d982ae0b643c9827105b61c6c382851b17990b6e5f6810316610b6605d81570ad2326c28782628517325c6948b0c84e30c7c709425f8652097a02ec2710db2017438b9903110d09c61918bbe84c714b4c4f41dd83ba2a7c5d4828b16810776c0988e5110219fc0ee81fd8a1e07d63828dcc83bb0b641814157817607d40ab81dd0ce6126c97c8695001e0ccc49f983709420c9c15a8cd5270a38b4499825726ce05249a841dd8ad21d8433992f90d2a0ff40078507127e195c15a8243014e25c20abc1dd18da003c0ee815704b607f49768b1730e62f5a0fec1f50176003c1fe8569068607f440c8b47171649742d482710a96045c1b28e672f8907f60ab81dd001e07f458b8b7d0cc20a64119826284e7440484582c31eed098e391833d24b23d540f781f10bbe267465941fd82ae0774007825b25d907760fa8157001e1c840ee8b2b098a505c468827319290776c0988e30f3a19fc0ee800f0e42275c2628d0505b24aac0a986371796239c3f788e5001e0ff440c925d25b619dc14a831b04c6437464341dd83ba1c84262941711a2003ca218c9483bb604c471879d11ce22643f7800f13ae2c2c1948b711616201c03487ed0bbe321c0ee979083eb055c05d81f503fa003c2b4854d04b60b6c199917885b71a541a18d5504da0b6c5a6991115910b6e12d868d05b62ba460a87230a610b6e346825b07ee0b6c58b82330cda027c95f8477064e5c0465543278cde136a16dd39b25d507f600781fc84eb5d7c31898e683fb02ec0ab81f50ad215340fe833304ae45e2139c45325d507f61a1826d1aaa24141a185690a9a466476481fd013e639c3468ace84db5c6ca46854284b70cb42a0425786520c7c1968ae083eb003c0ab80bb04ae07d4139825b065a547446c88d111b620f496c87a104d909ce69b8cb718222f4c0ac86ae84db4a7c4a28ba284af055c0fa825716562c4c65b8c1123e64a0c46c939b0fde1e04318868d2ebe35f45bc42578176095c12dcaf30cfe2c5c60a83f7013e20fc24384130db249e212bd90104d907d60ab81f5120a32520fad81311c6) (ReplayFast.packedGroup 6 0x1d7420b81192efe022c03a873507f104ee229867106e211c41a386c90d2204ec100820300ea009408a8f1c82770dc400c855706865b947c684711e3a00642ab854906e2067c0d0813b068e114c33886c90d2229b432286cd06e61dbc3ae84710032133c2108119022e5dfcbf7807501de13dc0f683791a222d4473184852b8a1f449798efb09064722242cfb702ce39ba241c3cd07a6467a23fd01f02ce3b12238c371033e0d1c03784530ce236f436586cd0d22607c235416b89ee13c40b5445386e20d0c74f441daa361072223c035006642b221fc5d1338d10c63fe82a688473f8416a90f680df046408b806f2ce1107e6ca8f631f9d1076281833f0df633fa1a9c72f023d090e18986ef062a090c96d956f035a0d4c061441b93e610c45c082150f1637c403f8e74882b44d4805816f1d491016a79843b19ae0c62201d423264110066238a7b278d0ff63b086e905b50fe6692861e87831cd4c30978b0c0a21ea1dbd7cf32990ec67a193f6827704ec0d887ce87571cd41df439f8ec25f02185ca791ee60c2a194cb2906510e4e90f800a8707487cadd81a487030ddc261423dae4208f4144849d08e90d4e4f18de10056132cc7b43498a02013467e417982fe05ec0bc8502867f1b7c3728502867313dc278887c82f31bec2668178865f0f5c1e591b0865b50ec3da4329967a37240978f3485b30d0ca8081aa85230b6414891bb07aa4682193d3cd056d0b661eb82d88267320c2db813286074954181843900e60e02191c2030402008403880c2863f0ebc332413b827204ea184c3eb2cf10c1621f855e86075ee4200843885d70ca41ca42db811209d2099d049026604dc7a942d987a20f648d242c98422084c788429187a60f6c8d14275a9e233f4091816284e3149c292807a84db167c6a3426383f6176c352403786520c7c699827115aa00dc56d425f80c60184179425d86520c7c56b4099813200aa129c31f06522b6c699848115a9074e45681d312c108c656e8504840f089c0f241fd843e495a0f1c56b0bad076614480e32cc6508c24241d18c060efc1ef925506160a4453c41c396da3254a2188d1242a5f8c5e3417981120c440b141758b3e5eca08fc119022e524c08f416b87c636020acc3df097d040ea1d8d6c81f3039471940bd8a965db4756816b202102767c1900f02d63aa2042c0852029022ea9582270cee3ba2042ce9d1f1501761ef96b2806f12042b8887310e24aa420d4019806e022c042806b013a4a5402e80190ce2479437398c1038a0d0c1b79823056a0d22042c08b006e02f42b48671010a0174007834b00265dc4b8486df06365f642b2942f18522efc0ac988f10da4c4c98a97e303c502f60428037001e31bc01b800f0ad20174042852d0ace02f419891c722fa0ca4a7040bd8ad2159c61485690a5a471c66584031545022e045806b038a00dc02e801906860cc41b6982312be09b4007986d0691022e01b800f010a31bc01b808500ba022ca178013185231b45df8c6b063e0564c4785e910d221b498983051132097a045c08500ba30a4636805d0ad2159c0458037001e14b4340997316b604648e591c70852332c0e88b668177159c8e0408b810a00dc02e80bb285e004c0458c11187e2f4c6578b130b2e1a1c314408b806e017404280bb002650bc0458569096e389405e8bf3176230f445a8af8817b0174042808b0ad212dc8e08103017a03e4761917102ea05bc83481812039040e0818e4d291a65aa081c1812e363b5207cc56900ba12dc01b8085011646fc3b8831b2382389ca17800f0eba02f476180f9203a059c2b8887710e638bc12940f9830203e408992451e76603c350802c8177022c2b485670ad254fa045c08b17e6121c61f408b89025202042c037001e02142b4808b00ba02ec1a5942f0026040c0bc97710ce25c2436f831b2fb215945e4861b110a4bda0bcc013285e003c649868109022f2418f83f91c5e210c22383a11919040e01b80bb00260d2c00780850ad2022c08186932e1214b40bc847711fa0d941b082e705bd05e6287942f061221145e24103a85e040c1848bc682071c1428793eb06122f1205dc037001e022c02e81030176324c29e8c9a8177003c05d879309062f32081c037001e0214045856900ba19c4081833106861e4c9cf91e5241a1c8429686ff047a159c9c88b6f1612321426283f90b2a25344514103806e003c042856900ba159c296939117920c7c0818b08817724c4cb440b78d321cc4452408b806e022ca17800f00ba30cc38d8705016e2eba045c05d010a15a42b38037001e14b46c191c6810b00e401b808507f263543c94085806e02740849295007201740e283430116608c57b83290cd100de0e18c71017601740e18c29006e05e4042832d0e120d2ca2188d711a2200c44092d92afe4becc47815303fa081c0ec97710dbe1bbc12e823105ce0bac9ec82c90bbe1d1c5e8423187f20c6411897790cd624f212ecbc528fa2c444978b7683b3510c46892d92afe054cc4781d917a651f45bc420797aa2c54a3e892f16f507f604287312ee231b2042c3f9065a1c24340865d13ae120442098dd2a521fdc46c88d11b3a1ec436d81b30362211c44c92d9042e2284225957f119202140588a110f761ce44f094d682f3017401b80bb0696070c61496ff0cf605e4c6d923116f2)) (q (ReplayFast.packedGroup 6 0x62c0c1887b048661840a281ad0ce2489cbfd87750a925c8c7d084b10605024e00e95011e3a006400d82af056a0074013921f022e654cc584027aa0200640c4835706860684005811f0dbe1dd412b828c803b006c15a82af0032009c0de80930036009c0e28365003a379400d801d2e9e009c1af81bd038a0d9404c8e4f0a9a09da04cc1c504ae225200ec01b004e0d7c00e82a304ba0d9404c818722f9026612e8e16803b006c013835f037a07141b282b3013205ac0d69935062a0c4c74286e70a9653cc21e86c5095612c400e968a835b095c042416b8036009c1af81c506ca0ad47a0825702d6061c35c416b8036009c1b2835f056a3d0412b81c50a9644d47b1915e81330514013c01b056600640138557034a02460248d611a89009e00d82b5055e006401380990122068a04cc121012748ccc308d0e81230d5cc348021004a4e0408b800a804f006c013974f01220d5c04981a2812315246a8402780360acc00c96e5004e06a4c2581a306da3eb4090921f09e613ec25880910eba003c1518f8d330e569c3b786fd0bb24e0478e4091b096006c15980190346048425882b500f606a427c921f02463eb41b68333326a141c62b80912a620262048c7610ce65d0435e83f1085e3772013c01900365b941ab83430122003c91387751f1a1b7c372802704ba182a013c019243e524c08c8383022e141403b8561004e0efc348944d2dba055e12e935081230d0c00d835704ae182c1a1801b04ae0d5c027c06f0519006e048801b03160514a808b6680370064048804f02ae1a9c00d948d02d6051420d416b803602440e285488137448c786911f14ee401200dc0190122013c0ab8671038206f400d816b01364fbc0e980bf005200842559663102a0e64c38960c82d761f423784ab1029034626a8ac704662ce204dc0190122013c0ab8671013661f434b83c110b9026e04881c1009e19c400c81570036026c15181452c4e012c0de86a7017e12c41028b6700325b940a2818707520274068824f0729026e2018429017d006e048804f028a00640ab875d038a07040de86a700365f646e393ef12a6106ca11966301ce008c01081eb076259ac35d974c803702440a2801b16ce0064048804f02ae006c0d682a306d61dbc3ae84cf2cc610a421785d911fa191427e91a9236e3cc48128a772381006e02780192dca0244151815706d61dbc14481450d4e061c0b583a9013a034400d83951b720b2c103809a8597034404e8db907521a9c366842112c207ac04dc09b1d1e3a4200dc091030e013c00c96e50546003c0ab8289086205143ae81c1037a1a9c1d4809d01a20e546dc801b049f0b4c04d401b903e24642d1802500360064b21924d2482093c165860d2a550b2e16890fc849f1ce44708b6a82d702440c3804f00320a8c0ab836b0ede10c40a2893f08121d743539663085210bc010807d0d9a25840f5816b1d4e101a0abc1bd038a06340c283590eea045619f88110e19013e048804f031610048e5404f849e0dac04881c1009e066c20a8091037a093c027811508021a9c20d411586d604540ab80fb0c86395a0abc11505962e2c0ab441b88365ce220ac4030666508c3b0993501ce1a4410142cb822a00940e9c2cb03f5013e12784010032074c2b081ad243e013c77a41d3849e10040e98415035a487c16344578c863daa0e9c0190122093c1b58401038a07040de86a7082a55bc0d6812306661d84c9a8f4b0a0e5234a11966318ae039c33981d300fa0ec435d8435113a08143f88ab522590ec61d886cc88631a441e0944c882b024420081871f090ec611784b083a71b9c22b81d309a21b3212cc1c50e5e0ac4b5385050eb20134716424f8802006404886a7099e06241a1818506b20d1c12c84150762530c12b8a71221240447e9909b1d5a12ec09680f5023a093c21843b1880211c40484259812252341d88347012210040e081bd0ce612ac238804b04b23d0c1014471830a3e121d8c3470122061420081c10d9a0ec47c244079efa101c15286551dbe0b4c789409b88e2026c1278df11db111c6723878b1cd1101e40f863e880302441bcc1c50a95042e16a90e28123024408591ca817f1b2c3668691303d0246048949302160952048c10b06e20d1c1b9801908a619c4007876f06f24ecca598591017e12d40488093a43e3c72048c1a50a02269442c809301210de6229810b06e20d1c1a180192dca0de490f8f1d1b7a003c09d4379834a14041bc89c70b7a216420b80918122249a1bcc00f2dca04ee4078f8c8217042c2d8810b06e2067c00c8561068e04ec22986712fb21b7c37285051ef64d4c66c42cb926a080a09dc10b06e2067c7c2410b803215842ab8371068e0d0c1b996e51f0e042c27389c109be04ec0cd83330eba1dbc37e81d73256080a09dc0190aae0dc47c3810b033e524c235410b803215841b8834708a61d74338813b0216066c9fb981f005200840ea86910cae101c47e410b8276114c1b88471033e00642b08557068e0d0c19a837308023c7463d80192dca1c14338831b02160de4365867b0d221b4438b878311ca200c17382ca880304ec229847106e2067c00c85610aae0dcc1fc83791e390fe67318eef0ad611fa1bcc76f06f210842a4437987da29ec338875d06f2311c25c8401022a01c439a80252e4e187a1bcc3ed0d76) (q (ReplayFast.packedGroup 6 0x2ac0e0801b01722d9c0bd94f10a02056493e95731eb902e600e81c503ca0234055969b2a02174c8cd8faf1e6240948989157238e00c466080cb04d6581410a87b723965b5c6cc91c0813b02340b5800f0133006c05c9156811b05ac0f2836b001e00740e281af00360064046850b002a324c63c856f10ea22040fa408d803a060405581c5011a1524a468ef4811b00740e280192dca05ac00781e506d60cc47c6818b0302158405581c1037a06bc00d808d0512589c04c809d0172076423b8fb5247e0fb493f95331da236bc2b888771132382c35841d98512279c1f4830481730b9c649409982d607941b5801d03160a24b1382610812071400c800f0662061c0c0856100360764b318079040a536c11081f7004601f41df8f7d24fe0e6404c8e0b1379026615297071dc9023600e80192dca05ac00781e506d60cc40c080ab011a0ea404e82e71231023600e8187003215840b5875d0382071400d96e52cc6508c010808d1f6a48fca6d8a7b29aa0fb4131408d82d607941b5801d2cc6023433c81870032026436f86e50ede1c44c018504813305ac0f2836b06620074b3185d900420064b72801b038a003c18d8561045e19e47c6818b0ba6061c0c0875d0156133c3b9842f12c207ac2d799b12482026c04c93f719e60a4422f8e931cca02e41ca81290fa20a84979409981323bba117cc93192e2db438b94b1178d07960b5801d037a071400c818506b2063409f833f1f420f84386416b803a05ac0dcc1c5324d06b67d5902302da45e20b5c01d031a061c0e28c2c827707ac30c822e8137026c89440ab828a007204cc4810465009e4078dbd23950076013801d14d6009c00e837308a6003c1b8834300360064b72813b013202acb9a8dbd1bb902aea80875d0b1e1dbc2a280ad2e3602ac03881a50042007c2ec84e32c8e0794cd886fc8133005464989b30132095209dc13b02a316446de858c8277003c00c96e502a25cd409d4151801e0064b728ddd1b7a04ea013c3710332067c00c8557003a114c00783471e3a009ca1d963f08d63d0c0fd40278032155cb728453001e0dc41a183470332007478e8ddd1b7a39347c6819f05be009ca6180fd022b3d64161903281fb15acbff901e803b114c1b8801d0032003c1a383432dca56ec90f8019034a047ca4987350a02216482d813a803b006408a84f706e206642b0845306e601bc00e875d068e0d0c74a81510ede33642cf80fd0df9045600c949306e2007490f8347145604540a8c01908a6524c00d85570ac202fc1b8819900de487c00783432dca0fe47c641158402080c03a88b2817f2d6c08c40b99cca1fe474940979df206e2049cfef0d5a3bb2048c73510b1009e16f8e631dde15ac7ef82d521e9007637286f30dda1bdcbbf401b803a006c05c817b06da0064b7280271db60dc415980490242335404880bf066219c490f812302c6025c049816b096210e41f3880e817f05ec90f89c481230acc04840b9804e006405f811505660ad405c81bd06ca1dd419f8d6d1f4102e608a82af056602fc013801d003600641b681ab2e5a4b14c5983312b76054405c81ad0946351205cc695001e19c43ae84eb09c20f842de84630776224c4a380b90c3e1c4437e41ad817e00640138115003a0abcc5986711f4238ec9d341518a02054418f4115803600741b580bf0ce20064222802706e206f408a8773001e0cc40e0937d0a9219c408a877302fa267c3018175076e06b42f583090a0105d6338875d0e6a1a440ba41ad876e0efc25585ea817f009c00e801b003202fc121804d09d613841f081ad05660abc15a8cd5141a09c4c1e836d03561a5422c84630666224c1cf8f690cde1c4a121c027003a00640d682af056a090c0e299812a3e38ec2a74243804e649a11ccf951d7605dc8b24233903e081e11c8b36835b02fc00c801d06e20dac12c8445037a204429b4155903e445c867826f1e1902fe013801d0036006428095bb02a206b40e280bf2cca15440aa836504ed055600c80271fe2006c00e95bb02a214040d681c5038205f405f96610aa2599419f84cf02aa0d0410394c31a4a26e4366987107be284cb0742078036009c00c8501003a56ec0a881ad038a02fc2a88f84817f006400e80270a02006cadd8151035a07040268673017e0acc5d28add09625a6c36a40bf804e006c00c801d0a0256ec0a881ad02fa267c33981c5009a05541a0854b040e02fc66c89350961081e211915082ab00740aa41ad809a0dc415798b3075e3352049c36d066226b2013c01b003a060400c802701263b6c2ab816b8a925f12049c0190036065c0c0801d02d613bc26f8edb06e2024cadd836d066253c4742875d336221f43b797c482d7006c0cb8193003200740c08edb06e20acc15a80932b7605ac5aa87f308120db419894f11d0a003c15785570d4e5b940a88a05078e618425592331f1a0b7c5fb85f11daa3c2c248882527f105ae339804d09ca05445d28add09621b52049c01d0036060400c85571db6009c4e240478e5e5a9c2824027ab76006a001c3c90005007600d8343008e0d1c00e80930ce2009a04cd37d2e6a58fc4074093a9e209f2023c343008e095c00d8357033245f2023c01b068605fc74f4027a9e2074a00ec01b0322066493e401b8032006c15982af056a00740239501004e024c1b281c5037a) (ReplayFast.packedGroup 6 0x14158874d027e04ea002c0050032000c042959f0aae002c00783630c8d002e00c8003010a027cacf872f000a002c0a58187031a0c4c17781c10dce1bec1188750813f021400280190aae000c170800f0666095c05e40858032155c001809f031a0d8c0bc808506260c54373864323ca04ea042c1790006027c00c836306ce06340c5814b000a158c179821f0512021417583a8813f001401bc1791e39001605880030032155c0ab8363291a00140a593950e1a0fac07183671022489cb3180232bde15842b189c1031a3d040d79501099e00dc8b590151e3245c453b9166800b000c0ab96630042355c071801906c606347a0836700fa008ca468409030e06bc0bc95010ac202c49ca86790dbe1b943bc85051b7a10bc04f80190ac2155c2b180371e3245947c5910d22ea427c00291708163000c0ab80190aae0d8c0bc813a800b459c13580cd016204d41eb820f000a1eea0abc157001e05aa0abc0190aae000c0b5832d02ae61b41a183311e81055e0b581790032155c2b1800302ae0484279819f09f661b417980a7045217641b78f8d1bba1d746de876f2b4e1bf20abd5010006068c1aa80190aae3a046de856302ae3e320bfd86d015905ae0bc816b003105e6acf800282ef08b4cee862282d7155c4f64169836606c4bda4093867e4794321809282c71a5c15587d282671cd413641238ef24794b3c833e823f3af483041158032047c78e4103ae6a4efcb8d40bf85ae436a055ca7b2b4d027e36686cb07c61a441df409d81ae5a2204bd9a706210246a11809102fe24540bc4093812205fc0b0957d06221bbc1a440918a02013420e405d8aae0242012c6e706250076b438098803722f456e87588007007400d80192dca133c012805d0ad20714049875d001e02fcadd80ab06ae5afc198972d2f8a49dc2a2876f0ee253c43018e852e5617c4cd880030a3e148c2c08cfb2db60e5404b81232c8e138c9a340979daa24743f992c5035662cc12289c30cca110423482051a2e30143cc973f0f96027c2b940038036024c007801d004a01740e280bf2b76006405583312d7e5f14a788e8533621514301876f0ee25cac1cd835724ee5cb43ae85692dca164448f81030246063c0b182bd00fa13f42e98d1d026617c4267800304c20aa467d9533078e07fc04e8ecf1f823af404b83770fb61f7c41787b70f520e9c05882c9059d027604e93c51925000e076813312321f9415b93c531fa08147678fc11d7a110400141038c065cb496281ab0a0209d422c83df075502fe00c80bf1e3a37742a2974e81fb3acc0b68fee817f487c1408090812701740e28569004a007400d8019012656ec05583572d7e5cb4be280bf0a42147c2918581066633ec76a830d061e057c0b0854f0812247407e818f2c8e272c2718f6932ea1c4c2d283ff020616d408a8fc107023af208ad06507024182081c5d3123a30144e4848f109a214c3f18097209e3d6446e8a6681fb2474b9687f3035662cc4e186651bae110410282231d2217c40ed80432e7e00ac1da8c04817f07141ab972d2b765b942c8891f01da02fc3b0830d061e35c40af81610a9e12642548417084e34c46878cfb0cae088c0ed86a50e6a0ee4ac040bf838a0d5c17240ab838a5afc04cc0ab0cd1024e02e81c5004a007404c83571ea2024a04cc05d038a009400c836d06860d1c04882570c15024690f81190706524c08f952f0122140202ec025003a006404c81bd03820d7c1b2805d017e003c3bb8549272a1b9c05c817b062502fe012992680bb02640a2801d06ca0d7c0e081bd004a006c00c96e5099e02fc0bd817d01fa003c05c939523ca47d4b5f82391c0e0bac13082a90b5221ec02e85012caa0c24081405d8032133c02e83af0207094c2f340fd8132051400e836501fa152c13b40fd803a5afc05fc01d01320d940a2813b244e05a205cc33f02063e8204ece0b20e5026600e80250036026404e8a6a81573c1474181771eb1027600d801d004a0264b5f82548133487c08c95bb050200b2049cf1d1a9e06a2012c0ab004a0cc400e836506ae003c00c85572dca3e3404c809303263b6ca7892771d0a02e404e842c8173045482740938eba006426780b91e3a09a43b793812a02366421785d903463eb4ad38e4d09fa03f40494099804a00741b28357003215842ab801b243e524c05f95bb00de373c0b5809920bd05ae550816710c9009605592270032155c00e802506da06040a2813f0dce0c4c0b4d38504ba4d9a012c0ab244e00741af8199004a182c9c28d031d6602360b48f48804b00642ab96e50156003c1a18f8d0332067c1a3801d06be158400d8119292602fc08b807526a200940fd816b011a41a20b5ce630ad605a480f40ab8032155c00e80ab06ca06040a2813b8a9606b2055c0190aae00742a5906f015602e4add8edb2f8902e66ee806f1d2902ae1ab81991cfd02761698f168133219416f8aa102ce0b4c7df408d82d2407200ec16b001e00740e2809d003207941b58015011a026204ec01d03ca023404e817b1ead027600c801b003a05ac0f2808d013a02e40558b6681730dac198800f0eba0704b4d88372a025234b3194231c1e55bc33c80210bb2492410180b91b7a125c9f7813b10f502e633c875d08da193427e876f0e221754960409d813a00740e2801902d607941b58331011a))))) (q (q (q (ReplayFast.packedGroup 6 0x36947048928826b38e409a80070dd61b8c3a9815707d618f432286c90b022bbc055d5c70155055e09a95b10c8a18f4365813f80062a3209ac1331076001a099ce39000e054437586e3026a0524acf8133027d054629082b0827f14bc1f78752826b001c09a800f267504d609a86eb0dc61d4c003813f0c8a167431e859f2bea089c36599a2827f04d4cd8413b86660d5c18c40ab83760e1c2ce80aa826b04cc2cf85a1000e0ac4c74874f2b8e000c0dd83870b3a5764acc92cf154904ce00381238aea38fa077c1151ad25cea003ce39001e001c2a540d988e6361c06c8d7a800f670400382f108ee000c375859d0c7a167c371875113fe177c686822d27b64d5c2568d2f1212390448188fb11f21c941d083f51115001e37186eb0eaa567c2b480ef000d047eace8df881df4c04322859d0c7a167c08f8d792d7e1b2c07793da823f1cdc2b48d91037633147184115808a00fc68d410383760f441e98e1c81fb57e47144007837638c41e980030e6e06ec7188e271a82001c68440f9b36628ba077d3ed078e000c39b8e311c3235041428d5e81c7184caf38d6302da34b2068c5690aae00e205fd1e50a9502f607280f9015902c6296836881574b3ccd98b02813f0194031993e813336446a0816502e235d4b5f8d08812b463c2b591948127107c8cc4091856612c2046ce8b05a602fa002c6430009017ea4680ad2e9e61b41b8405d9a1236440b38d7480ab03ac91f40378c1603f40468f58804f01dc012c07905e5006621484b6801710a4aca400583aa074a001c0050016000c00781b88007000c005836306ba0064012877700a90096001800b00320d741b18027004a37849e78276804b000c005825700320d8c8bc4019806e002c001835d038a0d8c0a5800500320bcca1d8055012615240bd80252729015600c80050016000c1b1835d06ce052c1798079043e0154acf8225004e5b944d183950471015631d82890306048a01bc379001500ae52081610055009e01380052395009e005800302960bcc03c948d2cf20064005800500060d8c1ae80270852000c005814b05e608b41b386cd000a3d74001800b06c60014699917c804f038c048817b1e81002e02f802700aa00dc02f8027000a000c02e95010206002a02fc003000a009c01b805f0a8a0254a498a6a812b003c0bf405f806e009c001805d801e0cb201bc019000a00dc1a980270a420ac408380370032009c290854a806f009c01b809500a900de04a80270006151c02e858100be567c2b4814f297a0bcc10282250a9e102401b818f1c222fec0b98e711daa0f6424a88510ffe0a9ccc58efd109d0256a80805f804e026402a809900be054c0018027029e006400282f3044a151c02e851f30da2beca5e825f2b3e16043668e11012a0dbc0d584ef26920a2418d84e3038605841878f69061a153c38981db07fe03fa04cc003000a017404c858f2e6a002a04cc027000601742c084ed0006009c00285472b3e06a4a5e834306aa1b3444194330c150176013832d0005009e0018005004e01749228a6a812b0d5404c405d8032009c00280951e3a487cc3b805c812b009c00c8005012a1cbc08a4095804e3c74013805f00325b940028003243e4f3c0a381a70a02242c00f82f306b60d1c11685bd05721b34407874280bf001400181a9034a0d541c94027800a0544a808019000a000c01380ab26fa5afcb8d973500be0314c3687370e5e3e1c1fe82db068635c416c836f299e025405884f50e8a027a058c0190006133c83797c7026202c2055c019000a5b9400181a900160d0c7c38005004e3e32005c1a906aa3a02002c0ab0032002c0028181000649142ab89c506620262055c005001605840af80190ec2064c0cc8181000649142ab84cf26fa5afcb8d9735018a61b4bd1836f0e6e1cbc15894cf25360ca404a80ab0e964904058d987238a41bc8df832f1a8502ae0028181330e00642ab809f9cba31e204ad1390d9a2fc4339874506fe10d2005c019001600140cc8181000649142ab800f06660dbc7c38f46801700642ab800b000600140c092452c7e4df404a80030032155c00292450302002c0a785372c7e4df41f383eb09ce137c0cc836f06665f143b787710616152204ac36101310216106886e8017002c199875d00060d8400c85630aae00140c08199032e13b40c992451f1a5f14055876f0ee2025419c8084812b53c414481332b11021600583330006001492280190ac6155c2b08181033213b404297c50ee21dbc0c98f8d01560d840b992770eba53c41708919012a1bb4bd9867b03fa1a942ed85df0e0a1c2c14540958032000c2b185570ac200140c08199032e13b49228085032653c46ab800b06c249dc1ca998b1e2e0cccbe287711f1a02ac0b985d330da1d742f884cf14565624352881f301e02541038b6d01de0914240829f02d2195c76a83c708a1021600c80050302064c2b185571f1a02ac00583330ce21a9c00185610332065c276836116a21d7492294f11aae17c419485d324ee5f140b9876f0a9205d4ac4885d103e0e54103998b010a5ecc0e88fc1104a3b5421086bb023e26041e493c2810b00642b18561040e00140c081990006491493b89190aae5f142a494f11aae065c27b88251daa108469280d08017000c002818109da491404c40058032155c00180852b3e) (ReplayFast.packedGroup 6 0x6cc8eb8a868367003c54781b3073a29ca0d9c4410e32170c34992df15622a14c528826836316542f7889a83571c248f9832b290906a606c8a9d0e362afa0cdc9d114b906561f7864132c5063e2ba802682ff6344a8640658c72292c19b8a5e804f0194013855d14aa1514b72855d0b22628c1ce978306960bfc04796b9172e2fd205ec4a31331009e013800302f202f408f417980062a4a013c065004e000c2a28793001e05e4198834305460dbc1b687752dde054c15982f3148618e4c8f8a2314c905e6032800307ee1c8c19882a32dde054c521868d0a7e4adc47486390f05009e00180650a8a02f453183f70f261c8c198834306de0db4114802730da0adc01e92db02a605e42c897f331f905e62ad853f01a24a9205ec00f00c9007600e803680cb00042bb80bd14aa000405e8065314615dca0e856931b20d2cb728559007205fc07096b92fa2007c0bc812482ff15a401c857705fe06ac0bcc07700ea050431088d5151d023e04796b880cb628c2bb941d13a626dc1a886631cc263cc186830f2c924b5c0b086df0dda5ae417f807700ea5e0c1e18621040210842e3978500ca07b40ed417586b60d84188417389160dca05ec0031522000c000854f093212b45498a73331a2a32003c0070179022e003808a82e3001c22640e7800e039a0b5c00708b905a6003950282af001c534413b800e2f0a09ac007050d04ce0039342824f001c13d4115800e195a000c1150001048e549811f81f22a3a000c0010b222a4c2ad855714e6635c5424001800204562ae859082070ddc1d340018002164207fcc931572506454b40fd8c86192c36340018ad2155c000402baafa00aa07cc2e914a103de33e981a81df165c2f488b881c71c0454740d98e2e6422068c67f0d1629f205fc68d032902ae1cb86cc800b631c00240a182ce52da02ec07700b9005e2928016813f1a7411d4099807e11e2044c65f0d5101be09c893880cb03fc0d44061867a0a5a02fc0c90f91017603c8a4c80b719ac3d14017867e1792003ce39000e1bac37b864f0df2005c032805b00ba160ca6f995b0302158c0c68319000623da02dc01700c20194003805b0a6e017600b8e41000e027c026804b0092167c7188d5f2b32276c70c405b800e005c04f804d0096012437586f70b3e016ccad805d0b023564627405d802e016c37b86eb32b6018403280070a66164202dc577000e005c04f857500ca224c02d95b1009a012cafa80a080b73904003809f009a01242ce859f13be27e450389a92c05005e71f808900ba005c0378dbd2bea05a202cc0ed00b1005e02e836500ba016c003800300de005c1b080891bb657d400381bb070e1674ade92cf155101661f58d2a802f01bc04480590f4a017407795f5000606ec01a805f06c20acc157819b258602644fe81270286005c97a8b228133001cade8a8e8113001c001810300df18f4371808923ca01ba044c05d000e3434cea805b00060d94ad38a8680df016c2a5405d8c8a18f403786c900b901be00380030c8a167431e859f0c321b2c6de86450c7a001c2cf859d0c321b2cccd822701f1016e02d85771c7d017e00380992ba5016e091805a80bb001cc0580070b3a167c70580e280b718f4371805b00ba03648f2405d80b6017c044959f2b76487c05f8cdb000e046403b99d100ba01ba044c05b0c7a1b8c8f2859100be15143758645011206643c680f7015657d4198836101a2065c5128a43067a34d2055c63d000e19142ce80aa811303f431e86e323ca16442b486eb0c8a167c2d08cef011257d408f833106c20d5c70a878d1a6a156c2ab83c5033a11cc00381bb006a0e1c5128919130a045468f82ed1bbd047e31e86e323ca33bc04495f50dd6191437b86f90de233e46b4836106ae01bc3c68d351a9a18e407b405f8a8a5d3c05f863d0dc64794003835500bd02ae2cf86cb017e1864055405babc2016a06cc36306ca02fa037c0070c8a18f43638133156e0a0a02dc0d900de016a081c6450c7a243a044c0070c8a167431e859f0d961864ad88a8c80b7016cb5f8089017d038e003859d0b3e573a044c089000e61b4053405b80b6193c37c80e3062e001c322859d0c7a168c08194ad2bf6243c003936900ee08ac00382f28207001c322859d0c7a167c3658619023e56c4190405b80b6036653c854e80b7001c322864f00b6567c05f8d4f01ca5b0466d807700ea224c0298357052502fe00386450b3a18f42cf86cb0c325bf202dc5910ad2001c37586450b3a18f42cf854f00b65afc0cc8d790d961e3430c95b10ab602fa02dc64f0df204ec20480fd020615a400381bb070e19142ce863d0b3e1b2c30c95b1192656f4ae395d903d2016c02189f71b6a370202dc0070b3e1674322863d0d961864ad880d9037600d402d8853092a389a05fc557000e167c2ce86190b4200041e28ab72c062a5a003ce39000e04d4371863d017d001e0e28006826b1bac3718157026a1d4a0abc15707de38e40a88007029a1e7a0abcdf3000d04d61b18006826704cc10c820d1b6104ce6f5820b1b8102860dd83870b3a167c96780a0800f001ca498133026a57d40ab4169837616746fd8e431a12169c6d541579bf635041628daa826b04cc1b98133000e1d3c09a95c702d104d60998373026a055c21480070e9e02aa0b4c1bb070e16746fb8dd11c6a)) (q (ReplayFast.packedGroup 6 0x2e089802f007e002c214912e801701d478685d3001604dc017803f02a600ec1028071046244a40558109099e0274053912f1c92007c21780632c260282055d129046215ac898912b09ca206a050c85f2256446c28b409d899e03246e2822080eb54040174063885210bc894809d223d00be01f840902a6002c750802f208a0c0409b96bb11dd00be0558ea1010200bc01f8409001608142e98f0d018e018c822823b1f9a04b403a87a90f660b4c051911702de02d203ac23b1f9a01d40388079014244a41ec824522650286050911f084244ba050c24f0405018e78685d31d4200fc204803b0016081403a8071046204dc05095c90746110423e912902b219cc49a9255223e0f541e99133225625ec898403f8076002c0388079046206447868063007e12e422a9130807f411409b8153040a01c489481c7015a41147508301007d08867e684f92261071e1e89661223d064600582e10322411411d81891ef9064601d8231138e44a4a448ea1040a44c40ce8fcd038e5a02089d04500c7018c005403b801600ec822806384763f341698253222d00ee0699123008a002c102813702263a84814802f019e00ec6699128807701e4031807100ea081400591230076034c80281131d4240a40c88f0d04625abc8984191819e00bc09b8231044244a425c8191088259ec8994221879600fa0c8c045046212e426084411ade52943dd87a913f60f2489597cf223d044e01d80710159034e06991310332173c00540d38476002c1708191270e411201dc03b225d02d61ac910c8077448c022800b040a00ec750802f016a411411d8fcd025a088489480d307961e6408987b7200a589478682d30312445a110c00b016a411411d8fcd025a00ec750802f2246108488f8113200a03d411080c701563c32110c3c9008a081411892f30fa2586c08e912b099e206a089c181226102d601d8ea1005e102489180450016081403a8137019e08848948421223e0f241d1900502263de405a82648443448c02283cb074653dc80287b70442594c116c2591e19088612c8a0a80771024891800b085210bc894911f0442411409b80d700750886891800b04763f34096803b01563cda0e6ca0b0157062c898403b840a25e2005c07500e201e48828afb044a08b4867908f2266073412a9045007602ac00591290442448c1178409225e10bc88f8e5b06ee0e2c41588230fd220bca7d962304c2110406d8a0a845f44a411680ab044a423c038807900ea2bec867820500e252e4802825701ae00cc02187990f6e58941174221a20a08b401d80ab044a423c019807100f201d457d90cf00860954822800b2252035c102822100064bd2110c12b027204c47e6912b2c963de2005c03b00f208c4110800b225d0886882803b084a01e41188255208a0884a74912e84431104112822d1cb6447c055908f006601c403c807515f6433c0219133040a08c4353893f297208e4a4490051e1a52943dd882110661ea4b1185fb025604e489187371f9a2b2c89540aba26608c41ec83d5079e44a488f912309a2566c1bd80aa8077441412a9045044a423c019807100f201d457d90cf008608b48998ea10076097c898819f033206847e690051e1a09a41ec83db07aa0f3c894912b223e448c272822084d3033c102807100f208c43cc968107461edc89484092ca6110425c425fa08a095e095813104be3f3201dc255208a3a84112908f006601c403c807515f6433c0e6822d040a445c01d8f0d04ae3f34131c19d2261097e90f8f7884bb401412cc1972261095e88b807100f201d457d81f385ae433a01dc0cf219e010c899807f04de58a43dd87e703e60b5c2e185c51f9a00ec89581393111095611d8fcd00e201e403a8afb219e0b5c91c4253831a44c2127c23b1f9a01d403c80eb048b205416a90ce84870894ac9870f05e508ee0c391308473033c064822f1d4108c68978231225615d48984231846244bc2858026846701e410283bd06ea2b12118d1310af244ba117d4891e19088622a9402841f178c51f420387aa44ca0e3c3d707960f448959123223e119c2729402837f540478640bd8d8a164a024c5210e5e01244b686e51c0a1d6405e86cd096612d449940bd817a1484024875904521cbc4b686e51c0a0bc40138d2f040502f629080490eb20d9c29080490d9a15fc0e340498aae012430a86170c0214840df80bd0b221d6c69740498a42155c02441c78092071a106c0031201081eb548ced0001080e3ac83670b25026617c815c807f01fc01f80cf005e02646f441ed84d6017a0cdc257033507ae013858c8093012486841e99b421c3c2df8e7d2f2907962b1810883b70cc4bfd41d9adca04220e9c003150d0746013858a83870cf439197d6837706ec52841b9863a60020d9cd2f19aa1b2a077c00f000a06a4009895f273e2a145318a89098a348c433938c80272944007800505ea048a002c013151628bc0dc80ef1486001400781b319260a6418e899483672a3418e8c2281df1c9c9d18a8527461314c518005001e2a345478a87156203ba002c1b30ce21a4c3ae81b915161cc4a0e931b24520cd40e187110376177c4838db72d26263c15a835707be00143bc84510229070e0d981b915164c6c19a8731245219c434987750bfa0d5c36485df03772a24bfc8a2e837350bc52841b38d26) (q (ReplayFast.packedGroup 6 0x2b14a808997135e10cc4df41f5914214ec12384c912562b120b0c1d30cb606ec24383f7009620f444c84132a4e17bc6044153a73e000c54440ef8686071498180270006047c077406180061e4c1988a8d0eea1b9ca0d8a430d1a0a8c0308153302a2a12030c79306621dd4373941b14861a340078a8f31a6239499989e306860a8c6f0926f02c230740308a8a83e7104402541178aae07aa03bd21f2926046408b850500ee4f720edc683090e02242b68571053a0a6c28a851325e906ee0018a6283730714b72840f004d06ce22b81c7332d058e2ae81ea823f14842858a8f023e2a4c2aa952d151a0014548941d26e62a2a08fc521151e1c5c285811f02c62a443808a2f03721cec2ef81b3151a19fc0f941b9918e1e748f941b38a46147c05a816315221b3425184ad14e64acc5314163945e142c2908a8f023e148c28f81b9148607d454686970ce261f40d981630bbe183c0ed81ba83eb54f4bfb8a89273e29420dcc11f0a422a3c291851f0e2e142c0dc8a5112be4e7c5318a8905ce19b4a9e81e113362a343a08a8b016a19c42ef935283e71c1438b982c823f148454787170a46147c285811f0c7204ac92e8a732fd652740fa41e3856a06420efc1430331073685e94c321f1072e106820682c708340b141b3841a06ca015c20d0055016610680588123083404841c7841a1fea0dfc20d080906d61068270834b083464841a3841a12c20d0c20d1c59066610689fc832308346b7416f841a0e420b3c20d1a5d05661068d2a827b083468e412d841a132a095c20d19f5044e1068cf08207083467640f5841a229a069c20d19ad02d61068cd48167083465440af841a315a03dc20d00f502b610689328157508ca7940a79d921ee4797401d803a041a052c57d0b06472a050c67f1dc502760958a3281373f2c87884d321e902568e39957236d021e87182d5226d01fe340945880eb1ef4b0240638d020fd423d844a80af372ca728750809b15e40c7404b90d2239c6a5853a8067085410c86b2805f025482f4021871a0442005c5cd08ca5392004c0211e1a09740108f0d009a44a4004904500963a84067802f1642002c89580331f9a04ac11880f502ce23bc20489c722461d5cb0d404d809600bc590800b225600cc7e680211e1a0024822804d200a25d40f184cf09a644c4b039122809b0084116402f80423c3401780870fba002c8958009208a00cc7e6812b225e57ac89480d72d0900be3ee8009208a00847868ea1019e00bc12c8300805f002482280331f223f32005c009208a002c89480331f9a04ac02687dd01ae00ba026d4930f8a00847868009208a44c40cb900529de3de2025c021037d002e0198fcd00423c340058675029e441405280211e1a068489840338042098c7864021804240140198009208a55d47bc80030192012c267913103263d9c7e6404b806644bc11889d8807f1d5c3fc40338066133c01090052262064c7e68199001241148958139000603240da87db1efa1f2c92287f91ef100ce010900500124114897803322525a1c750807f225604e4001813d004240148988199222e000c057800b046211042b38d6514864c6c1378201219d00ce00490452256000c06482310ad60f5c03784cf02110086004802102a602bc0d28033046200fc02584410696159a025c009208a00847e680030256306201fc003001200847e69045025603242678f7480430084019c03302a602bc004921f034500ce0a98009208a03247bc8e4b006600ee3e287dd16d100ce7bc800929de4112017c003036900860cf9130801308ec7e69131031a445c00481f2801b000c52140098012133c11d8fcd2262060480280f5031a062c78680410016012c006802f0052072c04f81cf03be423c1e280332246134c895802110f500be025800b10f60034130800904763f348988181200a062c786818d0082002c1e3802f2256134c89183df07c60f748949133223e3cdc01a96050f765b14b659105042607f48478d01051d00be898818b001606048028f0d07d60f9c1f09129223e448c1bb96730749008604183eb07ce44a488f962506ee1e52006c00d22560534025913103163c340c09005001608042e181c110f635b41f583e7224644a488f8377074900368988181200a062c786808304763f340c69117001600343eb82d3220a07ec01081c106c64434053802f0131003600484cf04763f342699123001a44cc898818b001600fc1ef91291e6e00ea01fc04b10f500361f1843f0ba2015a004d131030240140c58f0d010608ec7e680f5031a445c004912b08921f443de800d22523cdcb1296292c0a02cc89190cf04c211047bd91310302401411d8fcd01ea002489584490fa21ef40c58f0d001a44a479b818d222e020cb1490cf2c0a0984899803bac32530c847400d84763f348988181200a03d4004912b08921f4441a818b1e1a020c020800b00760f1c1f683e507be447c891803506ee040c00685c30b8a072c0ff403ba26203ac11d8fcd031a445c00581bd0075002611d8fcd226206040c691170316002c0a6803f001203ac01d4009a26206040c5803f00160024026887a801344c40c591291e6e08ec7e68181031a445c78682311bb2448c04d81cd079600247bc82d3124a441201fc3eb07ce0f8404d403b983e07ca017c16f1d41002e00580d32009) (ReplayFast.packedGroup 6 0x62c0c68f1922ca020c051833702b9028e0669604810f060403c917100323f540278f8b01e204a482b80d7000600ea040c0032bed01e61f5807920ae053429b808701b6459203cc079007a016480a80191faa45e46de8eb10102013c7c581290176133c90c852d24a2028c20485512a9e3962043c3eb01d602b400c8e06807b40540278f8b007a06b203cc0bf07d603ac0a6807b00323f54027808700f24d9a05fc0bf099e00647ea804f1f1603c4094811d0f961f6c82b80f533223ac207ad68722f102fe1f58edd00323f5402780be807700ec08840db831a45f2067d17f2486438a042c18b22f9013e0a2917d009e01348bc404f810a4054027949322ea45f482b80191faa45e454393511b7a3ac405d84cf09a645ac22a83df2e860ef205dcf390f9a2c8447784090a9102168be92451015013eadd804e80df264c2a5405181ae01448b84059819e03d47584051819e03240288eb11e321264a4440519bfa035406780c9221a3ac478c948901b610642158126803300648be403d9b7a3a7201bc58322f100660c39057006e0064037805122ea4d4402c8193033e40548b2819d02723c6404181ed221a08a4076803d00be098413796cd21c501660cf836c80a306740c9901520ae00dc78c8083010a45ac05d8f8b026201440cf916503da443402c917108863062028c08522d6064c80a8f19028600dc028819f22c902160a1806f0ad200641f0852e80df006482b815b006e02148b58193202a01bc0ce8f19021e04c4085410f836e1f6c3db94a508823a8a042c085226e01bc0c9901501763e2c82b81310062050c022815b006e06dc9b387db0fbe1edc2dc95cb22fe45c41f782270796589403d8e5f1e32037c886408580de064c80a80bb1f16415c0988031028600640ad8037036e1f6c3f087b72b96599c8b8917f2c4a243404282171e320814871910d0cca09fcb6640bb8032561a028c08320ae44dc09b8c1900be07b4221826f221a45c402890e280df00dc0be4063a26e084405d909e8033006490f8f8b0062415c0ad8121021d006603184e922ea13e48b583cd20ae04e4267815b006e37f40c9819f033a15842ab901522ca3c64037917901064d44214801903da05ac88640638282487c7c584e922ea13e48b583cd008a415c09c84cf02b600dc0c9819f033a40548b28f1911da01bc07981ed26a24434031813d22ce45fc0108d3f0bea14620bed179004e2a1a0adc0c9033a3c62087d13709d245d427c916b079a011482b8139099e00dc0378e5f26a2443409e92f5043245fa01bd21f032600da085d5871f1503d606b80c922f245c4af68f18817f44dc9b39627021502ee89b820b0432438c171917e80f3087c871807901ea0024038835d015a000c8b2826714860a240be818b2a024b6c9d489a3041d021e112821b010d02de2d995ae81130decb1594f52ae617440ea844f0229018e11483e501da00f2028c21d03310056b7281b880030004549801514e64acc548404b838a07aa000c0150812153c0ff800112922a3a000c01514e600045488701189a4e9454580b711b10056002800f14e6000400a8abf07ea1a0402581f31551012e51d859507ea1a04019804b3042296a00ac01514e6000420486a700c601440fa804d238101463bd803314a202ec51a805080c7005453983f50d02000420486a7096e2a1c044841110d221dc47399691226245c3c98a5f25f614fc2b685710db6056c28a8063046e0bec17e8a43068e4572031c3f50d02197c0ed91d900be018a044ca8714e62a24ad98a931aee22a200ac00108121a9c00a876f011212dc8df4089800a00543888a7307ea1a0432f808906622944174820681770fd4340865f036208d45174089802a1c440078a7307ea1a0418d83310405005600a800f14e6001418d8681157e0cc452d98411475005600084090d4e02fc25b8a871c4a001405d8015237a14541988a8714e60fd434080010cbe07f440b886910ee239c2b8996914be28fc29f82352a4a056c04491d903da018e4218062817f000405f8771009a1a9c20491c11e02574401340bf8636003c53983f50d020004002833103fe4fbc10180511452043c52b405187ea1a0432f8207017e01445214207947e2ab411a85950f5a2542028c347038a0ba451f80511559080e52d8a3b155208d4bf0880d100a0a5414c88ff14860b84c4341ff88121a9c25b8001237d07f61fa86810cbe20f442388991142104c83a824900fd07d625b8f0101ed0006000847b03ea47cc516400188f6000453a88d125b24e3a000c47b00022a0c0fa876308121efc23b81fd0aaa16220fec409023e1efa000c1f508f6000453f8701274a11ec0008d3d14fd000623d81f51ad629d43b184090f7e11dc29081c5000107d623d8a8103ea003c53f41f588f62a040fa877d0e6e00cc52741f588f6001454141e1800e116c00c41dd83ba19ac51f41dd8a1e1c043b288d70e36154a0dcc40f0371043e38285ef03c2043a0dcc55d038a06e42c641619bc200aa0a9c1dd1536003c54c803314a503de2c2802681df01fc54140618ac25c7a019c0ef0f26003c0e9806102a6058433c803300062a3a019c4090cb6165433f871731a61c0c2f7990b12ae239c47194ab0a1e145428983871a164c3c44c92a9006616ac35895b31b4611dc246883101ee07d41f983fb0872)))) (q (q (ReplayFast.packedGroup 6 0x60c0c2818702f6015404f8363037a021490f80a30012000c0e081f7093a012432c94231162022a051c0032986028c5214085a75253b4aa280848147028c135827281473c3c76982c31de5027e0c281870146027c0518055030a05ec0c38005038202dc0fd821f00a102dea618f43326a1eaa04fd4ed2862014202ec49d0ca60172045cd8d147d0176795869d013e1cd41d9808b00ba04b427f40a3830a01440c1817b000a06f48008289043e010c00782f2810b33dc0924055830a0152038c6cf1dfe099c784403180e200141b1835d006219c40d9920d01f100c63be873700e2052c0028363244e0d7400482e105e661b40bb8225010a25a4018896b14710216913800b0e2e046454485ef12fa0b147d84071838a001454381af06c60d74004800b014601c410282250e0a066c042803126f217c44798a3d0e2e477c2b785710e3e144c28a928681471cdc0a582f2812b0a240aa8a42811b085c10490fc811708fc09d8135051d0226cd09091058a44d2042d245279e03ec189408183ce073c12192372b0a503a03cc673087101de01385928097296c1928abc808b1484025404386660082015d8db005500f6022804321e100de37389648057001415a82b3005600f47c3803680e707e46ae404f86a2013a035c04d0a95018e2ae81e480bb01cc02e40598b0203da028c36b000a0db2024c34d0479006e0da801a807703940ab4037806e0014015836d068600ec01bc049006e0acc007835700a2077c6d4814303c6049407e81011cad01461ab802b012601441ab802b055e530c0018a4315260cf4125405186ae012415a82b3005600dc1579587029235b46e1923301250126002802b0eb21b14cc382b5056600f401b8108807b040c01380bd0eb100ae15a80ad0c2a00f407e864105e20d6c1b0804906220c5437386ef0df604140d28f5b005501261b0803a807b0bc41b080370566003c00281670332068c2a88368806f0acc15a800f0e5e06d401b836106b602b41788615034a5a44373803d07be002c0cd8a49062500f639782b5056606d401b82f1034a1b9c056861506b60d84024800f000a03f4188800303364d44543403785660ad40da8759032200dcadd891e806f001415982b5036a1d6436281910d7a5a8cb53872f0092124c0078037007a158403b891e807b203c1a9854b058e2a1a01dc00f004100160a28004800f023432a400580760d941b3835f000e00f4028808d02f600140b68ffd05a2403a002c35f06ce00f4028808d02f60d940038005009e4b6c31c80331ab9013ea15818128f100161b2803d000e0014027405186ca001c001835f318e01441888005009e00f2028c365007a00ec00180e9037a343c1e398c7043a001c0e2835f0dde075c23a8a470b8601740288de100560c541ba83ad02f606048db80951a763f92028c6e7033601448fa4005800a066a02ac187233500f601d8365000e0d9c1af82c1228500ee01e803b06ce0b447c1403d807a3dc2028c54b000a00cc027c92d152500f6b138365000e0d9c7c182bf1ec900ee1af8f94806f508c0734031ad363d02010c19b001500766998a5880331cbc0a887548017002c003805920ad001e0058dfd010a3c6406680c7019645c4758910d22fa15fc8bc80070d7e0782005c0191faa013c7c580f1025200ec01b917500323f5401084d322d6133c00e917122fa0f5c0278f8b025200c40208dfd0f8e4bcc01e91370586082c10a8219213e438c886917f039e174421f800b016e2b3413c8114807b00647ea8041009e3e2c0188129006e45d400e917107ae1f1c979802109a645ac267805126a20d9c00482170412033a010c03722ea00647ea804f1f1603c401e80210f8500f600c8fd5009e3e2c09480f10077000c08840218f96112200ed17d00323f540278f8b01e204a40109057003a00ea010c0510ad201ac010916b07be00dc8ba80191faa013c7c58129008237f407580550972102401e84cf0a1a500c1de96d108c2459c1ba869104662b1403d814b226e08649b3808b22fd00f600c8fd5009e3e2c56981810079008603580510ad200dc8ba80191faa013c7c580f1025201041e684d301020224075806322ce000c01b917500323f5426983cd009e3e2c07881290a3253fc01084090bea60ac8bf406b80d63c6401b917500323f540278f8b0882028c03c8d9b22d5028e01b9175079a45ac03cc45522f901ae035917c80c70f94031406b80a200dc035916b014601e2031c20500c6052c03d40a3806e45d400c8fd509a6062c044c04f1f1600647ea801d15a501ae028804f1f1600647ea806b15a601ac2338569006e45d400c8fd5009e3e2c0788129099e581c8b381110f8e20a403c80e107be216c25c837508120e22035c03700d601e60c5935080d7065c01e4051809e01e402884cf22fa0224035804d035a5a6c13b4089809e041c0c7806a80f3014401b917500323f540278f8b01e201e44484087842e002203cc03722ea013c1eb83d307b60f348b8916722fe45ac00e81c7226e00647ea8dfd05aa02248714051a2f201442058a8680a305f401bc0191faa013c7c580f100f215a401b905700a2582403c8037009e041c026917c806f00dc03cd17d010e01e48b8804f1f164054051905701ae2b92051c07922e2000c80a80191faa013c7c580f1025204443e187b70faa) (q (ReplayFast.packedGroup 6 0x539401487592e6e0554002806b330d01a600a81d880cf1cacc7a800c80bf4ef48c5405b870a530201fc33b0d1a178c02d80ce807701c401682af0006290c34687230f02238c3ce805f017100b601680030076025401d80670102000c01f808303a60c6c380993b11b222640168069052a03ba041c003005a2afa01fc0d70ac2019c01d8003005a00fc54e4081800600b455d403b80ce000c01d809901ae324c04085610e2e000c18d8a3901a214c2040c003019900ee06b8067000600b414a831b0cfe2a1c04180130352032c3b087810142239c47184770902121c685879d2a3a02fc04380a3013e02f44a8869b0102006401d8ee0810719fc2b080b90cba5a649588a7e80cf01c4041867f0636019c32e929280ff006437a406781ae0d841ab829500062a1c948872311ce239444c8855019601fc6d180a30bbe15843ac81530032142c033408380e20d8414a831b0106000c51c870900be19ac39188d92aaa1fbc318868521ba322c4e68aa68107000c04c4071805a05e2034c65d0cc20222033cb2709b100b601680538066004a016d6e506c2019c91887e5005a01a41158357263618743878053073a5304b7f80c700fa1cac918875f246605a40494067adca0e7400280130042074c963801900cd01a62978758806f000c77880a5010602a401b80193312004c1a1800500d25c840c58a4300e20022054c0a51355020e0e2814d010603ac1f5807b05de020c1f596768107003c296835d038202b41b1801307ce0584011808300fa02a420681ba8107008c00c9694809f0d8c027801280ab020c02a40bb817206ec5398a931ace2a3a00dc01b330d02de15a8695000a156c0e8819502b20142043c099010e02fa01fc03f150d023e08f8116810f02dc2f487050cfe0b9c3854069838a035a003cb090006001c14c8a42809718e455f4007800e012c35399470011001e18d8003000e198455f8a43017e1c8c33f88cc8097000c028800b0686012a003c00d0696001c1ce8c7b2dca010c034800314fd01a614c866100fe65b4455404380062a6201cc351002900ce0109558803f4aa43ce9268802b628c003c569136215743c7800700724b5c98d8559002a07140f5801f0b02372c5218aaf03e229f4cba832321f5007e0f5858f003e2e9c17f401f811e5ae40d3801f2c8d00861a28007808600ccc5180330ab21cc439587330aba00840e28da92fa261b400340439cc200ce01981d2800f001c0b940338066000c02140678fca00b429a94c1330d010e38480430e2a01a402fd1f3145d001e919800680671cac3988043073a000c05f80b701461c14019404980062a5a021c0430e621cac39986ef0092017c58a8b1116261c0432e85e90b922b241a7831b0b961d9a02fc0030e561ccc54c87310e662a54021804900be1ccc5218067152d017e38087330dde0d3c18d93b9152e235c17397d480931bbcab5804928ee065c1a0404980061ccc518872b0006010c39887330e2a2a645218a9503e2005e17391f30356235c569801680871ccc00180ba808300ac1a380c10cce1804573403582a200d48e2403f812a077455f4035808615a40078003330e472c2b0812f0082046c267906f006a53e400480d51b2e00fc3ed8fab0f96380cadd9022806b1cbc3ac8751239a252c8e983db07be469c0568035018a03b404392f480873f8c021800f0392074a021c049238a15a40909987239641bc0c9819f0ac2067427c8139204646642e98f2f236a020c1e6800320de07b400494f9239a010c02f826104de530487c83e52986111c064805f25ea098413782130399010e837800303da017c004826104de0acca7c80910d8643e4c5682008027004c021404b8026012a06bc013324d033e009873c819b004c07f4073802601ca065c0131ae5031e0098eae817f004c55e40bd802628f205dc013153502e60098a90816f004c55940a380262a0204fc01314dd02660098ab8812b004c560408b8026328a044c013166502160098cde8103004c555407d80261532035c01300d501d6009854e80df02247a2405d8b1a06642c7405581e64d84088404784465312019c4c50e36165ca00891a80032a3400081ba806333d403b40258cba1d9446d87a111b22264240807f2e2a63742b8821707b61444c494021838a058a00dc5690033152c009c0030066004a00bd33305b9003e00c801700a206340078049038a06f40e0801b004202e40374021817247d200dc019002e01441a18020802f000c00d835d001e0064005800500125b9402481bd0382025400b8afb049a00940c080312cc601f4b1390ab1f8a3bdc7fb809904d6032c03a87d68063589c9bc40258012094404a88371ca24de475d826b039e290c02e95888037003c00c96e5037a00940c581c1000606f403d822506ba012400288371346005e51f80311475003e00c80490382003c0c4818b00a2005c056400f801e00640058049038a06f40e0805506ba063400d854b1f0a086c02340558032002c0e28005037a070402882ef000606d404a80811f0e011e85e81451805006602481c506c60154007815100321d64023870f0a9606846538f8480ab07141ac8363009201546164071a33209ac797405580060d64c228331024501260c18185000a01241448055030e01c40064049830e027c1b1921f009248dc4da4049800a) (ReplayFast.packedGroup 5 0x72c3da402f8036608a015c00300a600ac002802f007600dc03e80b12396158405d40378006006c029802f00760abc002803706da0244005814700e6004cabe8e85007b18e4c274037800600ac00d8053005e00ec1578a43006e00f40248121016a269c0b08a51007e2a4a024c037007a0184339802f00760abc15a801b000a5f44027843b29e6004c0698096807b00bc00c4037805e00ec029802b000a0064058402f803600140098761009200bc01b951f016e156c03a81a7061e04ca017c049007a000c002808f00260acc00d8143172e02d49c083e707de03f4320807900ea00bc18c82bb024900de001801b00a600140478013009200f4a4982af00560acc15a97d1009a1ed4027804b006e092cb13809280971e6c025404f803600142ee404b8ce610dc21d81bf1c3e26841be864102be529c0b794cb04020902024c03d055e0acc00d8005094615ec0ef98b2807b000c002808f0036014c157802b00ee009c2569199006f012c3828639012a01cc0dd93bb18e500be0a1819300b900a6028801b8686004a008d371113e004400d840f0091006e9b8889f002201243958011113e63d400d800900066174521401b8e56004444f98f526e2005401d80050016014417782b701da005400d808b06562c3a00dc019330d0046014801b00d2019c44f872b31ea515498d8a03002207c487a90ef0a22134c19b8fcb2b0e064c0c3819d1ee23ff481e8f0302ca0152008c0290e5663d498d8a03006e006c0348067113e5154027803d00521cacc7a931b140600dc00d806900ce227c3c6869f0c9651543af96d12c2e043446794e500ae05540f4875900221b9c00281750bc200bc19b8bb4809f12040f8825a806f00a439598f52636280c00d80670f1a1a7c9b88037007a0e84618403d83e243c201bc0290e5663d498d8a0300d2019c44f878d0d3e192ca2a93712da2585ca72805702aa1d64373800502ea00bc19b8bc68053005444f803700521cac98d98f505de08043a7878d0d3e372c03f801a8053014401d83708037227c00d872b0f1a1a7c98d9371081e31540428067125e2c9200dc02900ce227c39598f528aa4c6c3af803d00360024501815503160dc43a5804f02e2099c02f404f8e9605c4501809a80371cac034878d0d3e0054a7c8005003500f63ac872b0ea200a498d89bb00d2019c3c698f528aa4dc417882ef140600f4035800902aa0234027807b01ba0384017826721ea43cc2b5903c809f364c3ac83c70006013c0ce8611059a0274978406b8dce1a7c325931b002a05d45e287e5000a530419b802e805301a4033889f0e561e3434f98f528aa4c6cb689617078a))) (q (ReplayFast.packedGroup 4 0x635380008013010409f4007805604fa002c03300030084914800d000a00841a29621007200841a2878f000604fc3318063000e00240168000800f098414c800711e628c405e88f1145a1c1401240158aae0112008d441003e234447192d923f5002e000836e800b0d1400840018036002c00a80190036004c6f081612afa00ac005839d002a0004057800501da536c02d86fb064d001600d80132afa378400081610046002c00a81d9000a05bc00e838f005e009c0558311008e01bc0ac9986804f006c072995129c6230200ed8bb2d290006005839d00560002005c02b003600140148229004e023c00580310032466400e802f279a3eaca0482c5217900760058a51003a2a4c17c82f7117d00c60028027011e0064521802700364664032801b23320014abe81611ba6008c87c826f1e5e037c7cd80c2804f00a4009802700363784abe82290056001401880b106d2472c1788edd243206646b685670fca02cc18340318036004c0148027005e55f40188d57006e00f40bc403785e208a400d8005055a4f34095811302061b9c37783ed0ea100c600d801302c2008c9c080290452009c01580052da6156c018994904c240040cb82f30f6a01dcbc18409014d00c600280ed0061009e0028019004e053c02c818f00ea006c11482ff01be) (q (ReplayFast.packedGroup 2 0x2638480052aae00040058709000a1c8c518866b065634e40e18a750012290a005c01300160cac517400b800a002c391870924f6478429c83430002001c2678509002219ec3468a4300da49740f78a2d002e29fa002c013000a05e2005c00f068600545438019006a002a000c01300022a4c391817f0171) (ReplayFast.packedGroup 1 0xc05c800b001a28c4195800b002600240068a310cd6010c3808001000e001406c8d3914ea4974bf88a42801b002400280e32aad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35776 : (runProg 6 (evenMask 217) (s35776,get4 s35776 0) p35776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  intro h26 h27 h42 h45 h46 h47 h64 h78 h79 h86 h90 h91 h96 h106 h109 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s35776 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R Z7339 u46 46),(R u1 Z4 1)⟩,⟨(R Z968 u91 91),Z4690,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1907 117),(R (R Z5663 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2697,(R Z6589 u47 47),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z180 1),Z3778,(R (R Z7500 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1163,(R Z4857 u78 78),Z1163,Z1163⟩,⟨Z2038,(R (R Z5774 u42 42) u106 106),Z2038,Z2038⟩,⟨(R u53 Z2809 53),(R Z6789 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4012 u42 42) u78 78) u106 106),(R Z7640 u47 47),(R u65 Z427 65)⟩,⟨(R (R Z1470 u25 25) u61 61),(R (R (R Z5150 u42 42) u86 86) u106 106),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨Z2237,Z6010,Z2237,Z2237⟩,⟨(R u57 Z2947 57),Z6969,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4473 u42 42) u106 106),Z7771,(R u79 Z735 79)⟩,⟨(R u65 Z1698 65),Z5292,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z6314,Z2491,Z2491⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7126,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R Z7392 u46 46) u47 47),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z4729,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,Z5695,Z1961,Z1961⟩,⟨Z2717,(R Z6662 u47 47),Z2717,Z2717⟩⟩,⟨⟨Z249,Z3806,Z7531,Z249⟩,⟨Z1198,(R Z4887 u78 78),Z1198,Z1198⟩,⟨Z2062,Z5798,Z2062,Z2062⟩,⟨(R u117 Z2847 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4142 u86 86),(R Z7670 u47 47),(R u79 Z526 79)⟩,⟨(R u26 Z1507 26),(R Z5181 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2274,Z6082,Z2274,Z2274⟩,⟨(R u57 Z3011 57),Z7010,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z751 79),Z4534,Z7803,(R u79 Z751 79)⟩,⟨Z1782,(R (R Z5522 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6378,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3337,(R Z7159 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3680,(R Z7430 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4772 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z5722,Z1977,Z1977⟩,⟨(R u117 Z2740 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3841,(R (R Z7566 u64 64) u128 128),(R u79 Z327 79)⟩,⟨(R u26 Z1300 26),(R Z4903 u78 78),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2082,Z5838,Z2082,Z2082⟩,⟨Z2898,(R Z6870 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z580 68),Z4200,Z7703,(R u68 Z580 68)⟩,⟨(R u96 Z1581 96),Z5231,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z6166 u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3076,Z7053,Z3076,Z3076⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4573 u42 42) u106 106),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1815,(R (R Z5544 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2611,Z6442,Z2611,Z2611⟩,⟨Z3390,Z7202,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3730,(R (R Z7467 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1129,(R Z4838 u78 78),Z1129,Z1129⟩,⟨Z2014,Z5750,Z2014,Z2014⟩,⟨(R u53 Z2757 53),Z6742,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R Z7593 u46 46),(R u68 Z367 68)⟩,⟨Z1394,(R Z5113 u86 86),Z1394,Z1394⟩,⟨Z2217,Z5865,Z2217,Z2217⟩,⟨(R u121 Z2931 121),Z6921,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4252,(R Z7738 u47 47),(R u79 Z639 79)⟩,⟨(R u96 Z1643 96),Z5266,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2445 79),(R (R Z6232 u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7087,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u26 Z882 26),Z4609,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1853 68),Z5573,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,Z6506,Z2667,Z2667⟩,⟨Z3472,(R (R Z7287 u46 46) u47 47),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,Z7346,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z4698,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,(R (R Z5669 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2701,(R Z6614 u46 46),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R Z7508 u46 46),(R u65 Z206 65)⟩,⟨Z1176,(R (R (R Z4862 u42 42) u78 78) u106 106),Z1176,Z1176⟩,⟨Z2046,(R (R Z5778 u42 42) u106 106),Z2046,Z2046⟩,⟨(R u53 Z2819 53),Z6798,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,(R Z4032 u78 78),(R Z7648 u46 46),Z436⟩,⟨Z1474,(R (R (R Z5154 u42 42) u86 86) u106 106),Z1474,Z1474⟩,⟨Z2241,(R (R Z6026 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z6979 u47 47),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4494,(R Z7779 u47 47),(R u79 Z739 79)⟩,⟨(R Z1734 u42 42),Z5297,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2501 u128 128),Z6330,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7134 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7398,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R Z4754 u78 78) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,(R (R Z5708 u42 42) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2724 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3826,Z7537,(R Z277 u86 86)⟩,⟨(R u96 Z1213 96),(R Z4891 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2067,Z5804,Z2067,Z2067⟩,⟨Z2866,(R (R Z6838 u64 64) u128 128),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4150 u42 42) u86 86) u106 106),(R (R Z7677 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u26 Z1517 26),(R Z5186 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2285,(R (R Z6100 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7026 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u79 Z755 79),Z4552,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u79 Z755 79)⟩,⟨Z1790,Z5528,Z1790,Z1790⟩,⟨Z2581,(R (R Z6397 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3353,(R (R Z7167 u46 46) u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3686,Z7439,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,(R Z4779 u78 78),Z1079,Z1079⟩,⟨Z2000,Z5734,Z2000,Z2000⟩,⟨(R u117 Z2744 117),Z6716,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3860,(R Z7574 u46 46),(R u4 Z339 4)⟩,⟨(R u26 (R Z1310 u25 25) 26),(R Z5064 u86 86),(R u26 (R Z1310 u25 25) 26),(R u26 (R Z1310 u25 25) 26)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5845,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R Z2907 u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4214 u42 42) u106 106),(R Z7720 u47 47),(R u68 Z587 68)⟩,⟨(R u96 Z1588 96),Z5247,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6178,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3092,(R (R Z7067 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4578 u42 42) u106 106),(R (R Z7848 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u4 Z1822 4),(R (R Z5548 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z6456,Z2635,Z2635⟩,⟨Z3420,(R Z7223 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,(R (R Z7478 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1135,(R Z4843 u78 78),Z1135,Z1135⟩,⟨Z2022,(R (R Z5755 u42 42) u106 106),Z2022,Z2022⟩,⟨(R u53 Z2761 53),Z6748,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,Z7600,(R u68 Z377 68)⟩,⟨(R u27 Z1403 27),(R Z5129 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2222,Z5871,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z6940,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z655,(R (R Z4384 u42 42) u106 106),(R Z7750 u46 46),Z655⟩,⟨(R u96 Z1653 96),(R (R Z5271 u42 42) u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2454,Z6254,Z2454,Z2454⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z7098,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z914 u90 90),Z4658,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1860 68),Z5583,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,(R Z6524 u47 47),Z2671,Z2671⟩,⟨Z3505,Z7297,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7358 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4708,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u46 46),Z5676,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2706,Z6630,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z213 65),Z3792,(R Z7518 u46 46),(R u65 Z213 65)⟩,⟨Z1180,(R (R (R Z4866 u42 42) u78 78) u106 106),Z1180,Z1180⟩,⟨Z2053,(R (R Z5782 u42 42) u106 106),Z2053,Z2053⟩,⟨(R u117 Z2833 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4042 u78 78),(R Z7656 u46 46),(R Z462 u42 42)⟩,⟨Z1495,(R Z5160 u86 86),Z1495,Z1495⟩,⟨Z2249,Z6042,Z2249,Z2249⟩,⟨(R u121 Z2977 121),Z6990,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4510,(R Z7787 u46 46),(R u79 Z743 79)⟩,⟨Z1744,Z5305,Z1744,Z1744⟩,⟨(R Z2505 u128 128),(R (R Z6346 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3261 u128 128),(R Z7142 u47 47),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3644,(R Z7408 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z4759 u78 78) u86 86),Z1023,Z1023⟩,⟨Z1969,(R (R Z5713 u42 42) u106 106),Z1969,Z1969⟩,⟨(R u53 Z2729 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3830,(R Z7549 u47 47),(R Z302 u15 15)⟩,⟨Z1218,(R Z4895 u78 78),Z1218,Z1218⟩,⟨Z2072,Z5808,Z2072,Z2072⟩,⟨(R Z2880 u64 64),(R (R Z6847 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4172 u86 86),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u96 Z1530 96),(R Z5191 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2291 u106 106),Z6126,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3036 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z771,(R (R Z4562 u42 42) u106 106),(R Z7823 u46 46),Z771⟩,⟨Z1797,Z5533,Z1797,Z1797⟩,⟨Z2598,Z6406,Z2598,Z2598⟩,⟨Z3373,(R (R Z7172 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3694,Z7444,(R u4 Z149 4)⟩,⟨Z1090,(R (R (R Z4816 u42 42) u78 78) u106 106),Z1090,Z1090⟩,⟨Z2005,Z5741,Z2005,Z2005⟩,⟨(R u117 Z2749 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,Z7579,(R u4 Z346 4)⟩,⟨(R u27 Z1346 27),(R Z5072 u86 86),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2193,Z5852,Z2193,Z2193⟩,⟨(R u57 Z2914 57),(R Z6897 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z595,Z4230,(R (R Z7727 u46 46) u47 47),Z595⟩,⟨(R u79 Z1595 79),Z5252,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6206,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3099 u128 128),Z7073,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4584 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),Z5553,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,(R Z6478 u46 46),Z2649,Z2649⟩,⟨Z3427,(R (R Z7247 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3758,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1151,(R Z4848 u78 78),Z1151,Z1151⟩,⟨Z2027,(R (R Z5759 u42 42) u106 106),Z2027,Z2027⟩,⟨(R u117 Z2781 117),Z6764,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3977 u78 78) u86 86),(R (R Z7617 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1439 96),(R Z5135 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2226,Z5962,Z2226,Z2226⟩,⟨(R u121 Z2939 121),Z6953,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z663,Z4404,(R (R Z7758 u64 64) u128 128),Z663⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5275 u42 42) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6282 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3204,(R (R Z7106 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u27 Z935 27),Z4674,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1865,(R (R Z5653 u42 42) u106 106),Z1865,Z1865⟩,⟨Z2678,Z6534,Z2678,Z2678⟩,⟨Z3534,Z7307,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R (R Z7369 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z4719,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z5687,Z1954,Z1954⟩,⟨Z2713,(R (R Z6650 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z225,Z3799,Z7522,Z225⟩,⟨Z1186,(R Z4873 u78 78),Z1186,Z1186⟩,⟨Z2058,(R (R Z5786 u42 42) u106 106),Z2058,Z2058⟩,⟨(R u117 Z2843 117),(R Z6814 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4048 u78 78),Z7661,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1499,(R Z5164 u86 86),Z1499,Z1499⟩,⟨(R Z2266 u42 42),Z6062,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3001 57),(R (R Z7000 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z747 79),Z4520,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u79 Z747 79)⟩,⟨(R Z1762 u106 106),Z5310,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6362,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3323,(R Z7149 u47 47),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,Z7418,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4764 u78 78) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1973,Z5718,Z1973,Z1973⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u79 Z315 79),Z3835,(R (R Z7560 u64 64) u128 128),(R u79 Z315 79)⟩,⟨(R u121 Z1279 121),(R Z4899 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,Z5813,Z2078,Z2078⟩,⟨(R Z2885 u64 64),Z6854,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4186 u86 86),Z7697,(R u4 Z564 4)⟩,⟨(R u27 Z1566 27),(R (R Z5225 u42 42) u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u45 Z2313 45),Z6146,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3072,Z7048,Z3072,Z3072⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4567 u42 42) u106 106),(R (R Z7832 u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨Z1805,Z5539,Z1805,Z1805⟩,⟨Z2607,Z6425,Z2607,Z2607⟩,⟨Z3384,Z7191,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,Z7453,(R u4 Z154 4)⟩,⟨Z1098,(R Z4822 u78 78),Z1098,Z1098⟩,⟨Z2010,Z5745,Z2010,Z2010⟩,⟨Z2753,Z6736,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),Z3877,Z7586,(R u4 Z353 4)⟩,⟨(R u27 (R Z1363 u25 25) 27),(R Z5106 u86 86),(R u27 (R Z1363 u25 25) 27),(R u27 (R Z1363 u25 25) 27)⟩,⟨(R Z2212 u47 47),Z5859,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2921 57),Z6903,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u45 Z609 45),Z4242,(R (R Z7732 u64 64) u128 128),(R u45 Z609 45)⟩,⟨(R u96 Z1635 96),Z5259,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2435,(R Z6222 u47 47),Z2435,Z2435⟩,⟨(R Z3103 u128 128),(R (R Z7081 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4596,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),Z5558,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,(R (R Z6492 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3456,(R (R Z7264 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3762,Z7492,(R u68 Z173 68)⟩,⟨Z1156,(R Z4853 u78 78),Z1156,Z1156⟩,⟨Z2032,(R (R Z5770 u42 42) u106 106),Z2032,Z2032⟩,⟨(R u117 Z2787 117),Z6781,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4004 u78 78),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1450,(R Z5139 u86 86),Z1450,Z1450⟩,⟨Z2233,Z5978,Z2233,Z2233⟩,⟨(R u121 Z2943 121),Z6962,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4410,(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z677 u46 46)⟩,⟨(R u1 Z1668 1),Z5281,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2484,Z6298,Z2484,Z2484⟩,⟨(R Z3208 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z956,Z4680,Z956,Z956⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5658,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2684,Z6562,Z2684,Z2684⟩,⟨Z3545,Z7321,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R Z7340 u47 47),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),Z4692,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),(R (R Z5665 u42 42) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2698,Z6594,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z186 1),Z3780,Z7501,(R u1 Z186 1)⟩,⟨Z1165,(R Z4858 u78 78),Z1165,Z1165⟩,⟨Z2040,(R (R Z5775 u42 42) u106 106),Z2040,Z2040⟩,⟨(R u53 Z2810 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4016 u78 78),Z7641,(R u65 Z428 65)⟩,⟨(R Z1471 u61 61),(R (R (R Z5151 u42 42) u86 86) u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2238,(R Z6018 u47 47),Z2238,Z2238⟩,⟨(R u57 Z2948 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4474 u42 42) u106 106),(R Z7772 u46 46),(R u79 Z736 79)⟩,⟨(R u65 Z1700 65),Z5293,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6318,Z2493,Z2493⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7127 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4730,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1962,Z5696,Z1962,Z1962⟩,⟨Z2718,Z6666,Z2718,Z2718⟩⟩,⟨⟨Z250,Z3808,Z7533,Z250⟩,⟨(R Z1203 u32 32),(R Z4888 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2064,Z5800,Z2064,Z2064⟩,⟨(R u117 Z2848 117),Z6833,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4143 u86 86),(R (R Z7672 u64 64) u128 128),(R u79 Z532 79)⟩,⟨Z1508,(R Z5182 u86 86),Z1508,Z1508⟩,⟨Z2275,(R Z6086 u46 46),Z2275,Z2275⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7015 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u79 Z752 79),Z4538,Z7806,(R u79 Z752 79)⟩,⟨Z1787,Z5523,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6382,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R (R Z7162 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3682,(R Z7431 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4774 u42 42) u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z5723,Z1984,Z1984⟩,⟨(R u117 Z2741 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z330,Z3854,Z7567,Z330⟩,⟨(R u26 Z1302 26),(R Z5059 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,⟨Z2901,(R (R Z6873 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z581 68),Z4206,(R (R Z7704 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5232,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z6168 u64 64) u128 128),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3086,Z7058,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4574 u42 42) u106 106),(R (R Z7842 u64 64) u128 128),(R u79 Z793 79)⟩,⟨Z1816,(R (R Z5545 u42 42) u106 106),Z1816,Z1816⟩,⟨Z2613,(R (R Z6446 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3412,(R Z7212 u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,Z7468,(R u68 Z162 68)⟩,⟨Z1130,(R (R (R Z4839 u42 42) u78 78) u106 106),Z1130,Z1130⟩,⟨Z2016,Z5751,Z2016,Z2016⟩,⟨(R u53 Z2758 53),(R Z6744 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R (R Z7596 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u27 (R u26 Z1396 26) 27),(R Z5114 u86 86),(R u27 (R u26 Z1396 26) 27),(R u27 (R u26 Z1396 26) 27)⟩,⟨Z2219,Z5866,Z2219,Z2219⟩,⟨(R u121 Z2932 121),(R Z6928 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4374,Z7739,(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1644 96),Z5267,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2446 79),Z6234,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3158,(R Z7091 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z887,Z4610,Z887,Z887⟩,⟨(R u68 Z1854 68),Z5575,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,Z6510,Z2668,Z2668⟩,⟨Z3475,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R Z7349 u46 46),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4702,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,(R (R Z5670 u42 42) u106 106),Z1931,Z1931⟩,⟨Z2703,Z6622,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R Z7509 u47 47),(R u65 Z207 65)⟩,⟨Z1177,(R (R (R Z4863 u42 42) u78 78) u106 106),Z1177,Z1177⟩,⟨Z2047,(R (R Z5779 u42 42) u106 106),Z2047,Z2047⟩,⟨(R u53 Z2820 53),Z6800,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,(R Z4038 u78 78),(R Z7649 u47 47),Z440⟩,⟨Z1476,(R (R (R Z5155 u42 42) u86 86) u106 106),Z1476,Z1476⟩,⟨Z2242,(R (R Z6028 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6980,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u79 Z740 79),Z4501,(R (R Z7781 u64 64) u128 128),(R u79 Z740 79)⟩,⟨Z1735,Z5302,Z1735,Z1735⟩,⟨Z2502,(R Z6334 u46 46),Z2502,Z2502⟩,⟨(R Z3258 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7400,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R (R Z4756 u78 78) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,(R (R Z5710 u42 42) u106 106),Z1966,Z1966⟩,⟨(R u53 Z2725 53),(R Z6674 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3827,(R (R Z7538 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1215,(R Z4892 u78 78),Z1215,Z1215⟩,⟨Z2068,Z5805,Z2068,Z2068⟩,⟨Z2871,Z6839,Z2871,Z2871⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4151 u42 42) u86 86) u106 106),(R (R Z7681 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u26 Z1518 26),(R Z5188 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2287,Z6106,Z2287,Z2287⟩,⟨(R u121 Z3026 121),(R (R Z7030 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4553 u42 42) u106 106),(R (R Z7817 u64 64) u128 128),(R u79 Z756 79)⟩,⟨Z1791,Z5529,Z1791,Z1791⟩,⟨Z2582,(R (R Z6398 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3355,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3689,(R Z7440 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,(R Z4783 u78 78),Z1084,Z1084⟩,⟨(R Z2001 u47 47),Z5736,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2745 117),Z6719,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3861,(R Z7575 u47 47),(R u4 Z340 4)⟩,⟨(R u26 (R Z1311 u25 25) 26),(R Z5068 u86 86),(R u26 (R Z1311 u25 25) 26),(R u26 (R Z1311 u25 25) 26)⟩,⟨(R u121 Z2123 121),Z5846,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2909 u128 128),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4218,(R (R Z7722 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5248 u42 42) u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6182,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3093,Z7068,Z3093,Z3093⟩⟩,⟨⟨Z811,(R (R Z4579 u42 42) u106 106),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z811⟩,⟨(R u4 Z1825 4),(R (R Z5549 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z6457,Z2639,Z2639⟩,⟨Z3422,(R (R Z7226 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R (R Z7482 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1137,(R Z4844 u78 78),Z1137,Z1137⟩,⟨Z2024,(R (R Z5756 u42 42) u106 106),Z2024,Z2024⟩,⟨(R u53 Z2762 53),Z6749,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3886,(R Z7601 u46 46),(R u68 Z378 68)⟩,⟨(R u27 Z1404 27),(R Z5131 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2223,Z5872,Z2223,Z2223⟩,⟨(R u121 Z2936 121),(R Z6942 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z657,Z4398,(R (R Z7753 u64 64) u128 128),Z657⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5272 u42 42) u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2472,Z6266,Z2472,Z2472⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7099,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4668,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u68 Z1862 68),Z5584,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2672,Z6526,Z2672,Z2672⟩,⟨Z3527,(R Z7303 u46 46),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7359 u47 47),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4714,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),Z5677,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2707,Z6634,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z214 65),Z3793,(R Z7519 u47 47),(R u65 Z214 65)⟩,⟨Z1181,(R (R (R Z4867 u42 42) u78 78) u106 106),Z1181,Z1181⟩,⟨Z2055,(R (R Z5783 u42 42) u106 106),Z2055,Z2055⟩,⟨(R u117 Z2834 117),Z6808,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4045 u78 78),(R Z7657 u47 47),(R (R Z487 u78 78) u90 90)⟩,⟨Z1496,(R Z5161 u86 86),Z1496,Z1496⟩,⟨Z2259,Z6050,Z2259,Z2259⟩,⟨(R (R Z2998 u90 90) u106 106),(R (R Z6991 u64 64) u128 128),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4513 u42 42) u106 106),(R Z7788 u47 47),(R u79 Z744 79)⟩,⟨Z1750,Z5306,Z1750,Z1750⟩,⟨(R Z2506 u128 128),(R (R Z6348 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3263,Z7143,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3645,(R (R Z7410 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4761 u78 78) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1970,(R (R Z5714 u42 42) u106 106),Z1970,Z1970⟩,⟨(R u53 Z2731 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3831,(R (R Z7551 u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R u96 Z1226 96),(R Z4896 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2073,Z5809,Z2073,Z2073⟩,⟨(R Z2881 u64 64),Z6848,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4174 u86 86),(R (R Z7687 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5192 u86 86),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R Z2292 u106 106),Z6130,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z7036 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z773,(R (R Z4564 u42 42) u106 106),(R (R Z7826 u64 64) u128 128),Z773⟩,⟨Z1799,Z5535,Z1799,Z1799⟩,⟨Z2599,Z6410,Z2599,Z2599⟩,⟨Z3375,Z7173,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3696,(R Z7449 u46 46),(R u4 Z150 4)⟩,⟨Z1092,(R Z4817 u78 78),Z1092,Z1092⟩,⟨Z2007,Z5742,Z2007,Z2007⟩,⟨(R u117 Z2750 117),Z6732,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3874,Z7583,(R u4 Z347 4)⟩,⟨(R u27 Z1347 27),(R Z5103 u86 86),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2198,Z5854,Z2198,Z2198⟩,⟨(R u57 Z2916 57),(R Z6898 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z599,Z4234,(R (R (R Z7729 u46 46) u64 64) u128 128),Z599⟩,⟨(R u79 Z1599 79),Z5256,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2432,Z6210,Z2432,Z2432⟩,⟨(R Z3100 u128 128),Z7077,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4585 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),Z5555,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,(R Z6482 u47 47),Z2658,Z2658⟩,⟨Z3430,(R Z7253 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3759,(R (R Z7488 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1152,(R (R (R Z4849 u42 42) u78 78) u106 106),Z1152,Z1152⟩,⟨Z2028,(R (R Z5760 u42 42) u106 106),Z2028,Z2028⟩,⟨(R u117 Z2782 117),Z6769,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3979 u78 78) u86 86),(R (R Z7622 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5136 u86 86),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2228,Z5966,Z2228,Z2228⟩,⟨(R u121 Z2940 121),(R Z6956 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z664,Z4405,(R Z7759 u46 46),Z664⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5276 u42 42) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6286,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3205 u128 128),Z7112,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z940,Z4676,Z940,Z940⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨Z2679,Z6542,Z2679,Z2679⟩,⟨Z3536,Z7310,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7384 u46 46),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z4722,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1955,Z5691,Z1955,Z1955⟩,⟨Z2714,(R (R Z6652 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨Z236,Z3801,(R Z7527 u46 46),Z236⟩,⟨Z1189,(R Z4874 u78 78),Z1189,Z1189⟩,⟨Z2059,(R (R Z5787 u42 42) u106 106),Z2059,Z2059⟩,⟨(R u117 Z2844 117),Z6823,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R Z4122 u86 86),Z7662,Z493⟩,⟨Z1500,(R Z5173 u86 86),Z1500,Z1500⟩,⟨Z2267,Z6074,Z2267,Z2267⟩,⟨(R u57 Z3002 57),(R Z7005 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4526,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u79 Z748 79)⟩,⟨(R Z1763 u106 106),Z5311,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6364,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3674,(R Z7419 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4765 u78 78) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z5719,Z1974,Z1974⟩,⟨(R u117 Z2737 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3837,(R (R Z7561 u46 46) u47 47),(R u79 Z316 79)⟩,⟨(R u121 Z1280 121),(R Z4900 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z5814,Z2079,Z2079⟩,⟨Z2891,(R (R Z6855 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z566 4),(R Z4187 u86 86),Z7700,(R u4 Z566 4)⟩,⟨Z1568,Z5226,Z1568,Z1568⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6150,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3073 u64 64),(R Z7049 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4569 u42 42) u106 106),Z7835,(R Z784 u32 32)⟩,⟨Z1808,Z5540,Z1808,Z1808⟩,⟨Z2608,Z6430,Z2608,Z2608⟩,⟨Z3385,Z7197,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R Z7457 u46 46),(R u4 Z158 4)⟩,⟨Z1100,(R Z4823 u78 78),Z1100,Z1100⟩,⟨Z2011,Z5746,Z2011,Z2011⟩,⟨(R u53 Z2754 53),Z6738,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R (R Z7587 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u27 (R Z1364 u25 25) 27),(R Z5108 u86 86),(R u27 (R Z1364 u25 25) 27),(R u27 (R Z1364 u25 25) 27)⟩,⟨(R Z2214 u47 47),Z5861,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2926 57),Z6904,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u45 Z619 45),Z4245,Z7733,(R u45 Z619 45)⟩,⟨(R u96 Z1637 96),Z5263,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u79 Z2436 79),(R Z6224 u47 47),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R Z3104 u128 128),Z7082,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z859,Z4604,Z859,Z859⟩,⟨(R u4 Z1838 4),Z5568,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,Z6494,Z2663,Z2663⟩,⟨Z3469,(R (R Z7282 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3763,Z7496,(R u68 Z174 68)⟩,⟨Z1158,(R Z4854 u78 78),Z1158,Z1158⟩,⟨Z2033,(R (R Z5771 u42 42) u106 106),Z2033,Z2033⟩,⟨Z2806,Z6783,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),(R Z4008 u78 78),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1455,(R Z5146 u86 86),Z1455,Z1455⟩,⟨Z2234,Z5986,Z2234,Z2234⟩,⟨(R u121 Z2944 121),Z6965,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4414,(R Z7766 u47 47),(R u79 Z732 79)⟩,⟨(R u65 Z1689 65),Z5282,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z6302,Z2485,Z2485⟩,⟨Z3209,Z7123,Z3209,Z3209⟩⟩,⟨⟨(R Z964 u91 91),Z4682,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5659,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2692,(R (R Z6566 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3546,(R Z7328 u46 46),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3568,(R (R Z7342 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z970,Z4694,Z970,Z970⟩,⟨(R u117 Z1913 117),(R (R Z5666 u42 42) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2699,(R (R Z6598 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z187 1),Z3783,Z7503,(R u1 Z187 1)⟩,⟨Z1166,(R (R (R Z4859 u42 42) u78 78) u106 106),Z1166,Z1166⟩,⟨Z2042,(R (R Z5776 u42 42) u106 106),Z2042,Z2042⟩,⟨(R u53 Z2817 53),Z6793,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4024 u78 78),(R (R Z7642 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R (R Z1472 u25 25) u61 61),(R (R (R Z5152 u42 42) u86 86) u106 106),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨Z2239,Z6022,Z2239,Z2239⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6976,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4476 u42 42) u106 106),(R (R Z7775 u64 64) u128 128),(R u79 Z737 79)⟩,⟨Z1706,Z5294,Z1706,Z1706⟩,⟨Z2495,Z6322,Z2495,Z2495⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7128,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z4732,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,Z5704,Z1963,Z1963⟩,⟨(R u53 Z2721 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z3809,(R Z7535 u46 46),Z251⟩,⟨(R Z1207 u32 32),(R Z4889 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2065,Z5801,Z2065,Z2065⟩,⟨Z2857,(R Z6835 u46 46),Z2857,Z2857⟩⟩,⟨⟨(R Z543 u91 91),(R Z4146 u86 86),(R Z7674 u46 46),(R Z543 u91 91)⟩,⟨Z1509,(R Z5183 u86 86),Z1509,Z1509⟩,⟨Z2276,Z6094,Z2276,Z2276⟩,⟨(R u57 Z3013 57),(R Z7018 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z753 79),Z4542,Z7810,(R u79 Z753 79)⟩,⟨Z1788,Z5525,Z1788,Z1788⟩,⟨Z2560,(R Z6386 u46 46),Z2560,Z2560⟩,⟨Z3351,(R Z7164 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3683,(R (R Z7433 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4777 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1990,Z5724,Z1990,Z1990⟩,⟨(R u117 Z2742 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,Z3858,Z7569,Z334⟩,⟨(R u26 Z1305 26),(R Z5061 u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5842,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2904,(R (R Z6877 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z583 68),Z4210,(R Z7709 u47 47),(R u68 Z583 68)⟩,⟨(R u96 Z1583 96),Z5233,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2388,Z6170,Z2388,Z2388⟩,⟨Z3087,(R Z7064 u46 46),Z3087,Z3087⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4576 u42 42) u106 106),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1817,(R (R Z5546 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2623,(R (R Z6448 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3413,(R (R Z7214 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,(R (R Z7473 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1132,(R Z4840 u78 78),Z1132,Z1132⟩,⟨Z2020,Z5752,Z2020,Z2020⟩,⟨(R u53 Z2759 53),(R Z6745 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,Z7597,(R u68 Z372 68)⟩,⟨(R u27 (R u26 Z1397 26) 27),(R Z5127 u86 86),(R u27 (R u26 Z1397 26) 27),(R u27 (R u26 Z1397 26) 27)⟩,⟨Z2220,Z5867,Z2220,Z2220⟩,⟨(R u121 Z2933 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z653,(R (R Z4381 u42 42) u106 106),(R (R Z7740 u64 64) u128 128),Z653⟩,⟨(R u96 Z1646 96),(R (R Z5268 u42 42) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u79 Z2447 79),Z6242,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7094 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4620,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1857 68),Z5576,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2669,Z6514,Z2669,Z2669⟩,⟨Z3495,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z7350 u47 47),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4704,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R (R Z5671 u42 42) u106 106),Z1937,Z1937⟩,⟨Z2704,(R (R Z6626 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z208 65),Z3789,Z7510,(R u65 Z208 65)⟩,⟨Z1178,(R (R (R Z4864 u42 42) u78 78) u106 106),Z1178,Z1178⟩,⟨Z2050,(R (R Z5780 u42 42) u106 106),Z2050,Z2050⟩,⟨(R u53 Z2821 53),(R Z6802 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4039 u78 78),(R (R Z7651 u64 64) u128 128),(R u26 Z446 26)⟩,⟨Z1479,(R (R (R Z5156 u42 42) u86 86) u106 106),Z1479,Z1479⟩,⟨Z2247,Z6030,Z2247,Z2247⟩,⟨(R u121 Z2973 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4503,(R Z7783 u46 46),(R u79 Z741 79)⟩,⟨(R Z1736 u42 42),Z5303,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2503 u128 128),Z6342,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R Z3259 u128 128),Z7137,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7401,Z35⟩,⟨(R u68 Z1016 68),(R (R Z4757 u78 78) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1967,(R (R Z5711 u42 42) u106 106),Z1967,Z1967⟩,⟨(R u53 Z2726 53),(R Z6678 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3828,(R Z7542 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R Z4893 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2070,Z5806,Z2070,Z2070⟩,⟨Z2875,(R Z6844 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z554 4),(R Z4166 u86 86),(R (R Z7682 u46 46) u47 47),(R u4 Z554 4)⟩,⟨(R u26 Z1519 26),(R Z5189 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2289 u106 106),Z6110,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3027 121),(R (R Z7031 u46 46) u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4554 u42 42) u106 106),Z7821,(R u79 Z757 79)⟩,⟨Z1794,Z5531,Z1794,Z1794⟩,⟨Z2583,(R (R Z6400 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3357,(R Z7170 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,(R Z7441 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R Z4814 u78 78),Z1087,Z1087⟩,⟨(R Z2003 u47 47),Z5737,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2747 117),Z6725,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3866,Z7576,(R u4 Z341 4)⟩,⟨(R u26 (R Z1312 u25 25) 26),(R Z5070 u86 86),(R u26 (R Z1312 u25 25) 26),(R u26 (R Z1312 u25 25) 26)⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2910 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4220,(R Z7724 u47 47),(R u68 Z590 68)⟩,⟨(R u79 Z1593 79),Z5249,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6190,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3094,Z7071,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4581 u42 42) u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),(R (R Z5550 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,Z6469,Z2645,Z2645⟩,⟨Z3424,(R (R Z7237 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,(R (R Z7483 u46 46) u47 47),(R u68 Z167 68)⟩,⟨Z1143,(R Z4845 u78 78),Z1143,Z1143⟩,⟨Z2025,(R (R Z5757 u42 42) u106 106),Z2025,Z2025⟩,⟨(R u53 Z2763 53),(R Z6760 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3934 u42 42) u106 106),Z7603,(R u68 Z379 68)⟩,⟨(R u26 Z1409 26),(R Z5133 u86 86),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨(R u121 Z2937 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z658,Z4400,(R Z7755 u46 46),Z658⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5273 u42 42) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6270,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7103 u46 46),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4670,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u68 Z1863 68),Z5585,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2673,(R (R Z6530 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3530,(R Z7304 u47 47),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R (R Z7361 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4717,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z5678,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2709,(R Z6642 u47 47),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z218 65),Z3795,Z7520,(R u65 Z218 65)⟩,⟨Z1182,(R Z4871 u78 78),Z1182,Z1182⟩,⟨Z2056,(R (R Z5784 u42 42) u106 106),Z2056,Z2056⟩,⟨(R u117 Z2835 117),Z6809,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4046 u78 78),Z7658,(R (R Z490 u90 90) u106 106)⟩,⟨Z1497,(R Z5162 u86 86),Z1497,Z1497⟩,⟨Z2261,Z6054,Z2261,Z2261⟩,⟨Z2999,(R Z6997 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4514 u42 42) u106 106),(R (R Z7790 u64 64) u128 128),(R u79 Z745 79)⟩,⟨(R Z1760 u106 106),Z5308,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,(R (R Z7144 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3647,Z7412,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4762 u78 78) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1971,(R (R Z5715 u42 42) u106 106),Z1971,Z1971⟩,⟨(R u53 Z2732 53),(R Z6694 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z304,Z3832,(R Z7554 u47 47),Z304⟩,⟨(R u96 Z1228 96),(R Z4897 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2076,Z5810,Z2076,Z2076⟩,⟨(R Z2883 u64 64),(R Z6852 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4182 u86 86),(R Z7693 u46 46),(R u4 Z561 4)⟩,⟨Z1553,Z5223,Z1553,Z1553⟩,⟨Z2293,Z6134,Z2293,Z2293⟩,⟨(R u121 Z3039 121),Z7038,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4565 u42 42) u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R Z779 u15 15) u32 32)⟩,⟨Z1802,Z5536,Z1802,Z1802⟩,⟨Z2600,Z6418,Z2600,Z2600⟩,⟨Z3380,Z7177,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3719,(R Z7450 u47 47),(R u4 Z151 4)⟩,⟨Z1093,(R Z4819 u78 78),Z1093,Z1093⟩,⟨Z2008,Z5743,Z2008,Z2008⟩,⟨(R u117 Z2751 117),Z6733,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R Z7584 u46 46),(R u4 Z351 4)⟩,⟨(R u27 Z1349 27),(R Z5104 u86 86),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2204,Z5855,Z2204,Z2204⟩,⟨(R u57 Z2917 57),Z6899,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u45 Z606 45),Z4237,(R Z7730 u47 47),(R u45 Z606 45)⟩,⟨(R u96 Z1633 96),Z5257,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2433,Z6214,Z2433,Z2433⟩,⟨(R Z3101 u128 128),(R Z7078 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4586 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z5556,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2659,Z6486,Z2659,Z2659⟩,⟨Z3441,(R (R Z7256 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3760,Z7490,(R u68 Z171 68)⟩,⟨Z1153,(R Z4850 u78 78),Z1153,Z1153⟩,⟨Z2029,(R (R Z5768 u42 42) u106 106),Z2029,Z2029⟩,⟨(R u117 Z2784 117),(R Z6775 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3994 u78 78),(R (R Z7626 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1447,(R Z5137 u86 86),Z1447,Z1447⟩,⟨Z2230,Z5970,Z2230,Z2230⟩,⟨(R u121 Z2941 121),Z6957,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z666,Z4406,(R (R Z7762 u64 64) u128 128),Z666⟩,⟨Z1659,Z5278,Z1659,Z1659⟩,⟨Z2481,(R (R Z6290 u64 64) u128 128),Z2481,Z2481⟩,⟨(R Z3206 u128 128),(R Z7114 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z947,Z4678,Z947,Z947⟩,⟨(R u53 Z1874 53),Z5656,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,(R Z6553 u46 46),Z2681,Z2681⟩,⟨Z3538,(R Z7317 u47 47),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3611,(R (R Z7387 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z4725,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1957,Z5692,Z1957,Z1957⟩,⟨Z2715,Z6654,Z2715,Z2715⟩⟩,⟨⟨Z242,Z3803,(R Z7528 u47 47),Z242⟩,⟨Z1192,(R Z4875 u78 78),Z1192,Z1192⟩,⟨Z2060,(R (R Z5788 u42 42) u106 106),Z2060,Z2060⟩,⟨(R u117 Z2845 117),(R Z6825 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4134 u86 86),(R Z7663 u46 46),(R Z515 u15 15)⟩,⟨(R u26 Z1505 26),(R Z5176 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2268 u42 42),Z6077,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7007,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4528,(R (R Z7796 u64 64) u128 128),(R u79 Z749 79)⟩,⟨(R Z1764 u106 106),Z5312,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6366,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,(R (R Z7151 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,(R (R Z7422 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4766 u78 78) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨(R u117 Z2738 117),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z317,Z3839,(R (R (R Z7563 u46 46) u64 64) u128 128),Z317⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4901 u78 78),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2080,Z5815,Z2080,Z2080⟩,⟨Z2892,(R (R Z6862 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z574 68),(R Z4188 u86 86),(R Z7701 u46 46),(R u68 Z574 68)⟩,⟨(R u27 Z1571 27),Z5228,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z6158 u47 47),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3074 u64 64),(R Z7050 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4570 u42 42) u106 106),(R (R Z7836 u64 64) u128 128),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1813,Z5541,Z1813,Z1813⟩,⟨Z2609,(R Z6438 u47 47),Z2609,Z2609⟩,⟨Z3386,(R Z7198 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3727,Z7459,(R u68 Z159 68)⟩,⟨Z1101,(R Z4824 u78 78),Z1101,Z1101⟩,⟨Z2012,Z5748,Z2012,Z2012⟩,⟨(R u53 Z2755 53),Z6739,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3879,Z7588,(R u68 Z365 68)⟩,⟨(R u27 (R Z1365 u25 25) 27),(R Z5109 u86 86),(R u27 (R Z1365 u25 25) 27),(R u27 (R Z1365 u25 25) 27)⟩,⟨(R Z2215 u47 47),Z5862,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u61 61),Z6910,(R (R u57 (R Z2929 u25 25) 57) u61 61),(R (R u57 (R Z2929 u25 25) 57) u61 61)⟩⟩,⟨⟨(R Z620 u15 15),Z4246,Z7735,(R Z620 u15 15)⟩,⟨(R u96 Z1638 96),Z5264,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u79 Z2437 79),Z6226,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7085,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z864,Z4606,Z864,Z864⟩,⟨(R u68 Z1848 68),Z5570,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,Z6498,Z2665,Z2665⟩,⟨Z3470,(R Z7283 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z175,Z3775,(R Z7498 u47 47),Z175⟩,⟨Z1160,(R Z4855 u78 78),Z1160,Z1160⟩,⟨Z2035,(R (R Z5772 u42 42) u106 106),Z2035,Z2035⟩,⟨(R u53 Z2807 53),Z6784,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4009 u42 42) u78 78) u106 106),(R (R Z7632 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1461,(R Z5147 u86 86),Z1461,Z1461⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨(R u121 Z2945 121),(R Z6967 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4418,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u79 Z733 79)⟩,⟨(R u65 Z1692 65),Z5283,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z6306,Z2487,Z2487⟩,⟨Z3211,(R Z7124 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z966,Z4686,Z966,Z966⟩,⟨(R u117 Z1900 117),Z5660,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2693,(R (R Z6568 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3548,(R (R Z7331 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,Z7345,(R u1 Z12 1)⟩,⟨(R u4 Z973 4),Z4696,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1919 u109 109),(R (R Z5668 u42 42) u106 106),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2700,Z6606,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z202 65),Z3784,Z7506,(R u65 Z202 65)⟩,⟨Z1174,(R (R (R Z4861 u42 42) u78 78) u106 106),Z1174,Z1174⟩,⟨Z2044,(R (R Z5777 u42 42) u106 106),Z2044,Z2044⟩,⟨(R u53 Z2818 53),Z6796,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4026 u78 78),Z7643,(R u65 Z431 65)⟩,⟨(R (R Z1473 u25 25) u61 61),(R (R (R Z5153 u42 42) u86 86) u106 106),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨Z2240,(R (R Z6025 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 Z2951 57),(R Z6978 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4490,(R Z7778 u46 46),(R u79 Z738 79)⟩,⟨Z1712,Z5296,Z1712,Z1712⟩,⟨Z2498,Z6326,Z2498,Z2498⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7133 u46 46),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R (R Z7397 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R (R Z4751 u78 78) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1964,Z5707,Z1964,Z1964⟩,⟨(R u53 Z2722 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3823,(R Z7536 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1208 u32 32),(R Z4890 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2066,Z5802,Z2066,Z2066⟩,⟨Z2859,(R Z6836 u47 47),Z2859,Z2859⟩⟩,⟨⟨Z546,(R (R (R Z4149 u42 42) u86 86) u106 106),(R Z7675 u47 47),Z546⟩,⟨Z1510,(R Z5184 u86 86),Z1510,Z1510⟩,⟨Z2278,(R (R Z6098 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7021 u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u79 Z754 79),Z4546,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u79 Z754 79)⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨Z2576,Z6394,Z2576,Z2576⟩,⟨Z3352,(R (R Z7166 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,Z7434,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,(R Z4778 u78 78),Z1077,Z1077⟩,⟨(R Z1998 u47 47),Z5732,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2743 117),Z6714,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3859,Z7571,(R u4 Z335 4)⟩,⟨(R u26 Z1308 26),(R (R (R Z5063 u42 42) u86 86) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u57 Z2097 57),Z5843,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2906 u128 128),(R (R Z6878 u46 46) u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4213 u42 42) u106 106),(R Z7715 u47 47),(R u68 Z586 68)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5234,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6174,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3088,(R Z7065 u47 47),Z3088,Z3088⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4577 u42 42) u106 106),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u96 Z803 96)⟩,⟨Z1818,(R (R Z5547 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2634,Z6454,Z2634,Z2634⟩,⟨Z3417,Z7220,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,(R Z7475 u46 46),(R u68 Z164 68)⟩,⟨Z1134,(R Z4842 u78 78),Z1134,Z1134⟩,⟨Z2021,(R (R Z5754 u42 42) u106 106),Z2021,Z2021⟩,⟨(R u53 Z2760 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,Z7598,(R u68 Z373 68)⟩,⟨(R u27 (R u26 Z1398 26) 27),(R (R (R Z5128 u42 42) u86 86) u106 106),(R u27 (R u26 Z1398 26) 27),(R u27 (R u26 Z1398 26) 27)⟩,⟨Z2221,Z5868,Z2221,Z2221⟩,⟨(R u121 Z2934 121),Z6934,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z654,(R (R Z4382 u42 42) u106 106),(R (R Z7747 u64 64) u128 128),Z654⟩,⟨(R u96 Z1649 96),(R (R Z5270 u42 42) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2448 u109 109),Z6250,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7096,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z913 u86 86),Z4656,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1859 68),Z5582,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2670,(R Z6518 u46 46),Z2670,Z2670⟩,⟨Z3501,(R (R Z7292 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R (R Z7352 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4706,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1943,Z5673,Z1943,Z1943⟩,⟨Z2705,(R (R Z6628 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z212 65),Z3791,(R (R Z7511 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1179,(R (R (R Z4865 u42 42) u78 78) u106 106),Z1179,Z1179⟩,⟨Z2052,(R (R Z5781 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u53 Z2822 53),(R Z6803 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4040 u78 78),Z7652,(R u26 Z452 26)⟩,⟨Z1481,(R Z5158 u86 86),Z1481,Z1481⟩,⟨Z2248,Z6034,Z2248,Z2248⟩,⟨(R u121 Z2974 121),(R Z6989 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4506,(R (R Z7786 u64 64) u128 128),(R u79 Z742 79)⟩,⟨Z1739,Z5304,Z1739,Z1739⟩,⟨(R Z2504 u128 128),(R (R Z6345 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3260 u128 128),(R Z7141 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3642,Z7402,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R (R (R (R Z4758 u42 42) u78 78) u86 86) u106 106),Z1018,Z1018⟩,⟨Z1968,(R (R Z5712 u42 42) u106 106),Z1968,Z1968⟩,⟨(R u53 Z2728 53),Z6682,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3829,(R (R Z7545 u64 64) u128 128),Z281⟩,⟨(R u96 Z1217 96),(R Z4894 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2071,Z5807,Z2071,Z2071⟩,⟨Z2878,(R Z6845 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z555 4),(R Z4170 u86 86),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1520,(R Z5190 u86 86),Z1520,Z1520⟩,⟨(R Z2290 u106 106),Z6114,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3028 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z758,(R (R Z4555 u42 42) u106 106),(R (R Z7822 u64 64) u128 128),Z758⟩,⟨Z1796,(R (R Z5532 u42 42) u106 106),Z1796,Z1796⟩,⟨Z2585,Z6402,Z2585,Z2585⟩,⟨Z3359,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3692,(R (R Z7443 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1088,(R Z4815 u78 78),Z1088,Z1088⟩,⟨Z2004,Z5740,Z2004,Z2004⟩,⟨(R u117 Z2748 117),(R Z6727 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R (R Z7577 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u26 (R Z1313 u25 25) 26),(R Z5071 u86 86),(R u26 (R Z1313 u25 25) 26),(R u26 (R Z1313 u25 25) 26)⟩,⟨Z2189,Z5849,Z2189,Z2189⟩,⟨(R Z2911 u128 128),Z6895,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4228,(R (R Z7726 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1594,Z5251,Z1594,Z1594⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6194,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3098,Z7072,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4582 u42 42) u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),Z5552,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,Z6470,Z2646,Z2646⟩,⟨Z3425,(R Z7244 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1146,(R Z4847 u78 78),Z1146,Z1146⟩,⟨Z2026,(R (R Z5758 u42 42) u106 106),Z2026,Z2026⟩,⟨(R u117 Z2780 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z387,Z3967,(R (R Z7604 u64 64) u128 128),Z387⟩,⟨(R u96 Z1438 96),(R Z5134 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2225,Z5958,Z2225,Z2225⟩,⟨(R u121 Z2938 121),Z6950,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z660,Z4402,(R Z7756 u47 47),Z660⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5274 u42 42) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6274,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3203,(R Z7104 u47 47),Z3203,Z3203⟩⟩,⟨⟨Z917,Z4672,Z917,Z917⟩,⟨(R u68 Z1864 68),Z5586,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2677,(R (R Z6532 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3531,(R (R Z7306 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R Z7366 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4718,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1952,Z5679,Z1952,Z1952⟩,⟨Z2710,Z6646,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z219 65),Z3797,(R (R Z7521 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1185,(R Z4872 u78 78),Z1185,Z1185⟩,⟨Z2057,(R (R Z5785 u42 42) u106 106),Z2057,Z2057⟩,⟨(R u117 Z2836 117),Z6812,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4047 u78 78),(R (R Z7659 u64 64) u128 128),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1498,(R Z5163 u86 86),Z1498,Z1498⟩,⟨(R Z2264 u42 42),Z6058,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3000 57),Z6999,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4515 u42 42) u106 106),(R (R Z7791 u46 46) u47 47),(R u79 Z746 79)⟩,⟨Z1761,Z5309,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6358,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,Z7145,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,Z7414,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4763 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,(R (R Z5716 u42 42) u106 106),Z1972,Z1972⟩,⟨(R u53 Z2735 53),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3833,(R (R Z7556 u64 64) u128 128),(R Z306 u15 15)⟩,⟨(R Z1231 u86 86),(R Z4898 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2077,Z5812,Z2077,Z2077⟩,⟨(R Z2884 u64 64),(R Z6853 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4185 u86 86),(R (R Z7696 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u27 Z1564 27),Z5224,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2294 u106 106),Z6142,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,Z7042,Z3052,Z3052⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4566 u42 42) u106 106),(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z780 u15 15)⟩,⟨Z1803,Z5538,Z1803,Z1803⟩,⟨Z2602,Z6422,Z2602,Z2602⟩,⟨Z3382,(R (R Z7187 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3722,(R (R Z7452 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1097,(R Z4820 u78 78),Z1097,Z1097⟩,⟨Z2009,Z5744,Z2009,Z2009⟩,⟨(R u117 Z2752 117),Z6734,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R Z7585 u47 47),(R u4 Z352 4)⟩,⟨(R u27 Z1358 27),(R (R (R Z5105 u42 42) u86 86) u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2210 u47 47),Z5856,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2920 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u45 Z608 45),Z4238,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u45 Z608 45)⟩,⟨(R u96 Z1634 96),(R (R Z5258 u42 42) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u79 Z2434 79),(R Z6218 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3102,(R Z7079 u47 47),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4587 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),Z5557,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,(R (R Z6490 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3446,(R Z7261 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3761,Z7491,(R u68 Z172 68)⟩,⟨Z1155,(R Z4852 u78 78),Z1155,Z1155⟩,⟨Z2030,(R (R Z5769 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u117 Z2785 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3996 u78 78),(R (R Z7627 u46 46) u47 47),(R u65 Z415 65)⟩,⟨Z1449,(R (R (R Z5138 u42 42) u86 86) u106 106),Z1449,Z1449⟩,⟨Z2232,Z5974,Z2232,Z2232⟩,⟨(R u121 Z2942 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z669,Z4407,(R (R Z7763 u46 46) u47 47),Z669⟩,⟨(R u1 Z1663 1),Z5280,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z6294,Z2482,Z2482⟩,⟨(R Z3207 u128 128),(R Z7115 u47 47),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z950,Z4679,Z950,Z950⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5657,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2683,(R Z6554 u46 46),Z2683,Z2683⟩,⟨Z3540,(R (R Z7319 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R (R Z7391 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z4727,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1959,Z5694,Z1959,Z1959⟩,⟨Z2716,(R Z6658 u46 46),Z2716,Z2716⟩⟩,⟨⟨Z248,Z3805,(R (R Z7530 u64 64) u128 128),Z248⟩,⟨Z1195,(R Z4885 u78 78),Z1195,Z1195⟩,⟨Z2061,Z5797,Z2061,Z2061⟩,⟨(R u117 Z2846 117),(R Z6826 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z523,(R Z4141 u86 86),(R (R Z7666 u64 64) u128 128),Z523⟩,⟨(R u26 Z1506 26),(R Z5177 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2273,Z6078,Z2273,Z2273⟩,⟨(R u57 Z3010 57),(R (R Z7008 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4530,(R (R Z7802 u64 64) u128 128),(R u79 Z750 79)⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6377,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3335,(R (R Z7157 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,Z7428,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4767 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,Z5721,Z1976,Z1976⟩,⟨(R u117 Z2739 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3840,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u79 Z322 79)⟩,⟨(R u26 Z1299 26),(R Z4902 u78 78),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2081,Z5816,Z2081,Z2081⟩,⟨Z2895,(R (R Z6868 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z577 68),Z4198,(R Z7702 u47 47),(R u68 Z577 68)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5229,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6162,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3075 u64 64),(R (R Z7052 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4571 u42 42) u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u79 Z791 79)⟩,⟨Z1814,(R (R Z5542 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2610,(R Z6440 u47 47),Z2610,Z2610⟩,⟨Z3388,(R (R Z7201 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R (R Z7460 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1102,(R Z4825 u78 78),Z1102,Z1102⟩,⟨Z2013,Z5749,Z2013,Z2013⟩,⟨(R u53 Z2756 53),Z6740,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3880,Z7589,(R u68 Z366 68)⟩,⟨(R u27 (R Z1367 u25 25) 27),(R Z5111 u86 86),(R u27 (R Z1367 u25 25) 27),(R u27 (R Z1367 u25 25) 27)⟩,⟨Z2216,Z5864,Z2216,Z2216⟩,⟨(R u121 Z2930 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4250,(R Z7737 u46 46),(R u79 Z637 79)⟩,⟨(R u96 Z1640 96),Z5265,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2444,(R (R Z6230 u64 64) u128 128),Z2444,Z2444⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7086,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u26 Z879 26),Z4608,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u68 Z1851 68),Z5571,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z6502,Z2666,Z2666⟩,⟨Z3471,(R (R Z7286 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3776,Z7499,(R u1 Z176 1)⟩,⟨Z1161,(R Z4856 u78 78),Z1161,Z1161⟩,⟨Z2036,(R (R Z5773 u42 42) u106 106),Z2036,Z2036⟩,⟨(R u53 Z2808 53),Z6787,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4010 u42 42) u78 78) u106 106),(R Z7639 u46 46),(R u65 Z424 65)⟩,⟨(R (R Z1469 u25 25) u61 61),(R (R (R Z5148 u42 42) u86 86) u106 106),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z2236,Z6006,Z2236,Z2236⟩,⟨Z2946,(R Z6968 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z734 79),Z4420,(R (R Z7768 u64 64) u128 128),(R u79 Z734 79)⟩,⟨(R u65 Z1694 65),Z5284,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6310,Z2489,Z2489⟩,⟨Z3229,(R Z7125 u47 47),Z3229,Z3229⟩⟩,⟨⟨(R Z967 u91 91),Z4688,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1903 117),Z5662,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2694,Z6578,Z2694,Z2694⟩,⟨Z3550,Z7332,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35776 ok35776)
