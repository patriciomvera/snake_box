import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s34350 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490127) (lf 8560280143281303289912) (lf 155653)) (node (lf 88521290481808) (lf 1135026961925505114) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047159881) (lf 8043699252721969889338) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 124809469689944) (lf 2056429) (lf 2056429))) (node (node (lf 1384601) (lf 3375485) (lf 1384601) (lf 1384601)) (node (lf 3154468899) (lf 8412553054010376405022) (lf 3154468899) (lf 3154468899)) (node (lf 12396576851988690042896) (lf 1135026961187029070) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 999900281875922958) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 9060679724) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 102262634922028) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 124805308334094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653501) (lf 999913476552523798) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 1026922978548154426) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 8043744282121173909550) (lf 12819325087) (lf 12819325087)) (node (lf 1892579) (lf 1022413883576811558) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 122059750637648) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3440987) (lf 17181687996) (lf 1204359)) (node (lf 125905424130211) (lf 1135033558995271782) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107521035) (lf 963872582892437562) (lf 6107521035) (lf 6107521035)) (node (lf 8389500973) (lf 936836692819181580) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 86864371630087) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 1134993975838097438) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569875) (lf 9371972927815693402198) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1044957168870948878) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 963865986829303854) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12013854871) (lf 981902372551442476) (lf 12013854871) (lf 12013854871)) (node (lf 104576584816600607743361050) (lf 124809469132820) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358756543) (lf 140750106083354) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805747853) (lf 1026932874152804428) (lf 10805747853) (lf 10805747853)) (node (lf 4765294659) (lf 1144009971320422446) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1022435874480783408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 140750106165284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1220741) (lf 3457381) (lf 140752388145222) (lf 1220741)) (node (lf 15503532199) (lf 963857187447603230) (lf 15503532199) (lf 15503532199)) (node (lf 100344237589254090412032012) (lf 1144016568390189114) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2089199) (lf 1153029266142167052) (lf 2089199) (lf 2089199))) (node (node (lf 81604190059559036492267526) (lf 1026907583170199557) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 1035914783767707678) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443285653) (lf 9371981942711529554020) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 990895282047385620) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 1144009971924451374) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 1144040757645852716) (lf 8120639513) (lf 8120639513)) (node (lf 8389369933) (lf 1022424877887946778) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 972874287273410608) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 125353251864654) (lf 17044242358287) (lf 17044242358287)) (node (lf 13758963909) (lf 112158239719476) (lf 13758963909) (lf 13758963909)) (node (lf 9076843046387410583718) (lf 108864268427334) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506485) (lf 855787295105073200) (lf 3506485) (lf 3506485)))) (node (node (node (lf 598033) (lf 3359091) (lf 598033) (lf 598033)) (node (lf 7046897705) (lf 9297942726354516951070) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 1026932873280389196) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248886961) (lf 855771899660582926) (lf 17248886961) (lf 17248886961))) (node (node (lf 3288473613) (lf 8925904940) (lf 3288473613) (lf 3288473613)) (node (lf 3288702993) (lf 102258474123308) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748119) (lf 1022408384273760268) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 936836693490270230) (lf 1024123) (lf 1024123))) (node (node (lf 14563877013) (lf 8053489671) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 8412553062806469427246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943790294) (lf 15235530912) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211535) (lf 14899708064) (lf 3211535) (lf 3211535))) (node (node (lf 122606352326799) (lf 1026938369496236039) (lf 122606352326799) (lf 122606352326799)) (node (lf 127008023044291) (lf 1026940568519524404) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241481) (lf 1022431477776384068) (lf 15638241481) (lf 15638241481)) (node (lf 3195205) (lf 855787295641944120) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 990896384243367998) (lf 155659)) (node (lf 11476967587) (lf 1035953267681312868) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 9298077849736501100602) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1044959922884509788) (lf 1958091) (lf 1958091))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 9371783745845017919518) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 126451891093582) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 8117423154432903200782) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 139646903238700) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 981896874993221676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8120901705) (lf 1022425976594284558) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345131196) (lf 1153042460952985622) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102815008776331) (lf 102262634921991) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866527) (lf 9298122879135705120814) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 1022431475763118118) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 122060555944028) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3244381) (lf 140752388079678) (lf 1335435)) (node (lf 125355399856260) (lf 138547391594616) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 8486484160886587736122) (lf 14698504387) (lf 14698504387)) (node (lf 1941709) (lf 8117306059743079727116) (lf 1941709) (lf 1941709))) (node (node (lf 9887652990688889487364) (lf 86864908500997) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637770743823) (lf 963857189729648670) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832787653) (lf 1135024762164019286) (lf 14832787653) (lf 14832787653)) (node (lf 8389599349) (lf 1153006176934510612) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220755) (lf 1026916379263352837) (lf 1220755) (lf 1220755)) (node (lf 855785096216887446) (lf 1144031961552699436) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610379350171) (lf 1022408384944848918) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445881521099197104318) (lf 103365100175396) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14832377997) (lf 112159112495180) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 963872580610506804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427854647335) (lf 140754334122032) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375405) (lf 8560280132286187012132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3424615) (lf 1044957173300133968) (lf 122887)) (node (lf 15503581351) (lf 86869472018462) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 112158239735884) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 720657313769357326) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044522893318) (lf 1035914784774340638) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403384938639) (lf 1144001175227400222) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070428668052) (lf 1135033558257041510) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783975) (lf 999913476418306068) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910037) (lf 8926117940) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 837765192095268910) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810651) (lf 124805711134758) (lf 1810651) (lf 1810651)) (node (lf 3211529) (lf 855785095008075832) (lf 3211529) (lf 3211529))) (node (node (lf 1288046537603203086) (lf 8926462030) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8412634141899923931268) (lf 119852807864372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 118759873077336) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440955) (lf 999903582692556848) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014184452) (lf 3506547) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 86866653511710) (lf 15637749927) (lf 15637749927)) (node (lf 12322785372643846045710) (lf 9371981929517390020684) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1153052362330144944) (lf 990879888481943566) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10805715087) (lf 102263641554988) (lf 10805715087) (lf 10805715087)) (node (lf 97318457376912) (lf 119852807651372) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804250415303) (lf 124807187365900) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 1044923084547358742) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 139646432870405) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9371783754641110941742) (lf 1564735) (lf 1564735)) (node (lf 139652943757470) (lf 1022413883442593828) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326223) (lf 936853186835775550) (lf 3326223) (lf 3326223))) (node (node (lf 122606218076311) (lf 117655797940231) (lf 122606218076311) (lf 122606218076311)) (node (lf 1035945575462789254) (lf 1144034160575987764) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893027) (lf 1044959921273897028) (lf 893027) (lf 893027)) (node (lf 3342661) (lf 1044938479991849016) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 140750643232836) (lf 548883)) (node (lf 1351717) (lf 1135032459483644004) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 1026922976333381690) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 17181925598) (lf 2056395) (lf 2056395))) (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (node (lf 12550758539) (lf 918821193455861790) (lf 12550758539) (lf 12550758539)) (node (lf 1761491) (lf 8412697199984778100822) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 1153029266276384782) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 95666571739182) (lf 10403111059) (lf 10403111059)) (node (lf 12416606359) (lf 1135019264605519916) (lf 12416606359) (lf 12416606359)) (node (lf 14564384921) (lf 140752723230734) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 891800697484918810) (lf 2089087) (lf 2089087))) (node (node (lf 10805797005) (lf 1144016568994218042) (lf 10805797005) (lf 10805797005)) (node (lf 140200551768223) (lf 9298140893534214635566) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132933) (lf 140752723427366) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178789) (lf 846773497975144484) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1153042464039993412) (lf 1597603)) (node (lf 56628003266595) (lf 139647037456504) (lf 56628003266595) (lf 56628003266595)) (node (lf 42336231399437) (lf 8486529196882861523002) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7674674273965792755724) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 837756401169678366) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169870) (lf 8486484145493424947230) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443482329) (lf 9298185953719744233562) (lf 16443482329) (lf 16443482329)) (node (lf 8389566517) (lf 936836693356052500) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836371475) (lf 1035923580733145134) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974287171734) (lf 1135026961187029036) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224371956933029675162) (lf 1022424877619511318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 140748495519780) (lf 3162371) (lf 3162371))) (node (node (lf 14832607373) (lf 1144026463994478597) (lf 14832607373) (lf 14832607373)) (node (lf 97926681079912863791333380) (lf 102262634922036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 1022425979412856888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359023) (lf 1153022670817132582) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3342697) (lf 140752388292696) (lf 1171591)) (node (lf 3288670247) (lf 6862972508620426952734) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 8412679180088710447180) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936145) (lf 8117243010447808053262) (lf 17248936145) (lf 17248936145))) (node (node (lf 711647915559436422) (lf 86870479274014) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781442908838841073806) (lf 918829986595848236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 15235022971) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 720660612841160726) (lf 2023655) (lf 2023655))) (node (node (lf 5972893717) (lf 119855693643828) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 981880382318608430) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353229) (lf 15235252384) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 972878685319921720) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615255) (lf 138547525812302) (lf 88521357615255) (lf 88521357615255)) (node (lf 47834057990211) (lf 138546787237940) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500738633) (lf 14899708003) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 1153030368069730352) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3408249) (lf 1646727) (lf 1646727)) (node (lf 12416589993) (lf 1035914782559338526) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 981902372551442510) (lf 1712209) (lf 1712209)) (node (lf 1153051262549885104) (lf 1153011674090078222) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 11879456909) (lf 117656670355500) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 138546787024940) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 1022431474018287628) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 855787293360242710) (lf 2072701) (lf 2072701))) (node (node (lf 10404224882845061103626) (lf 918836583665713159) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228243487) (lf 9298077843139431333934) (lf 4228243487) (lf 4228243487)) (node (lf 23623073872) (lf 1022424878559035428) (lf 23623073872) (lf 23623073872)) (node (lf 3277077) (lf 140750240350270) (lf 3277077) (lf 3277077))) (node (node (lf 122608365592727) (lf 1144031962157006934) (lf 122608365592727) (lf 122608365592727)) (node (lf 5436416071) (lf 126451891093556) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 124809469542470) (lf 909387) (lf 909387)) (node (lf 3293511) (lf 8117450199120411656248) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 140751448539216) (lf 1204357)) (node (lf 55528894341157) (lf 1144039658738401380) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302231115) (lf 1144016568389845050) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 1153002877862707212) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786292772) (lf 981871586225799198) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698602707) (lf 9371927891819419615318) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 999917874062229518) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 95666437734446) (lf 14161240211) (lf 14161240211)) (node (lf 12416508055) (lf 125351037091884) (lf 12416508055) (lf 12416508055)) (node (lf 51133398212635) (lf 124807187431444) (lf 51133398212635) (lf 51133398212635)) (node (lf 1720444884832075838) (lf 140748227035162) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12684845205) (lf 963882476215304199) (lf 12684845205) (lf 12684845205)) (node (lf 21475344440) (lf 9371972905825460846638) (lf 21475344440) (lf 21475344440)) (node (lf 130307497435301) (lf 124807187660848) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 8117396144929766834212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3539297) (lf 1153040265150922822) (lf 172037)) (node (lf 10847144907794660253702) (lf 86864908615710) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132727140365) (lf 1035930176930496570) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 936852085981970444) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 86870478929950) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 8486529181489698734110) (lf 105015240155307) (lf 105015240155307)) (node (lf 16443449493) (lf 9371981937213971415130) (lf 16443449493) (lf 16443449493)) (node (lf 2007269) (lf 1153011674492731412) (lf 2007269) (lf 2007269))) (node (node (lf 10256777031044682629126) (lf 95666572296238) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3825639449) (lf 1135032458745249836) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 1044959918186889238) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 828759099197292592) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853200012) (lf 117656670355534) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13490495683) (lf 963882476215304244) (lf 13490495683) (lf 13490495683)) (node (lf 135805189808295) (lf 140752723574840) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375413) (lf 1153042462026727462) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3457387) (lf 204807) (lf 204807)) (node (lf 3825541157) (lf 8043564129339985739806) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 8486484170782192386124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248919761) (lf 8117261024846317568014) (lf 17248919761) (lf 17248919761))) (node (node (lf 1187857) (lf 1144001175831429150) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1026916379263352876) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788950) (lf 1022399588180606988) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466164280) (lf 828750302433181718) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393367) (lf 125351036878855) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276715) (lf 7527109347266800336942) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612375) (lf 124807858618438) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260685) (lf 140749837697080) (lf 3260685) (lf 3260685))) (node (node (lf 88521357582479) (lf 981902375437156438) (lf 88521357582479) (lf 88521357582479)) (node (lf 98530627489893313900199942) (lf 1035945568885194804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757367775272) (lf 17181925564) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473729) (lf 1153040263674527792) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646725) (lf 3506553) (lf 1646725) (lf 1646725)) (node (lf 3154485291) (lf 7527109338470707314718) (lf 3154485291) (lf 3154485291)) (node (lf 5436465225) (lf 1135024762163740750) (lf 5436465225) (lf 5436465225)) (node (lf 958515) (lf 999895883829346318) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 125353386082348) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 963872580610506796) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 1044959917515800588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065756252) (lf 7674728322658879438870) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12550660251) (lf 102263641718842) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705583) (lf 1026916379263615022) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 1022438072698765348) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 990900780410830918) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843072142) (lf 119855693889626) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5973286981) (lf 139646433427508) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 1022435876628267088) (lf 614443) (lf 614443)) (node (lf 3359055) (lf 8117504242315940200504) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 891817192441036862) (lf 90119)) (node (lf 1335331) (lf 1144034161046044762) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 8412634134196832010298) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707))) (node (node (lf 1646745) (lf 3391869) (lf 1646745) (lf 1646745)) (node (lf 3959808043) (lf 8486340030305348829214) (lf 3959808043) (lf 3959808043)) (node (lf 14027432137) (lf 1035953265466703950) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 1153022669206519822) (lf 811059) (lf 811059))) (node (node (lf 5570207763) (lf 138547391594540) (lf 5570207763) (lf 5570207763)) (node (lf 11363446580124630417428) (lf 1135009369000722476) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777753) (lf 1022408384407977998) (lf 1777753) (lf 1777753)) (node (lf 141304224522429) (lf 1153035863883120662) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111115) (lf 1026922978682372154) (lf 14698111115) (lf 14698111115)) (node (lf 17114325179) (lf 8412679163596036030510) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 1022418281623388198) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 140751448309840) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3473755) (lf 140753059151976) (lf 1335431)) (node (lf 92370051022980) (lf 1144040758115811430) (lf 92370051022980) (lf 92370051022980)) (node (lf 13758980291) (lf 9298122885732774887482) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 990879888347725836) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 86870478651422) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 1144001175227056158) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832836819) (lf 1035945570093285462) (lf 14832836819) (lf 14832836819)) (node (lf 1728691) (lf 140752387686414) (lf 1728691) (lf 1728691))) (node (node (lf 1243022085866012676) (lf 981880385204600878) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819161239) (lf 1026938369496236076) (lf 12819161239) (lf 12819161239)) (node (lf 12765696388194831515674) (lf 140752723279892) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099734106334) (lf 8117423161029972967450) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684894357) (lf 1026932874287022156) (lf 12684894357) (lf 12684894357)) (node (lf 13356277955) (lf 9372080992216517935150) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1022438073504071728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 999903581887250468) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1351813) (lf 3506533) (lf 999917878491414608) (lf 1351813)) (node (lf 11745419427) (lf 981871586225520670) (lf 11745419427) (lf 11745419427)) (node (lf 100344827939109294114947084) (lf 9372080998813587701818) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958063) (lf 1153035863212032012) (lf 1958063) (lf 1958063))) (node (node (lf 81605370651179753903570950) (lf 1026907585385365534) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131404458762415) (lf 9298194927933650157598) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269854691524) (lf 1135032458745413732) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523800679) (lf 140750106034196) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429708439) (lf 102263507337268) (lf 14429708439) (lf 14429708439)) (node (lf 12416516248) (lf 138546787581996) (lf 12416516248) (lf 12416516248)) (node (lf 1567320846287716428) (lf 1022425977399590938) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3547567) (lf 990888685782925360) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870935) (lf 125353386082382) (lf 34636696870935) (lf 34636696870935)) (node (lf 125907840344261) (lf 1135019264605519924) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 124807858847814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 972880885416919088) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335897) (lf 3391859) (lf 335897) (lf 335897)) (node (lf 11342766245) (lf 9371729702649489375262) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 9298185946023162839116) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638077617) (lf 891800696679612430) (lf 15638077617) (lf 15638077617))) (node (node (lf 5435957261) (lf 3490021383) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 112155286732844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 1022413881831981068) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040507) (lf 972865490509299734) (lf 1040507) (lf 1040507))) (node (node (lf 12416458905) (lf 9060679732) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 8486340039101441851438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610177982622) (lf 127558583844968) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244303) (lf 127555966599272) (lf 3244303) (lf 3244303))) (node (node (lf 122608365609119) (lf 1026938371845161046) (lf 122608365609119) (lf 122608365609119)) (node (lf 963880284776317062) (lf 1035947767908483124) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241449) (lf 1022435875822960708) (lf 15638241449) (lf 15638241449)) (node (lf 3227973) (lf 891816092660973624) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 140750240579646) (lf 286731)) (node (lf 12013838499) (lf 125353252028516) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 9371864826031473524794) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 140754334482524) (lf 1958059) (lf 1958059))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 918821190637289502) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 1135033558256894030) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 999903580410855438) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 139646432804871) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1026932871938015276) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120901657) (lf 1022438071222370318) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 140752387751958) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120409073901723) (lf 102263642062906) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 9371909855430677545006) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280644) (lf 1022435873809694758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359007) (lf 140752253616220) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8117459212916736180292) (lf 1597579)) (node (lf 125355601207428) (lf 138547525812344) (lf 125355601207428) (lf 125355601207428)) (node (lf 14698504331) (lf 981886981401952314) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 1153018271025725452) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797105876965343236) (lf 86870344499230) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 9298122870339612098590) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832787605) (lf 1144031961552978006) (lf 14832787605) (lf 14832787605)) (node (lf 8121131109) (lf 828750302298963988) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253525) (lf 1026916381478387758) (lf 1253525) (lf 1253525)) (node (lf 1107989974287270054) (lf 1026940568519524396) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610245066907) (lf 1022413882503069718) (lf 122610245066907) (lf 122610245066907)) (node (lf 9408965512754617893054) (lf 891802896910827556) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832607393) (lf 112159246712908) (lf 14832607393) (lf 14832607393)) (node (lf 1613893) (lf 981886979388424244) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 103366441852984) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391789) (lf 1153042461892509732) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3457383) (lf 140752388227152) (lf 188423)) (node (lf 8486285992611741450374) (lf 1134993975837818910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 1135019264605536332) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248936169) (lf 999880490666328078) (lf 17248936169) (lf 17248936169))) (node (node (lf 96217938927759) (lf 86869471903749) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 9372080983420424912926) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269451923604) (lf 1144040757646000230) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17114783959) (lf 1153040261795479572) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 9060335668) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957909018) (lf 918829986595897390) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766861) (lf 124806382223408) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227913) (lf 882806692772347960) (lf 3227913) (lf 3227913))) (node (node (lf 1288063580369010710) (lf 8053702663) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1630279) (lf 125351037091892) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 124809066807384) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473723) (lf 1153025970023153712) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3539315) (lf 1187975) (lf 1187975)) (node (lf 11879653541) (lf 963857187447668766) (lf 11879653541) (lf 11879653541)) (node (lf 100949364581849158054887438) (lf 1135019264605880396) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1071986469257216176) (lf 122056529264654) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 11879456911) (lf 112159112134700) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 125351036878892) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1022421578413490188) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 140748227002390) (lf 2089211) (lf 2089211))) (node (node (lf 50031738740763) (lf 139646903238708) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 7896125293534955274286) (lf 4228341807) (lf 4228341807)) (node (lf 6241853521) (lf 1022418281489170468) (lf 6241853521) (lf 6241853521)) (node (lf 3178773) (lf 972881983854805054) (lf 3178773) (lf 3178773))) (node (node (lf 122606218076303) (lf 117656804851798) (lf 122606218076303) (lf 122606218076303)) (node (lf 1035945575395639430) (lf 125352379449396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893003) (lf 140752723673156) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 140750106329144) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 140750777450566) (lf 548899)) (node (lf 55528894275619) (lf 1144039658134208517) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077641) (lf 1035930175722340410) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 140753059471464) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 837765199679471754) (lf 9298077834343338311710) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1794259) (lf 8486484176279750525014) (lf 1794259) (lf 1794259)) (node (lf 2023651) (lf 1153030365788028942) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 837765197128482862) (lf 12013723795) (lf 12013723795)) (node (lf 12819308711) (lf 1144026463994478636) (lf 12819308711) (lf 12819308711)) (node (lf 119311374549144) (lf 140754333843470) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884832141422) (lf 972865490777735194) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684894363) (lf 112159112151116) (lf 12684894363) (lf 12684894363)) (node (lf 1144019321196232862) (lf 9371927869829187059758) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307766132901) (lf 140754334040102) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 7010555471708161441828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 140752388128836) (lf 7158066364012550996100)) (node (lf 10846892702916925472774) (lf 1144052852743716988) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132458688525) (lf 1026922977675739194) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735143) (lf 8117396131735627300876) (lf 8523735143) (lf 8523735143))) (node (node (lf 13758472331) (lf 918821194328277022) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122137102) (lf 981871588239163422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832836757) (lf 9371972930014716657754) (lf 14832836757) (lf 14832836757)) (node (lf 7852564533) (lf 990879888884596756) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256524826167014998022) (lf 1035923580867362862) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989973884518550) (lf 1144034160575987756) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224371956933029609626) (lf 1022425977131155478) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 103365234393126) (lf 3195139) (lf 3195139))) (node (node (lf 846764701211852940) (lf 1144026464464650316) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11953940559313576148996) (lf 1135009369000722484) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 1022431476971077688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457327) (lf 140750106181670) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3359083) (lf 140752388325468) (lf 1237127)) (node (lf 3825541159) (lf 7527055295275178770462) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 963882478497087564) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040730801) (lf 999881590177972238) (lf 16040730801) (lf 16040730801))) (node (node (lf 783705509597364358) (lf 1134993976442454046) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 95662746484780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 47834326425623) (lf 16845865059) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023639) (lf 8117261029244364079126) (lf 2023639) (lf 2023639))) (node (node (lf 5973155865) (lf 119855827861556) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559979) (lf 95665565106222) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810637) (lf 16845865120) (lf 1810637) (lf 1810637)) (node (lf 3178765) (lf 990893083829436472) (lf 3178765) (lf 3178765))) (node (node (lf 88521357615247) (lf 139646903238734) (lf 88521357615247) (lf 88521357615247)) (node (lf 56630151012419) (lf 139646433083444) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500738601) (lf 127555966140515) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375425) (lf 999913478297354288) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1187973) (lf 3424633) (lf 1187973) (lf 1187973)) (node (lf 15637815465) (lf 86869472083998) (lf 15637815465) (lf 15637815465)) (node (lf 44535523156041) (lf 1026938369496236110) (lf 44535523156041) (lf 44535523156041)) (node (lf 974965) (lf 1153012773601722382) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 117656804573228) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 139646432870444) (lf 3959840803) (lf 3959840803)) (node (lf 135804653068439) (lf 1022435872064864268) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329366109) (lf 990895282181603350) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404368998033136959498) (lf 918836587625283642) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8523341871) (lf 9371864819434403758126) (lf 8523341871) (lf 8523341871)) (node (lf 23623041104) (lf 1022425978070679588) (lf 23623041104) (lf 23623041104)) (node (lf 3293461) (lf 936856485370658884) (lf 3293461) (lf 3293461))) (node (node (lf 7010483411371519295630) (lf 1026940570734198874) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5973286983) (lf 1135033558256894004) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 1044959921408114758) (lf 909355) (lf 909355)) (node (lf 3342663) (lf 7969885253729721565240) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 140751985410136) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 126452763656294) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 8043744288718243676218) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 1153003977374351372) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 11068532859376786292748) (lf 1026907583170592798) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14430134467) (lf 8486529212276024311894) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 1153040261392826382) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 95662746484743) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577405079) (lf 8053702700) (lf 16577405079) (lf 16577405079)) (node (lf 12765696388745191374922) (lf 1022424877485293588) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14093884496544902529086) (lf 7969786158045244817434) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684845197) (lf 963882479503720524) (lf 12684845197) (lf 12684845197)) (node (lf 21475344432) (lf 9298194936729743179822) (lf 21475344432) (lf 21475344432)) (node (lf 9003074085041039229124) (lf 1022424879364341808) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326245) (lf 999900283352317988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 303109) (lf 3375461) (lf 999920076843614278) (lf 303109)) (node (lf 10847144907794593103878) (lf 837756396002181150) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458639373) (lf 9298194943326812946490) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 990895281510514700) (lf 8523735087) (lf 8523735087))) (node (node (lf 43432789811215) (lf 963857190736281630) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510351) (lf 1026907584512950302) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443482309) (lf 1135026961187274842) (lf 16443482309) (lf 16443482309)) (node (lf 2023543) (lf 1153018271562596372) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 1135002772535476270) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 1144039658134208556) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 124805308432410) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 103365905481776) (lf 3416479) (lf 3416479))) (node (node (lf 990895282450497676) (lf 117656804573262) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13758931139) (lf 981896874993221684) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 104466221916222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391797) (lf 140752387883046) (lf 3391797) (lf 3391797)))) (node (node (node (lf 204805) (lf 3506539) (lf 204805) (lf 204805)) (node (lf 7046766629) (lf 8412499010814847860766) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 981896877006602316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919729) (lf 747685508603494414) (lf 17248919729) (lf 17248919729))) (node (node (lf 1140973581) (lf 95666437472300) (lf 1140973581) (lf 1140973581)) (node (lf 26941189365801) (lf 95665565057068) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511405016791359471638) (lf 1022401787203895308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466033208) (lf 103364831658006) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877015) (lf 126452763508788) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 837765193437495342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245099679) (lf 124808529707088) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293453) (lf 104466222415934) (lf 3293453) (lf 3293453))) (node (node (lf 105014166282391) (lf 981902372551442439) (lf 105014166282391) (lf 105014166282391)) (node (lf 98531217785703672605851654) (lf 117655797940276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 1022424880303865918) (lf 15638257893) (lf 15638257893)) (node (lf 3522881) (lf 1153042462697816112) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253521) (lf 3539321) (lf 1253521) (lf 1253521)) (node (lf 3020251171) (lf 837756397344473118) (lf 3020251171) (lf 3020251171)) (node (lf 5436465169) (lf 1144031961552699470) (lf 5436465169) (lf 5436465169)) (node (lf 974947) (lf 1153018271159943182) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 126452763508780) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 981886979388424236) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 140752723214348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065690716) (lf 7674737329858134196246) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14698143899) (lf 963872580610506759) (lf 14698143899) (lf 14698143899)) (node (lf 69823216705567) (lf 1035923578652573742) (lf 69823216705567) (lf 69823216705567)) (node (lf 811075) (lf 124809469263908) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 122059079548998) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140077751713934) (lf 119854821228551) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047028805) (lf 1144052852273938484) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 1022438075651555408) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408207) (lf 1153035866164822072) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 936853188714823742) (lf 155655)) (node (lf 2617548835) (lf 1144034161180262490) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 8486421110491804434490) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 140751984681048) (lf 1941675) (lf 1941675))) (node (node (lf 1646761) (lf 3416479) (lf 1646761) (lf 1646761)) (node (lf 3959775267) (lf 837756400163045406) (lf 3959775267) (lf 3959775267)) (node (lf 14027432081) (lf 125352379449422) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 855787292823371790) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 138547525812268) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741530148) (lf 1144016568389681196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5973401673) (lf 103363623280654) (lf 5973401673) (lf 5973401673)) (node (lf 139104664395965) (lf 1153040261929697302) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698373275) (lf 1035930175722176519) (lf 14698373275) (lf 14698373275)) (node (lf 105015911243935) (lf 8486466139891008454702) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 103365233893414) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 122060287508568) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3490139) (lf 999920076306743358) (lf 1597575)) (node (lf 1026913085091496068) (lf 1144040758250029158) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698520779) (lf 9371909862027747311674) (lf 14698520779) (lf 14698520779)) (node (lf 1941733) (lf 140748226920460) (lf 1941733) (lf 1941733))) (node (node (lf 7453250302387237781643) (lf 783713199668314119) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 8412679154799943008286) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 9298194958719975735382) (lf 14564352197) (lf 14564352197)) (node (lf 9224480056518695862450) (lf 1153049057485979662) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1243022086067363844) (lf 981880382318559239) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16577454231) (lf 117655797940268) (lf 16577454231) (lf 16577454231)) (node (lf 122610379350227) (lf 124805308399638) (lf 122610379350227) (lf 122610379350227)) (node (lf 9445881521099734106302) (lf 140752387784730) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14832378005) (lf 1035940073407561804) (lf 14832378005) (lf 14832378005)) (node (lf 13624729795) (lf 918836583665713204) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 124809469362224) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 7674728330355460833316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1613957) (lf 3539301) (lf 999920077514702928) (lf 1613957)) (node (lf 127005338427555) (lf 1026907583170314270) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939107644646129676) (lf 963882476215320652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 1153042460281896972) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723237347941498886) (lf 1026907583170199559) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 9371981904228622581790) (lf 131403519221903) (lf 131403519221903)) (node (lf 990910679371776148) (lf 1144039658134372452) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523800663) (lf 999903580813508628) (lf 8523800663) (lf 8523800663))) (node (node (lf 7895918115861830975622) (lf 102263641554996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 139646433427500) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1044959918455324698) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 140749300826160) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870927) (lf 126452763508814) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369576645) (lf 1144026463994478644) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 114361826566224) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 140750106263600) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598041) (lf 3424627) (lf 598041) (lf 598041)) (node (lf 11879653543) (lf 837756396002246686) (lf 11879653543) (lf 11879653543)) (node (lf 61028197523471) (lf 9371972922318135263308) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248690353) (lf 936836692953399310) (lf 17248690353) (lf 17248690353))) (node (node (lf 5436219409) (lf 9060122668) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 5234917420) (lf 11879702697) (lf 11879702697)) (node (lf 135804653084887) (lf 1022418279878557708) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007707) (lf 990879889018814486) (lf 1007707) (lf 1007707))) (node (node (lf 14563942553) (lf 138547391594548) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 837765196256067630) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530088606) (lf 17181728928) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260687) (lf 17181409440) (lf 3260687) (lf 3260687))) (node (node (lf 87421577519247) (lf 1035945571099918422) (lf 87421577519247) (lf 87421577519247)) (node (lf 1035937878814244998) (lf 119854821228596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1049465172316979368) (lf 1022438074846249028) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260741) (lf 936852088934760504) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 936856487249707076) (lf 548875)) (node (lf 11476983971) (lf 125352379449351) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 963872580610670650) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 127558584352872) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 7896125284738862252062) (lf 11745452171) (lf 11745452171)) (node (lf 6107586627) (lf 138546787582030) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 1153025967741452302) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 139647037456428) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 1035940071326973996) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12691900403601495359512) (lf 124809469083662) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445872513899808129212) (lf 747685509408800794) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618172539877081226) (lf 1135009369000722439) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325167) (lf 8412697177994545545262) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 124809469280294) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408159) (lf 17181687968) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8117504248913009967172) (lf 1335443)) (node (lf 1368103) (lf 139646903238776) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 9298140900131284402234) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676941) (lf 846777894411108364) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 86864908500999) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91276186993368266130636814) (lf 9371909846634584522782) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14161584277) (lf 9372081014206750490710) (lf 14161584277) (lf 14161584277)) (node (lf 8121131061) (lf 103364831641620) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 1026916379263352839) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270038) (lf 1035947767908483116) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245001371) (lf 1022418280549646358) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067261) (lf 990882088713158692) (lf 17249067261) (lf 17249067261))) (node (node (lf 12684796045) (lf 1135019265209892940) (lf 12684796045) (lf 12684796045)) (node (lf 55530505183301) (lf 1026922976333217844) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 124807187726392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 1153018272770555942) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3211625) (lf 1153049061915164752) (lf 319495)) (node (lf 1384489) (lf 1144001175226777630) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1144026463994495052) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927441) (lf 1153002877996924942) (lf 16040927441) (lf 16040927441))) (node (node (lf 96217938911371) (lf 86870345056286) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 95661001654316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269854576788) (lf 9372081023002843512934) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2089207) (lf 1153042460818767892) (lf 2089207) (lf 2089207))) (node (node (lf 5972893719) (lf 117656670355508) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957843482) (lf 95662746533934) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853197) (lf 124806919094328) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 891813892027105336) (lf 3260681) (lf 3260681))) (node (node (lf 1288063580369010702) (lf 9060679758) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 56630151028807) (lf 126450682937396) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 120958896332892) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506491) (lf 1153029268558086192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3252619) (lf 1253511) (lf 1253511)) (node (lf 12416524453) (lf 981871586225586206) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551566) (lf 1144026463994839116) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1153052362329948336) (lf 1044923084010487822) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14026940559) (lf 8926117932) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 126450682724396) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 1022424876948422668) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056411) (lf 1153018271696814102) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707987) (lf 139646432870407) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341791) (lf 8043699246124900122670) (lf 4228341791) (lf 4228341791)) (node (lf 193520221225040) (lf 103365099675684) (lf 193520221225040) (lf 193520221225040)) (node (lf 3195157) (lf 990896382364319806) (lf 3195157) (lf 3195157))) (node (node (lf 122608365592731) (lf 1135024762768031830) (lf 122608365592731) (lf 122608365592731)) (node (lf 1646665) (lf 1135032458745249844) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1022431477910601798) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 999903583229427768) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 990906279848018000) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1144039658604183652) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638143177) (lf 102262635085882) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 140754334580840) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 9371864810638310735902) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 981902374564741206) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 8117504219226196017166) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 837765197262700590) (lf 14161207443) (lf 14161207443)) (node (lf 12819308695) (lf 117653516173356) (lf 12819308695) (lf 12819308695)) (node (lf 1794139) (lf 124805308383252) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 122056529362970) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832378011) (lf 112159246368844) (lf 14832378011) (lf 14832378011)) (node (lf 4228325425) (lf 1026916380605972526) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644005) (lf 1022418282294476848) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227941) (lf 1153018272636338212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3490145) (lf 999913479773749318) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1144052852877934716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140421) (lf 9298185936127558189114) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927759) (lf 855787292689154060) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758505101) (lf 918821194462494750) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943849737030778894) (lf 9298140884738121613342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443449541) (lf 1035947769116541018) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 122056529313812) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517438318590189256710) (lf 95666438078510) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 1035953265466703916) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 1022431474689376278) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227907) (lf 891803996422455334) (lf 3227907) (lf 3227907))) (node (node (lf 990879889287708812) (lf 1144026463994478599) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11953940561512599404548) (lf 1144016568389681204) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608413863) (lf 122058139525176) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244337) (lf 999903582021468198) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3391851) (lf 1153049062720471132) (lf 1368199)) (node (lf 7046766631) (lf 783713201815928862) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 9298122895628379537484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919785) (lf 1153003977508569102) (lf 17248919785) (lf 17248919785))) (node (node (lf 783713206245908614) (lf 1134993976576671774) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715618958) (lf 963865983540641836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426780905495) (lf 127558583541864) (lf 65426780905495) (lf 65426780905495)) (node (lf 66527500640313) (lf 1153006177068728342) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893333) (lf 125351036878853) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 1135002771930906670) (lf 105016045559963) (lf 105016045559963)) (node (lf 2072797) (lf 124807321747518) (lf 2072797) (lf 2072797)) (node (lf 3195149) (lf 122058140024888) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282395) (lf 139646433083399) (lf 105014166282395) (lf 105014166282395)) (node (lf 56630687883331) (lf 981902372551442484) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282128667113555558440) (lf 127558584074344) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408193) (lf 1153035865627951152) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253509) (lf 3449251) (lf 1253509) (lf 1253509)) (node (lf 15637881001) (lf 1134993975837884446) (lf 15637881001) (lf 15637881001)) (node (lf 5436465229) (lf 1035945568885194830) (lf 5436465229) (lf 5436465229)) (node (lf 958563) (lf 7010555459613533536270) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 119855693643820) (lf 11879587985) (lf 11879587985)) (node (lf 3959840787) (lf 918836583665713196) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 1022438071088152588) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347548) (lf 140750106050582) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579283) (lf 102263507501114) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 963865983540903982) (lf 8523341855) (lf 8523341855)) (node (lf 1859683) (lf 1022431475628900388) (lf 1859683) (lf 1859683)) (node (lf 3326229) (lf 990899680899203140) (lf 3326229) (lf 3326229))) (node (node (lf 8191075032088930599054) (lf 1026940570868416602) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7047028807) (lf 1144040757645852724) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 140752723689542) (lf 811083) (lf 811083)) (node (lf 3457357) (lf 999907981276004408) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 122060556173404) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 126452897874022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 8412679170193105797178) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 828750301762093068) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 9060335621) (lf 11476787339) (lf 11476787339)) (node (lf 11068532857727317475340) (lf 1035914782559551518) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 1026938370838528086) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 999920073085517838) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 95666571952174) (lf 1220629) (lf 1220629)) (node (lf 12819259559) (lf 138546787237932) (lf 12819259559) (lf 12819259559)) (node (lf 12765696388745191374874) (lf 1022425976996937748) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304358953183) (lf 1153018271965249562) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14832328845) (lf 981896877879017548) (lf 14832328845) (lf 14832328845)) (node (lf 21475295280) (lf 9371981913024715604014) (lf 21475295280) (lf 21475295280)) (node (lf 9003074085041039229092) (lf 1022425978875985968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 855787294299766820) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3391845) (lf 1153042464174211142) (lf 565253)) (node (lf 11745435815) (lf 918821190502809630) (lf 11745435815) (lf 11745435815)) (node (lf 59929625468941) (lf 9371981919621785370682) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 140750105968652) (lf 7449731119) (lf 7449731119))) (node (node (lf 25840603750411) (lf 981871589111578654) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015240155303) (lf 9298185920734395400222) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832672917) (lf 1144034160576233562) (lf 14832672917) (lf 14832672917)) (node (lf 8523817079) (lf 1153022669609173012) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546515) (lf 1135002772669693998) (lf 10671546515) (lf 10671546515)) (node (lf 66524279119897) (lf 126451891093548) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369947) (lf 103364428587034) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 855780696961564720) (lf 3449251) (lf 3449251))) (node (node (lf 990895282853150860) (lf 119855693643854) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125907840311491) (lf 1026932871938015284) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 107764756799556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 7010591507102250238000) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204817) (lf 3285391) (lf 204817) (lf 204817)) (node (lf 3825606697) (lf 8486285987109820284958) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 9298140910026889052236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906513073) (lf 828750301896310798) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288473615) (lf 95666571690028) (lf 3288473615) (lf 3288473615)) (node (lf 3288719405) (lf 1135002771930857516) (lf 3288719405) (lf 3288719405)) (node (lf 122610110882003) (lf 124805308317708) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543862660726840) (lf 855771900197453846) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805780629) (lf 126452897726516) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 7896044228741662457902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612319) (lf 124809066578008) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326221) (lf 108864268927046) (lf 3326221) (lf 3326221))) (node (node (lf 122606352326807) (lf 981902375571374166) (lf 122606352326807) (lf 122606352326807)) (node (lf 98531217821732469624815622) (lf 1135024762163740724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 1022431477373730878) (lf 15638257865) (lf 15638257865)) (node (lf 3547567) (lf 140752387964976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 3187075) (lf 1384593) (lf 1384593)) (node (lf 3959791659) (lf 7896044219945569435678) (lf 3959791659) (lf 3959791659)) (node (lf 5436448841) (lf 1026940568519524430) (lf 5436448841) (lf 5436448841)) (node (lf 974931) (lf 846777894545326094) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 126452897726508) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1026922976333217836) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 1022398488803180558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347548) (lf 999907978994302998) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627475) (lf 963872583899070522) (lf 12550627475) (lf 12550627475)) (node (lf 69823216607263) (lf 95665565319214) (lf 69823216607263) (lf 69823216607263)) (node (lf 811043) (lf 1044959919126413348) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 140750777221190) (lf 3277079) (lf 3277079))) (node (node (lf 10805829785) (lf 119855828107354) (lf 10805829785) (lf 10805829785)) (node (lf 5973352521) (lf 918836583800078394) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 124809469624400) (lf 1958125) (lf 1958125)) (node (lf 3440975) (lf 8560262128882793775160) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 548871) (lf 3244369) (lf 972881985733853246) (lf 548871)) (node (lf 11208532131) (lf 1035953267547095140) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 918836586618650682) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 140752723837016) (lf 1958115) (lf 1958115))) (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959775243) (lf 9297996769550045495326) (lf 3959775243) (lf 3959775243)) (node (lf 114912656949392) (lf 1144039658134208590) (lf 114912656949392) (lf 114912656949392)) (node (lf 111830139851395718072385586) (lf 140750105985038) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3422773267) (lf 139646432804869) (lf 3422773267) (lf 3422773267)) (node (lf 11363716797751741530132) (lf 963882476215304236) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120901719) (lf 1022424877082640398) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345131228) (lf 999920073622388758) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 102815008776339) (lf 102263507845178) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 963865985822670894) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 1022424878693253158) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 140751985180760) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1153042463637340222) (lf 1204363)) (node (lf 1026913085091496068) (lf 138546787581957) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980235) (lf 8412697184591615311930) (lf 13758980235) (lf 13758980235)) (node (lf 2072813) (lf 7674584201973245181964) (lf 2072813) (lf 2072813))) (node (node (lf 1155085) (lf 783713205641134110) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 8486466131094915432478) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564352149) (lf 9371981935014948159574) (lf 14564352149) (lf 14564352149)) (node (lf 2007157) (lf 1153003977911222292) (lf 2007157) (lf 2007157))) (node (node (lf 10268876947) (lf 981880385338818606) (lf 10268876947) (lf 10268876947)) (node (lf 16577257623) (lf 1135024762163740716) (lf 16577257623) (lf 16577257623)) (node (lf 122610379350219) (lf 1022407285433204758) (lf 122610379350219) (lf 122610379350219)) (node (lf 9445881521099733975230) (lf 828752502127525924) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12684894349) (lf 1035940073541779532) (lf 12684894349) (lf 12684894349)) (node (lf 14161600707) (lf 102259816349748) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1044959919931719728) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 1153035864822644772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3359079) (lf 1153042464845299792) (lf 1105927)) (node (lf 15503515811) (lf 1035914782559272990) (lf 15503515811) (lf 15503515811)) (node (lf 100344827939109294114897932) (lf 981896874993238092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 140752387670028) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590043142) (lf 1026907585519583262) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105904783) (lf 1134993975838441502) (lf 105015105904783) (lf 105015105904783)) (node (lf 1098999269854691476) (lf 9372081021903331885156) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986798679) (lf 999907978860085268) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 112159246352436) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 1144052852273938476) (lf 34638576050203) (lf 34638576050203)) (node (lf 16980353243) (lf 124805576917028) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 103366442352696) (lf 3178761) (lf 3178761))) (node (node (lf 34636696838159) (lf 126452897726542) (lf 34636696838159) (lf 34636696838159)) (node (lf 15369609413) (lf 117653516173364) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 124808529936464) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 7969849220534656024624) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598057) (lf 3473779) (lf 598057) (lf 598057)) (node (lf 12416524455) (lf 918821190502875166) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551622) (lf 9298194953222417596492) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1153052362330144976) (lf 972865489972428814) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 9731956877) (lf 102263507337260) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 117653515960364) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881943) (lf 103363489062924) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007675) (lf 122056529330198) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 138547525812276) (lf 14564139161) (lf 14564139161)) (node (lf 16912982202) (lf 9297996778346138517550) (lf 16912982202) (lf 16912982202)) (node (lf 139652943790238) (lf 1022408385884373028) (lf 139652943790238) (lf 139652943790238)) (node (lf 3293455) (lf 891817190561988670) (lf 3293455) (lf 3293455))) (node (node (lf 105014032031895) (lf 117656670634070) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486466154191170060422) (lf 1135026961187029044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 124809469526084) (lf 909421) (lf 909421)) (node (lf 3293509) (lf 990895284463304760) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 990899682778251332) (lf 286739)) (node (lf 8338730055520019054755) (lf 1135032459349426276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 981886979388588090) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 17181728990) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 12550758563) (lf 8043699237328807100446) (lf 12550758563) (lf 12550758563)) (node (lf 6107586579) (lf 139646433427534) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 8117450176030667472910) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 95666437521454) (lf 14161191059) (lf 14161191059)) (node (lf 12819308723) (lf 112158239719468) (lf 12819308723) (lf 12819308723)) (node (lf 14564384969) (lf 1044959917650018318) (lf 14564384969) (lf 14564384969)) (node (lf 9335178535360133824700) (lf 855771900465889306) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805797013) (lf 1135009369739460666) (lf 10805797013) (lf 10805797013)) (node (lf 17114325151) (lf 981880384332185646) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076771388835266596) (lf 1044959919260631078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 6789194542823244169252) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1153035866970128452) (lf 1597587)) (node (lf 56628003282983) (lf 139646433427463) (lf 56628003282983) (lf 56628003282983)) (node (lf 1679437) (lf 9371927876426256826426) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 7231952416195958210572) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797121270128132100) (lf 86870478716958) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 8412697169198452523038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836805) (lf 1026940569861783642) (lf 14832836805) (lf 14832836805)) (node (lf 8389566565) (lf 891800697082265620) (lf 8389566565) (lf 8389566565))) (node (node (lf 47830836387863) (lf 1026916381612605486) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107986675349635222) (lf 119854821228588) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956933029675210) (lf 103364160151574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249059068) (lf 122056797847588) (lf 17249059068) (lf 17249059068))) (node (node (lf 14832607381) (lf 1135019265344110668) (lf 14832607381) (lf 14832607381)) (node (lf 11953832472922519257092) (lf 1035930175722176564) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214755541699262988326) (lf 1022424879901212728) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457325) (lf 7969822193439333613606) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3309929) (lf 1153042465382170712) (lf 581639)) (node (lf 2751782949) (lf 783713200071098398) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629957) (lf 8043744298613848326220) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927409) (lf 720658413281001486) (lf 16040927409) (lf 16040927409))) (node (node (lf 6420178585566483398790) (lf 86869471903751) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 837765192095219756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 1144052852273938552) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 140752387735572) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 117656804573236) (lf 3825410069) (lf 3825410069)) (node (lf 11585104749883086422042) (lf 963865983540690990) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353243) (lf 12617777251) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 936849888300892216) (lf 3293449) (lf 3293449))) (node (node (lf 1288063580368977934) (lf 138547391594574) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 56630687899719) (lf 8053702708) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 124809335242844) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522875) (lf 999907980739133488) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3375481) (lf 1384583) (lf 1384583)) (node (lf 15637749925) (lf 1026907583170379806) (lf 15637749925) (lf 15637749925)) (node (lf 12322920480632667160590) (lf 9372081008709192351820) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1153052362061512880) (lf 140748226936846) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10805715085) (lf 9060335660) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 8053489708) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 1022425976460066828) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 1153022669743390742) (lf 2056379) (lf 2056379))) (node (node (lf 50031738707979) (lf 139647037456436) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 918829989548884014) (lf 8523341883) (lf 8523341883)) (node (lf 23623073880) (lf 124807187562532) (lf 23623073880) (lf 23623073880)) (node (lf 3227925) (lf 122058542678078) (lf 3227925) (lf 3227925))) (node (node (lf 122606218043535) (lf 1135024762902249558) (lf 122606218043535) (lf 122606218043535)) (node (lf 4899528773) (lf 1144039658134208564) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1022438074980466758) (lf 909411) (lf 909411)) (node (lf 3260743) (lf 7674728341350577111096) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 122059750867024) (lf 1138821)) (node (lf 55528894308389) (lf 1144039658134208519) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1135009369000886330) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1152999579327774732) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 963857187447881758) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 9298140915524447191126) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 999913476015652878) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 918829990421299246) (lf 12013756563) (lf 12013756563)) (node (lf 16577454265) (lf 119852807864364) (lf 16577454265) (lf 16577454265)) (node (lf 51133398278171) (lf 103364025933844) (lf 51133398278171) (lf 51133398278171)) (node (lf 1720444884832141374) (lf 1044923084815794202) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10403094669) (lf 963882479369502796) (lf 10403094669) (lf 10403094669)) (node (lf 175926021652528) (lf 9298185929530488422446) (lf 175926021652528) (lf 175926021652528)) (node (lf 128108474179749) (lf 103365904982064) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 7969822192339821985828) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3514795) (lf 999917877820325958) (lf 106501)) (node (lf 10847144904496058220550) (lf 783713199668428830) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 9371972912422530613306) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 882808890453426188) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 86870344712222) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510375) (lf 9371927861033094037534) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564237461) (lf 9298194960918998990938) (lf 14564237461) (lf 14564237461)) (node (lf 2072821) (lf 140748226986004) (lf 2072821) (lf 2072821))) (node (node (lf 10256777027746147745798) (lf 95665565057031) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825639465) (lf 125352379449388) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956382669815962) (lf 124809469149206) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 122056932065318) (lf 3260675) (lf 3260675))) (node (node (lf 990895282853200020) (lf 1144026464598868044) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 11953940561512800755716) (lf 112155421147188) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143297191) (lf 1044959920468590648) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 999913477626265638) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 7895990176750040891422) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 9371909871923351961676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906709681) (lf 720660612304289806) (lf 15906709681) (lf 15906709681))) (node (node (lf 783713206178758790) (lf 1144001175697211422) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 981880382318559276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713788998) (lf 1022398488668962828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466164312) (lf 747685509140365334) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780631) (lf 125353251864628) (lf 10805780631) (lf 10805780631)) (node (lf 103916399583387) (lf 1144009971319865390) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 124807724400708) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 1044936279357980728) (lf 3244301) (lf 3244301))) (node (node (lf 122606352326811) (lf 139647037456462) (lf 122606352326811) (lf 122606352326811)) (node (lf 56630687948871) (lf 1026938369496236084) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 17181728956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 999917876343930928) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1384581) (lf 3473785) (lf 1384581) (lf 1384581)) (node (lf 1400875) (lf 1144001175226843166) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 117655797940302) (lf 44535523155985) (lf 44535523155985)) (node (lf 958547) (lf 7969786151448175050766) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 125353251864620) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 102259816349740) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571270) (lf 124809469067276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756268) (lf 8117423158830949711894) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671579275) (lf 102259816349703) (lf 10671579275) (lf 10671579275)) (node (lf 34638576082975) (lf 981880382318821422) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 1022435873675477028) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 972886381901316166) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104910) (lf 1035947770123173978) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436416069) (lf 138546787582004) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 140754334302278) (lf 811051) (lf 811051)) (node (lf 3490125) (lf 1153030368606601272) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 140752253845596) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 1135033558861054054) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521091) (lf 8486466146488078221370) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 103364831576076) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 86870344433694) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 86869472296990) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 9298185951520720978006) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1153042460416114702) (lf 1859795) (lf 1859795))) (node (node (lf 1243006692703223812) (lf 963865983540641799) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12819259543) (lf 139646433083436) (lf 12819259543) (lf 12819259543)) (node (lf 12765696388745191309338) (lf 1022431474555158548) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304358887647) (lf 855787293628678170) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14832607387) (lf 981896878013235276) (lf 14832607387) (lf 14832607387)) (node (lf 1597507) (lf 1135002771931463726) (lf 1597507) (lf 1597507)) (node (lf 8707908163813707907236) (lf 1022431476434206768) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 990895283121127460) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3424613) (lf 1044957172629045318) (lf 1155205)) (node (lf 127005338443943) (lf 86866653446174) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114947140) (lf 1135009369001230394) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958119) (lf 7674728317161321299980) (lf 1958119) (lf 1958119))) (node (node (lf 43433863667727) (lf 981871589245796382) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 9371972897029367824414) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482261) (lf 9372081016405773746266) (lf 16443482261) (lf 16443482261)) (node (lf 8121147495) (lf 855787293226024980) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171532435) (lf 1144009971790233646) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639529) (lf 1135033558256893996) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605901) (lf 124807187480602) (lf 68725718605901) (lf 68725718605901)) (node (lf 3482023) (lf 936845490254381104) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 119855827861582) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 1035940071326974004) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 124807724630084) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473717) (lf 1153022671488221232) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335889) (lf 3482023) (lf 335889) (lf 335889)) (node (lf 7046832169) (lf 783713204634501150) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 9371927886321861476428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248886993) (lf 103364831592462) (lf 17248886993) (lf 17248886993))) (node (node (lf 5435957263) (lf 3490021381) (lf 5435957263) (lf 5435957263)) (node (lf 3288703017) (lf 1144009971319816236) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748167) (lf 1022407284762116108) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496542763149099064) (lf 891800697216483350) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416393365) (lf 8926462004) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 8043618181331607306286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699579551) (lf 124809335013468) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162383) (lf 120958896832604) (lf 3162383) (lf 3162383))) (node (node (lf 105014166282383) (lf 1026938371710943318) (lf 105014166282383) (lf 105014166282383)) (node (lf 127007083520195) (lf 1144031961552699444) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257833) (lf 1022425980218163268) (lf 15638257833) (lf 15638257833)) (node (lf 3178821) (lf 1153049059767681072) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646737) (lf 3219847) (lf 1646737) (lf 1646737)) (node (lf 3020251147) (lf 8043618172535514284062) (lf 3020251147) (lf 3020251147)) (node (lf 5436448785) (lf 119854821228622) (lf 5436448785) (lf 5436448785)) (node (lf 974899) (lf 7010591488410552565774) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 8926461996) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1035930175722176556) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719037) (lf 1153030366324899862) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 981886982408585274) (lf 14698111123) (lf 14698111123)) (node (lf 12819325103) (lf 1135002771931119662) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 140752723410980) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 990906277968969808) (lf 3293463) (lf 3293463))) (node (node (lf 10805829777) (lf 1135026961791287386) (lf 10805829777) (lf 10805829777)) (node (lf 7047094345) (lf 7896125300132025040954) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 1044959922079203408) (lf 1941731) (lf 1941731)) (node (lf 3457359) (lf 999920075904090168) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p34350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420c0b483730c761b8c8628718a2930dcc31d86e32292185c8ca8bf70a7e2f043168beb0d5e1c648bc888ea32b45241b9863b0dc6465442a918f8e7645864498718a29314e4377914920d62fda8a4d15d21071bbc8a4853922c22fdc83586ef0c0a420a8b0d149231e45828cdc2dd073546662078086a293463c5f2914917ee2bbc3109125179d45268a483730c761b8c38c88930e7621548c78be50dde465e83591958c2e18bc3158bc115de2fac20d82790aee17ea8a4d1490aaa2fda8a4c3730c761b8c38c918f17ca440c8a451938df6187c5e09191884a124c2a28534a31f258c4af8549223b1bbc831836120ce0bf417f911ca0db0d94377862f20d91e0e43e8782a1bf437c03450638dde184c147829120c5440637191008ff7215444287faa31b122c26c47298dde0e1c394518b8e8a1ea28c4c69706b5461e321866c90b321642fd51858c821c8a8c1c643059d46063658722a2ff02fc0e7511b8dde1a8c17e82ff223614da8bec6ef0a621a8c1b1517b8e76220a87cc2f721f1440e372841b0c3e440a8bcc74511021bda89bc621226e44028bbc28b0c2945d61e38454a29b05e48a651738d221a8c263514191222072880d1012281444e372851f0a3a17c488951418e321c4c1b483750d8a29cc8a08bdaa2e31b8c38c516f86ca1bbc35b85550e150d761ae916d86ca1bbc35b85550c4e1c3a8b5c37f16a5458e31c8718a20b14ec5e0435d8dde2fdc1ae915d22c50d761ae90531f1a20d60d5902086bb1bbc1ae836910690d763778bf7220a458c1ae872f070e2d4c57791698dc2188416e86fb22cf0e6c8b2c883110a1f528b1c5390a7a45642998be486bb44145fb86ef0e5e19047b7872b0d2e0d741b181ab0c2614cc81291618a7a2f92862c6e1111e224c3a2873b1102207c862510597ee457488286ef106b1cbc320905a8e831d0441a515d8a7a13fa882c72f06d205a45fb910514e60e1c5a9915d09fe1b8428f915f883a2f3a8aec81f0e761e340e680bf179d456e388872ea2b314f42a08be5084a2f028abc2910312454a882d10522ab05e48a9c381222b1bbc88a51518d6e131a882c179220a45328a7c55708b5453637782f707020d72882d14d06a62fe41458b530c0a0dcc814872f0e061bfc8829024a29b182c8a5c6ef0712416a8a4c5531781451e31091370e25451624a84970065450e37783890e55450617b913aa27f09cc174513d8dde062c887513b8da6050c19944ff830a2f9227cc4ff0d2a13e289cc6e30d8618cc38a5137a1ea1bea89ac72d0e4944ce1c38724a2630e34392512f8b021614125512da1021c4a895c74510a617ea894c5fb1102224442948258e822092882c5390dde4412893c61f0a7e449637191210dea448e4408745103a223c8535121883a18e437186730cee1c4c85a851aa23f221440f511d8856446e2148032a233109c2118032a16b42d440f511785fe00ca878d0f11129445617b8362a22719f438951118b06161401951098c5e18b45fb910917d5443e24c855b0a6d440637187130e321b0c1b9910117e144363628712a217217c3fa51098d5e1bda883c49109f944161b2870ea207224c39d881f111e1d14440853f0dea19dc28d510184922d4a87fc6e30e29439e17b86ef07020a2c87350fd8afe1ad4315859ca1f70a2c16950f98da6050c19650f78c422bba87ad0e3111d43ce3518500a1e321d4424507fa0fe17ea2d8c3d70b6143be425885f101d43b624c86d30ab6050c28047138dc61c4a875c6b70e0d43a60b38342a1cf05e41b150e5903a438e44888808f67217c3d950e181ae0354013807b0289437e42e874ca1bb0e8c1f250db808a026422480b6844b010c1318224821f1264298410d821e043435250d98da6051282fc6d120bd137626e84e50d49435e020815f010d16de2c085b70c2908961038224a1ab015c1d283e2a1a741741f490d18806101422a50cf80aa099c04350cd884a1852865c0570812021a3c9c87f0f2543260b182008fd721f43f550c78dc21f143e687450e82220441290c58a3a147c33b85eb0df9430e1bb80bf039943063428520a17f104c04347f78fee17ec3a0885aa17b140c2b750bb89321bb429b842907c942e644887c4a16f224441650b58e76224a859c4750832110a830d0610a6d42c623a8570a11715dc359861d2115166e2bf859aa15f1dec4368762a15b1b4c35250ab84220b6414c50a98dda109429a50a78dc618e420e87130cfa146a3edc89b07361d0e3a187daa14b41c441650a38df617b41a450a18afe0f1c2d1509f8d62188437b509d8dde426e17b835aa12b1b8c84d47c78dc642543a28881210e1f1c39d889321371c5c38c86730bce1bda843c34b0cf2421a84cc893212f22143e350958dc61f14447834b212719fc38b509185da0d22847c5550e0d42362bb908b8432163a844c4750ad9421e1a685ed0ded4216371881d103e1d1439d888111261bd42f38712a1070bdc1b050818bf6224c83fc88510a941f6354861f0ded41ee28386c120f31ab419d86daa0ef1b940b5834ca0eb0b7431d8373072e1c54839c7d320e32244447506f8c421bea836c55120d71adc38750698e822262833c5350d460d82832c4930a69418e29a9061893e1284019505f8b02191c12485c2a0bb0e941f5505b8d9a1caa82cc5470a5d415e20c83d708cd) (ReplayFast.packedGroup 6 0x11847b451c78f9e1f748e351798dc245e28c5c28311070de48c546f58dea220a8c5c63b21c71b8487147c5a3161f128edc6af0c321bde37086f6a3b31efc3d7c85f0f5d475e7d08ec306023faa8eac07500e608028e9d073073147463c181708df31b8437c50918506424288ec3832371438e37b90e322391ffe42f87fea39f0dcc1b78912a39b2204447c891111e1c4a8e5c041007e006400b81bd036614a40c65179a2f21f1226fc4df0d49470e10c91c2a3930bb418251c7913644e28e2c3051083210442f87bea3871acc2bb861d05ba09e42c682990f5b20fc43a87ac855f0b7415751c18c1619b28dfc2191add363e1278d8ea37b0aec1608362a33f01a48cf80b0a377190c145837f05ad46e63208724a36f18fc2de51b58abe46127abc043008a3c9c7ab85891e9546ce85c87d2855f09e4157481d903a2244416856c9093212443a87fca3630bdc19551af80e601dc17451ad8ace3e328d5c85f108146a637586ef05820e4a8d3c6330b551d2e436874b00d1201e4038068a2d701a48b5821aa34b20fc43a8886a347056404342bd857a092a3bbc87d0eed37de0b18df690c722144318686a34314f4892474d8e9a01a23b6c87f0ed9467e3aa8748a33b03f409a519780a6015419951958d66219643a88650d0d1eee44287ba902f21b440b475f90fa1d7a8c9c6c30c6613f41e5871b21e216aa877c6c709ae43bc2d5518f900a1d5643f8754a313050c1974e1582ca37de07a80869b2738546c985a71bed45be07b808693eb27d44f98086a2d71e4c3a4468b8d361a2c263474d8e9a047c42e8770900f1d2c4368806a2bf014416b479590da1e528aed073072d45660b38086a26709f41a651178c860b4a887c14b02a61362884c6e90aaa41aa847c34d211e148a880c499074e0f8a266c333065604440ac8144898b131434784cca1d70e9c1d184c2a183064c0cf8f6ca16f0bfc17e9118a1271bac3249132a11f1f3c3ee8826a1071bac36486450e4941962b89059a16e207230bc6ed0a8e43aa258c6e90d6e423a1aec4b10c2e2ec41ae916f17ed37be07a820090974624392480d90ea203230bc6170c4e2fda3fac49320b11ec641b88008e8b1f743e746178c2e2bba39ec85f1095185e3a2889111021b9c30b873d221215045e0474584fa1b9c3d887c5111e1d145f287f517f237bc539837b21260d226f7c7b10e8a2f943fa8bf9111e37bc2ad9149221a2f6a6f7c74517ca05ec30186011bdd1fd683287f514e5419613e84b10c0217f4366872506d20e345a98bcf0c7a02fc16e82b08e8b1f1413e84b10c0217f43a28a7320ee420c1b48bf90d9a1c923a2c81d0dce41945fc87450abe2f6c5e7853d083a1c7a832d0c1222d12c68328bf909622f94314862717822fdc860d127179d420e1bd90768963189c5fb8aef20ca2fe427f8bb121061cf444088910f8a1b8c30186010bfe09f4249910121822f6c88e837b14e61b4c2ad910f028614bc0b484fb069e12c417586a4a23b223c3e287158dc61c5433f8348a20341948a48bf8a1832204448888f20ca2fe427f8bb10dc61b141b78714a10718a43138bc10a822fda832c35d0e5a2fda1aec35d0a82445a1aecbcf22b20d745d8873b0e7937be249853690a720bc2b747f9a17222023fac55d0e8b18042fe838f20b51cfe373836d02d611a41a585f921811cf637386170df51c7e245851a8a4f1b9c0b5851e88d30db483b435d8c0a180c1ae846917ee2f9429e8bcf22b2180c302835d17ee1b8430b873b0df50d76313836509fe2fe41ae86ef22de1c8438f86150d420d6a234c46917ee0d744b1895f0e7a149c296836522391cf6234908317ed1bd6442882e88d31bbc2348def2202180c37a853922ba419239dc8830e7620bc2b846f589fe2fe41ae8bcf22b2185c2fe86e10ab22f6c314862515de2f045f584190aee1abc37a8881110e22243a2873d0e7e1fe4429883f0fea119c82b85fb08860f2c5f882950d9216342e285baa2b311d488bc629178137be27f8bf906ba15645ed8bcf0dde258c2c085830d422fc41f583d71bea1c841b1852922ba37ba880c46909fe2fe41ae8bcf0aba29cc377896312be444c5a980bf2202190430a51018dc22f3c20b9159084a2f0430f84750df6440423651138dde0e1c324911288d30d7427f8bf9179e1bbc4b1895f0bce17c4318863d0c6a2d4c5f883870b021b24392846922271854296842b0852445c1b144698b021b8431486550cb62f042dd82d30a8211d41e580b90df611a4880c88111221fe22d8c5790b6113fe5e7863909fe207c39d88932201429e36186330e251c6607580d089ff1b8c27f911322d62f948af851b0cee1c645fb86f911021d1444790a7179d445e17e9116a2d71c645fb86e30dde4524880888f0e8a22048c951618c1a1a7c29a51498c722f3a889d11317ca14e438c8bf70dde124c8ac8534a26f0f5c2d551138e3214f45fb44ff82d21c645fb915d09fe426e86291128e330d9438c8b5305161bbc84d871922d5420e1b286ef030a153c833485584e20d0a3d5c4f106651c66371863b06e6463c38c863b0dc61eac42a888306ca2fdc57782790c420b7489b829b0dee14e405386750d5e17ec5f5841708662f0488483c708b91c6684184ff0c761b8c377871917ee452439d88550aaa465a8a4c3730c761b8c8b04719a292)) (q (ReplayFast.packedGroup 6 0x494e1058222a4a30e8c1f151378a8a124c9139137078e10542898161099547be2a0920908ea47bc445524f8dee49363fc834aa497222c3a0856ea49312442614f7d9f063df42308e6ea48f044486c5245a23e146a921c3af0fa201a2920c62b0d6a1c1a91fc6ab0b152026404886ea47b3e1c7be84d11dd50f0e31683c30b35216e412885aa43718ac90d523b8136033a91cd17b10e148de35585c70db148d641f8820a467135c4068820a4630a2c1ad522fa402147a916c2ed069548ae04d80d6a26f18b489b522984c2094c4005227892615141e384c2a44b1ccc3b0522381fa488609b921f8eee1cda90ec6b90b35486e35a859aa2eb18b48ba52198136034290bc4250a8a14ba90ac62b0961484e29d841b0e3d48462a2920f892614ba906c53b233d482e82c856ea4131504903c61f0df9451e3169146a40b18bc2a58706a36b18bc35b91b4a407439437c487d88ea21f28d3c61f0a7e469c900d0e50df947fe07680d4a3fb1ffc41151fb8a0e4142386c5570c5e1c328fcc4e30a2547be3a0856ca37b18bc8dac5570e0d469e245853f233f106c28d514f8c5e453a8cec26b0455464e20e851aa28f1ae489bc3c70b3544d624c852ea267141c36b435185060d423fec7fd2263203426b511d81d60352889c27910a13ebe7d785a71fe543be1d183e6a1c3171c36b4131825e04c43988736a1a71b8c8c950bb806e467a851c28b2225423e373908ea1231b848a350878dc2428a83ac05123dd41be2bc90ee899b465c26650618dda4182833c6e1210d415e37190749bef1b1c89b484b8dd6212a448c05721a5221602b90ba90ff1bbc833487d8c6a415a400c579100121d6375911c90e71bac898486d8dde46f2435c6e7212121a6025919c90cf15e48d348618dd646d215ec0550579217e1388df690bb1b9c899471f8dca1c7a42cc6e120dd211e02990e0907b1bac89a45af8af216ba1a6c6e70699162e2bb858a8b5715e42d5421d8076087210fc03b043d086e01d821a876b00f41da43b1807a0ec21d7c03d075d0ece01e83b2815b00dc05640af806e02ba054c037015102ae01b80aa816300dc0584137809604da09ac04b026904e602581388267012c099412180720482060c0490181031602480c48187012406140c980920322063c049018d08d60268234846f013411b4233809a08ca11dc04d0475049601c8124876f00f41db4239809a08e2091c0390245047e01c811e87b7013c1ed43dd809e0f721ecc04f07b11c5e37187168b5b15e42d64837910a20f23a8c8910ea1202644888468fdf2244404478b91221e2a00ac85d00291f9642e87e48f4721743d1479790ba1e5a3acc85d0eb11d9642e87648fc721743f7473590da1cd23eec86d0fc51e8643687a08ef721b43bd476f90da1dba3e1c7dd0f85204641b88108f1f20dc3c7485190be216241fc87510e51ef643a87bc8fd321d441f47d18fa21fa2427c7d110a1206e3e8881a8fe71f443f9482b9056213a3dbc82b0f6d1e9641587a48f3320ac3cc473390fe1cca3f0c87f0fc11e1643f87848e6321f4398479d90fa1e72343c86b0d0d216e434868690af219c343475190c21a1a2fdc85b0bf51d3e42b85fa80d31d4403447498e9e01a23a3c74900d11cde3a38068802b1cdc00a47398e72005239ac73500291cce39980148f9f1f3c3ee91f7913643fa8fac37b02d60d2c34286e3069a17e433f85f321fe207e4498885103e148a8b1c6e322c50d26373834886a31b9c1a8434b8dce0d2a1a7c6e7069d1bf637086fc8df71b8437d507d8dc241f228fc6e50a3d148e37285228a371b9428d451d8dca1472290c6e50a4116362bb858c8b1f15dc2c751e580ae47928f1c05123c53ac62c18eb0a3731bac8dc471980a21c628dbc581236d440602b9100a30b1bac8c247298c921ca28c0c6eb2301436602990d8a0d71ba483550dd80ae43728f9c6392219043e376810e8497015412543e780ae0f9a1f5c05707d50f9602b83e487c7015c1f143e980ae0fa282ec05720b91c9e37587268e4b1bac39247238dd61c8a395c6eb0e55416e375905a8a671bb429945318dda14c21b1c6ef06c514de37685368a5f1bb429745358dda14d23fac6ed0fe91c2e374870a841f161410743a98b060ea2069c05101a5035e02880d68b8716042e1414580a6051206ac05101a9033e02880ce81a3014406840b7807e02da2cec57f0b3916862bf85a08b8316042e045bf8b0216fa2dec5810b7916ee2c085ba8447010c111422b808608aa113c043044d08a60218228879301141e4435b8dde0d6a1afc6ef06bd0d863778360a13f1b8484f459f8afe167a2d1c57f0b451c3e374870e8e1b1ba438647098dd21c22383c6e90e0d479e02891e6a3c31b848f04ec98dc23b228c8c6ed232145863769160a25f015489747fb8ff617ea398c731002947c60728f4ea3df033c04e91ed813e18521d3c3e70b060e9c35251eb8d4a046c8f4449b8936127401951e98c1e18340529110a0d306f40db8095016d200631985ac8e371b8c31c846d0e3641a440051e781da478a8f2c3a507c9478e04f80d0a3c31b943738c2ca3bf187410c8298a3bb0bdc1c0913a9d931b943718cbe9d8f106423a846c9d6b12442644eb1880e10341d44eaf9e5e3ad41808f549c933ac472484611d5d392e7648e4b08c23b1a7b3cf671cc2) (ReplayFast.packedGroup 6 0x2566741804d1ce6013c74990ef1d22501c35c82251ce2501475294030b123a6c4ac84b9280150161349404a80f013c74990ef1d0601347398d13074e021420384091d364fec506cea51d2239c42d08a0ca80b10242f254038d72283436a8e9112c21304a00c3011c99283636a858914194ffe3f28818945f0c042c4895889eb0134739804f1d2616d41248ea50daa28bc1b9893689df13bc27a86a4a7fb436499d53fb840e088a987c48b261d4fe617e828f06b54fde2d1826f0b354fd607880f908b14fce31493f1890a03bc22d53ef81d248ea0fdc05300a207ea9f6c18b22364fb22ecc5d910561dca9f6c18b20c20d8a88dc6a322354186309828f052241829f5c48b0a454fa61c1905aa7cf09d40b18342a7cb223c43753e38e5a4ee29f0c26d045511462648451098d4f7e3b28788a7bb1b142458670a7b7495438953d589164f52338c53d239919be33885fd0cdd37de2bc8df6a7b3071c72f53d782ae0512292c6a30a4a14ac8318362a7ab14f49e9c6fd21ca464a9e8c6c10a7a141c37e92390dad4f3e36692b29ed315643954f3f9e7e3da41ca8f4ea79b48e436d511b8a6e10ac88d53cb8832119a89ed13d0316184c1b153c9a1ea458a9e3c55120d54f162a3906aa5671bbc95953c3912a20fc36b50a18d7242829cbc61d067608649cb48098dae20242d553c18f7621c29dfd0ff0be60d229dec33b23914eee2ed863f0ccd4ee63209180a76f214442b53b5a5da43fa9d9c33b05da218c43886d8a76309bc11553af881e0f229d6c3d723e6225c3ff8466a75714f48c993a9904a222c37d53a782d648b29d2c3d720dd4e8e8d98396a74309f41a4539f8b8a451a9cec42508520f229cdc3bb07514e660b487c6a72f163441b86d8a72b12442894837906e21c29c9c165272303dc100538fa0e243fa9c6c6b10ded4e2e0c59190a71306148c850558b4e41529c3c3c709954e1624c9278a70707049955381855608ca9bfc30104354df608a81130d491da63f98768a6f7191c1675371a6e21cda22fc15b09d6051222bc45f0c06115a9bcc3ef0742047c9ab83aea6ef169c11a5375805202da9b9c00301554dc63bb879d026608cc0df936f853e033a9b6c03701c61cda9b5c6250bc94da63f98780a6cf191439547b78e921edc171475d875e1f443ae53658102144a9b1c07b0a254d860078232a6bf124c2a4817b0a614d7620483e8a6b71a2434a84c6a6b3112c26353578fa21dd29aac1650a254d4e0a89336a6a342e49a7c7d3073143ce369814321e644ea9a6c6d10c8e09242de433184b200ec025814b21bd0ca6198869706514d2e0a880fd09a204da9a4c4a5096a1a929a3c02b016d4c4e0739312a68b047c3b78762a687045c352534181fa047a99fc20b044d4cf618d83110d494cee19086a48eb71e643ad5339a59a047a99bc0ff023d4cd627883e2a66721a43bc93318eda047a3c8c79d0f214cae045932aa65f1d543b0532d80f6121a980d3010ec54cae061932b0ec11e1e0828173026a1dec3c3532b8eaa02aa994c173264f1e0c3a953258126039c06853238d421a4c19753218dce4c7c38ac8510f96225c38a531f8cf61a0c98ed0ff263742641a4531984d6089a98bc26d044d4c5607a90c8a33301148cc5313812602da988c49909f54c3e360850709ad4c362f390fea6171d4443753098cfe0d22983c10502654c160af8342a607023c06153018ef604ca97fc25104714bf636885c2a5f70ff46ff52f9840a08da8d4c0eb058246a483a52f784e20ba297ac6bf0d521b6443b88710e7a45ec2d585e70ded4bce91c86f88937126c27d52f18d8644e48788866a5df046c01950ef880643ba976c83f11294bae102821aa5d30b0407582e8a5cf154c26352e5a2e242942b852e38dde0bdc85652cb85ee4b2a970c0e901a94b7e09092dd8eda1de296dc63b21fd4b660e08e60a5af1ef418352d585ee0cb2969c25b21bd4b461c3828b21261a5c1b152cf8d521be2966c7590ee14b2e1bf92c985160d8a962d0df25894b1e35e871690970e1c42552c590321432961c2f706fe4a9a960c2490665463e8c780aca57f187c37d52bd8222051295dc67d0be2146a8b4c37122d14a9e14592a724614ae60b5836d20cd4ade36683830e494ad63058362a5670bdc35252b184321acc2c652af86fa18ec8b848738d9a1924439529ba5360d3a956c21906094aae32483870e554aa620e863d08dd4a9e0cf8362a54b1bf487a87168beb17d428d52a38d624a8631086fca53f0ffc403529da18a1c5a94dc5f90a3d444e31e9112a533141c26c52978d621be2158c0bf0c7a0ac294ac75111014a4e05f863d1d8d212e324828b10954a4603f8200a51f131c26286b907914a362fc8522a51712442635289a1ca147a783cf0709a240ea943c3bb09854a163a08878a5070dd48b1528188e215c293fc18524f149f641f87c8a4f7132c0b2840d0a2549e6212854d0a69201e4038480a4ef0f1c262527586760c1a939c6190d5e1bf2938c5570e1d035e04e80d6a4df0a3c1489144a42310949085263a4c615ba936c6210ded4736842851b0bd617c48e686fca4d70cec7a45269a1321c5a933c3750e2d4996283856ea4c720bc416917b20e21bf4930c5e70e25497e838851b0be21c4a92ec3cb0b75496e412851ca4b3140c36b52578926130a92ad0f50ded))) (q (q (ReplayFast.packedGroup 6 0x4c7e2f7931ea26f1ae489b5517829a545a8b7c05322dd514e0a79452a977037ca5d546781be519a975c14d25d502b606f80aca88703aca21532b81b64caa9bbc25526ed4dfe12c937ea46f1afc91b54ab84de52aaa84c26f2a1154a60b294769bef18d46fb53bb8c4a4eea99ac405266948a63619228a44f1ae491348018d862002434c14910d1219e361886690c31b2c43042bd84ca0af241ec641107921d6366887489df0124277541f81ce507a9b3c6c926cd4f1e31793c6a1bb100c86e50818af2420489c53bd8d5a4ef29d1c36b2746515aa93c745111a1be2a92c1ff03fa021a2f0d0b906910f0e2f083c2aa4710942a68532aa431cf42d6551f8bce17b498e42b5856a17e423747aba0be09243d5515984e245622dfc6470b7d4d1e9a383c8a7ff05341d084d107664ffc286551d87fa039439b45a18d721682a8dc40507d152ae20794aaaa3312b426086a4aa2f13440828136a433079490c55158d9e17028ffc1ef23fd544e025814d0e95544612a85892a1f081410e42c9851a0b248f6550d81da542e0f59218aa13165c113550784c254160a9874aaa0700f43ee874b000e0ebaa80c0eb247553fe3b79336a17f03b406940a384e642fa050c0a301421852a7ec6b9299d4d0e0799342812f025c05b54fb81f2121aa7cc0ed090d53de3148614a9eb0bb4a2b9411060d45be0ab916ea9e719241c88724a9e30cec8ed9239246d53be0c0817d222153b615d80eb20e953ae20c843ea6c74c0c082930085ab01fc9b142cd85aa182c16654e996d2417c61e49618c562582a73c89b22e153962998535093215a2a71c8892356163aa70c2f72461536ea6d81cca9bf03a490c54dd8932156429754db8f1e2262821c691065940de35493da9d333a648218461206d536631f85baa9af0f5c2e3906ea86b03f4a1a54d583aa078c29954d382924d02a68c4f10289533e312859ca99b1a2426454cb810201f41005343889a02da08cc1192685532621c94c78116531a850c62d214152c615594b0a98f036c05554c585f6046aa61c205046553061d083ef075d52fe2088086a97b101c04354bb811e519aa5cc439270552de0e29466a96b077410054b383c24c92a58c5a7047152be203816523f11d7621b875d293d4cc620a9330a95b056c2758512a6630594a2e48158a1a4cc440a54ab8b2e1792a54c16728f1529e20a8512a94b09341a154a182ca5282a51c0fd0292133c99954a181d20784100549f81c610dc055549d81c610e4a4dc08d015552661f883d8a92f09d404354958a92524e2498534a9230594a47c0e9040152360b28200a86b0524a1a548b83a24af2a44c1d70401521e04580db018552160df8200a9071c84397548182b6144a192c31f064a1a92a1ac11f0ed61ddca1a547f880e0f8aa3ec26f219551ee249853091af236446b8086a8f309d41a154778822144aa3ac4a709724cf2a39c0190042021aa38c017003e021aa30c1e928c151be21d80aaa8db104407b8486a8d7013c1d09242813309d42f24097812e026430a546189ce5182a34c2ab01814fee13193faa8cf1184061546583820a94060530383824c0a3a6c0390e99518e01c815107fa1d32056c08b086e02b2385c6b70e1551860ad92bca8bf1244280545d807e03bc043518f87ee037c21b808b231e1202a2dc3ef07420f641d794598fc21fb2a2bc36b10d50b1635486f685770aec1628614a8ab07a495e52eb89a204d23adc0af0eb64baaa29c0ff06020482a28c5950449513e0ad84e70289513610287a50f32086c16e823289db00ec0a6804b08024b4a08ac4ed022a0512948c16525224d52a25c24f040a087aa24c27504da1672a23c487288b18a422e52518806494285fc0f9217d510e15f824b0052034aa20c03d07f2437aa1fc08f018150f604d9110a877014ca1cc05526455096a128daca86f0524a1ac0fd026550ce5049139143150c634986a10666465ca17c13d23d1508e34986a103be07641994d8fa846363c6be542d8ee2047aa15c08d015150a62bf85852631509e2a883c8a84b34641808d6ea847096c12a8d66a2d708148b554218ee20482a0fc09301a5507642887cb069d506e03e807b0685506604180850685505e06d90dea82b15fc2c082750bca020c1a154138afe161498b5411a1721ee2a07c5891aad50363f2877ca817013c0258d329c0f381c36a8db8977b0cec5de51b38d261a848d954098afe1614a03c26f044d5016245851ca807112ca00c40b07914cee0ec832ca36705041974ea581e6121a746c6b30b120c12689cd4d1a8e0c0468a4a2f9be238042688d36941b1cb48c249618d6a1c3a4acc18302fe00ca2dcd1b3073513be02584ef1ca913d62fe860505a513be6888d13009a39cc0278e9309de16e451785b512b213d474d832104824d249fd85a089eb013473983191d0613bc1918e8d210613d24acc04d1ce60c647418d111a26013c74984ef0b7228bc2da8ea5044a39c44ac8e9b141a1b544b083011c9a12b499d4959809a39cc1128e711a22344c0278e9309de16e451785b51d4a0c843529349094e2562517c04f1d26013473984ef0b6a3a942dc8d131a221a4435c8319044a3a0c73894031d364d2425c89599d2228bc72644ef809a39cc0278e9300a6344c688832706420c64741895909d613bc74d86b9044a501473894031d49) (ReplayFast.packedGroup 6 0x597e20882d5090d597633b920ca79711d49e5565b8a7a1504584530d90e221bc8bd90712619496635c9147078e171492c84c2acb31524a3d559b8c3e566ab2bc3ab2cab140c2615653907e4c7ab22c40d099542d685a96448b1b1aac30d858ca3eb1524b0345f1a3ea42642f856518a8e51eab22c63921fd58fe059842708b54956a8f9254a40b4814212854b0d1e58fc0f68534ac7f591438355e986921fe437e45e9ac7e17a42f795e90df9593e2bb8862ac9b1ef4182564baabe170a938c62f24e15926029805103e5591e022803f08b94b5e96b8886ac8b1a3c29756438d1220f22fac887110221948a085f4ac834c94a86845aaacb104c243513d8dce09f420c9564a237062c2ad911b227958fe370886310ca224c443930cac7b15749f647ad8f5a477ab1dc841061558e61be90feac6f0dec9d0531d86f218ec141931cac6b184c169563381720b5ab18d0b9107558be7b4860929b9562632186ed0c525622accc41d2b311c9e36685630e4d58b636894d8a26344c444a459b8c4a166ab15c243065514de351957b085214da986d30d0df90ef61de83a8aa7f54eca9f852ea77f41c485c93beac53060c2158536ac4f090c38c56258c721c4ab11d097069d55fe2bc957eac43171c958488384fa1884441561f884a537294ac2ed252a4e32b0ec6cd2c05510e1329442ac3703a406856198da612640a1855b09f5585e2ac956caaf70be4abd560782f6581ab0ac36f0f8d4606a6e86092301584e80d90230daa3faab08c6b50b39583e0c59606ac1b1b2c352560b8c4e1cb4383560984220c12b03c55b021d415e19d86bd20ad57ee31195faac0b1cb492056038c821caab00c501080e4792affd1d3227157f624c85590a6d57ee31c8419264157e63248f698d963da2aa3c1552a8d57de1b992daabeb189c38755f38c3e54aa343c6e30d0d573eae78870abe30d948a655cf8dce425cae7449fa2c2127c29a55ef87165522af6c6d1236d57ae0c292caabd34e3c44055e78c3a163aaf2c2eb069142d685a9192a63f1f2498f46878bee1a1c4328745263f22549df45f78bee4c7aa93d52710d5578e3219176abc3099417455df8af21074abf55dd8dd619248bb55db884a1534a6e55c78aba571aa7ac33b29e957668b28398abaf061483151818ab24602aeac6cd0e49574e366838f2371114e2ae83890316114aae8c3570c29573e3418862a74f0db49d355cd86da0d22ae5c6cd05ee4fa41c191970a49450e365855f228557262ae817b2a455626212854d24f2458424fc49f0942562430a508f883a05ac1b6908eab8f0e3c82d55c5871e570e2af905aab8307cc39081f4ab1b03f40a4958caac7558c1ce53a385ba4e8aadfc36529c148c61c39230ab7b19142dd47f78fee53aaaddc36b067656e69a89456ab5f1b2c32495aeab6f1ad431585a2ab5f157cad755b5808a010c2d155b38d9613daad8c6492b5f0e4439555ad884a116aabac62124da0b7413c9575111156ae2bc8635083a214224ec141093a046aad4d3130365569e2ed934ca157189433590ab0b3946263699188ab4b171c63455a38d260bdc1c091530312465c0c39110ab43056442a559fa1721a0e2fb868306910ec62c483b0ab3b00fc02081b4ab37106442855998c7a2142acbc5c52699565602a80570b85564e3c28170ab2305a496542b186e20ac2ac7c3951ed9563696f8132a56b0bdc1c192b527d155561c19554ab170da482d55738af255ca39cc7a50e71551617c9544ab130a341448032a5830e2c960558786d60a0c1a655858c3a162aac1c61b0b1556062bc863510a155fe31a912aaafb00c41de954eaaf70bec019557984fa0a648ec93bc8b831b442e04cb9a69a32e2abbc38b264938c629085f9069938be71884351c5d55d63d7829aaae71b1c43255718c8a1b242de556fa64a06e2ab6c649071a416a7fcc02f0319046608c818c9c673fe421b8e32a19b18a4866556b817e3a02ab4c08100f60ba2ab3c0f1016d5596311885088a70d8c30586130e561a5429b44498892114c30a52c9870e4b22184c2110611558e3a1887aa9c30dfca70556195920cec53b555f80ae0f84019555d8c1214daaadc47108ad4dee124937aa5831b44960517d9ea20e547a041f980a601440fc4533a2fa184c2994719859e1c6416b555980560342aabc0d10599555684e860b20b5554e22b845b008a4462aa8d3e90c164552830d06122360d8aaa7c5a327ee088aaa6c28b070a0d8a922d10d09164914449554b82b20512aa4c2490da24d3419585c5066a1b62aa3c109028955161448243041d44069a6905f0812440486a8534aa871864357858caa8354ec4ac85310a661284a9fc42b006554f6123820eaa77127c214852ea513106c29f928924e554e6313883d0d121c22a0ec6e7283954de10c93a12a6b50449de553385ba09e48ef45e1910217cc2f045f182d645c438b85f30be219f48475531a0be4d34a97c40907c554b631d80bf29b643fa917c41b0a7e48ba92ad25521fd54ae9c687f910d54e8617693a08263012c09850d38af2434a840c6e32101513612c944c902b054440a546b87de51aa3adc24f0eb54e5e3599396874f015c1d353ff87e64ffaa83c4012a0d4d8e0e09362a9630954a5854b781be52da81bc6bd206d52e606f94b8a8cb023ca32538381b64e0a9d6c6392759)) (q (ReplayFast.packedGroup 6 0x42365b18c292d8a595a57fc88b0e822d8c6148549092642f4263484396c630a42a4884318624904541cbaf05df0bbc541872d187a30e44c2c33b2d352116177908d1505210e5d785d1180a2bfc31182ef15062d8c61485490926086442284c30996140c421858f130a066429a86030c2e304c23a8573211b20b483892832d7d26162a484932212180c29a818f032e3d7c21d8e1e8feb1524a3d87f50332180c884484595fe08642e88c050c460eac2c788450a06210a422caff0432301431183ab0b1e21143e18b631852152424984c7023a0c3419d8c38908746ac43b9079187117465b18c290a9248448c884250ba20f1c61889852d82556c61d862f278e066c5d78aff08b61874238908d0ae61d04421555b975e0f1caad8c30ad830f1c6188b63185246442a484930a06131c5d78199278e30ecaadc61923b622248d596c0930b0bbc5418b6318521adc5d78c3918760cec30c969b058a30f44438559107e5acc60f45d196c630a421291910a92124c4c28aff2d6a30ec9368887111622343de883f0e821d0caad86b918622ebc61c939704320cec83c85d10ba60e74182830d0a160b84178874caab7130c2658503032e556c2b956b58d6e18bc9e384cb035a1172b4bc6b7187630e43538b631852156460f968b18255956b2a856cacaf222c3a088892216124c29a84170ada595c21f4b6385de2a0c5b18c052d6a30f461c86bd2d2e30ec8819266ad87130c0d284c8ad2f5ad461e8c3916c6301429d82ef15060dd496396c3112a224c93287bd223e307c90684910cee1a14b4b52018c3e14ec33e867324024832b61c82f105a447c838920d0cfa1c5ab5acc3916c63014b5a96c7105e45ecb6156c796c6301429d85712d8b11d460956c3a0fa1cb461d56b598260bbc5418b63180a14ec23a857110661ffc94996b48e771abc39d86fc8233028408c4b6396c614f461d8baf187246d41778a8306765a6cb5fc72d18795a6e1ba91d3258d2d8e5b196bf0e5a5afc61d969b110e2204445888d107e45043a087430ae211c45d786b118720cec3148641073a0b643358c130b8a464c33e86d8ad83423457f56bf987a0bbc54185530a2a304c2b39283083a18e47c48893113249148bd8741183e5a6c2b784911876140c35b93c703464b9ab5ec6f10e5d2d8e2a982ef0a2a414c2b385531f1621cc5b156bba59a534a5b1cc1305de2a0c5b180bf25c23a7ab5cc507209d5ade32f8456ad6b21cc5b1508d87560f1c8468c30a92f104ca4b520b86761ab436c47ed8c724912177c2ef18251c7e313872d09610bbe3f68c1f05de11d49058c290a76484c8a0882d0e3e15b2905c7ed183e482c2ae8c3d0d8a47cc44a883f175e30e4b59c50720f1482e90596b18a8e05eca3d42ef85de41c4602920b0fda307c35b85512c165acc61e42ef8fda307c177871f8a0e30e2177d20b180a154435b82ef2c1630f2177c86f0fda307c3628c3920f22eba083c71f020e0bbc20f84210f11482e61d96b124162204b4d520ba41630f43f68c1f20e25ace8f98c12ad63150429e8c0518525aae0bd9190a41730ec9059699871e5872905cc390fda307c28396990aba304c614920b2d0d5a7e416856ead33150429e8c052b9230a2ac9c6bd0e251fb6b4f8c3b2b261fb461e55938abe4f8a3f6cc392d3e30ec6099699099e06fc35e8713112a1ef441f96ab1852124435b87ed180a154457f8baf0d5a0cec92c86db1862140c10c84c7023a0c323f6c6bd0e26224c88f841d11321d0444b87ff0a7611d4763920d2112147c233848d091e142404783dd2b261fb2b55d69f2cce30eab4fcc392d5a30f4b4c86bd0e26224c8bd8895107e1aa4b558c0509225a7c2ad8c290a7a49ccb58569f8d525a7c30c96b198625abe2a99258ad575aac61e96ad8c825712b55cc13224e47d461456a98d721672b53c53d24e55a9631384b0ad47083419756a1a2f61beab4fc6fd0a7a4844614569d8cee1bf2b4dc85915fd5a66318969916c618ecae28c3cad3356bc61e863918255a5e35b856f0a0615542638baf023a49d2b4ad2130a7645044169264ad2719ac33786270e5d45ae127916aad23022c060568f881a011402880eb22b15a363978668abaf48442bf913709ba489a42dc6e52426122c42d487f90fe153caeb568b8a0e47ba3c4c0150f1205c2b44c6292a9a1a8485b95e2ac9b4a8c10c964d110d5a1e2459192ad0b550c8d29272ad07171487e568187560474265567f898a12541e4567d81fa1d32b3dc41b10a159e687e93fb0b7959de2aa8960acdb48e48ed45f186f617c2902c62f2409588630e9620abbf1b94aef55e38dde578ab1ec3892c7955f6316957ca19b1bb486654b7811e52daa32c0dd28c9453e306914eab47183cad1553d85f254f2958c61d256154e6396953890ff153c1b2818506c21a44b36887ea6e301349b84443883614ec221458d8b8e163491b51c58c3a4ac410c91c4aceb176c8a348378c3a171c9588837246d59ce5c48b9b07ae2dfab38c411090d56f636495bcac9f593c438566fa23e1c7a26dc04f0096136a8f2d1e529b956d631595b48b3f176c2cf47f788321fdaa75c47529d559b6301870eacd720bc2b65661811e5982b34c2830691493692686f8abeb1adcafa56678a9e581ab32d4d31d85163641b858cabeb1554afa566387460f22b30c1c10f0d) (q (ReplayFast.packedGroup 6 0x45649ac575385b233342bf8cc50d522cec936888d0e860cd41ce57518afe285416c82e717322cec936888d0e860e5c1b58371186e568c55f574f944a171c518574da54e0d9aba5d4ef06c133362bf8581198e33342e38cceae931a4c35085810b0a0cb415e9322a81f503c6a357478342063c8f45745ae520cbaba1c53b197d5d061b18366ae7f5cc4659573d8a7a150462f559f8c1a17fcacf57318b0a160cb984da38e06368ab9dc5ff0d1a069c0d4870eae7301e403886930d3e1a8434c868d034a06548f5573783521152b9ac269225d5cce349869f0d421a6434681db03aa47aab98c95922c14cee34986a10402077c99d572f81ee358ab8fd72d1b73066409481ad23d1348e2bf85811c2635fc6dc8d2306025c62b7ac6a10d260cac1aa809b2dea5c7c1c9572d8d261a8416082bf06555cae19182d2ae53076c100572785da1acc13e821923be476418257259af216246f257238d3e1a34b90c40d098d50f6088943cae3f181c307823d05a15c761808f9ea5c715fc971571b88265ba2b8ccbf917de171c5fa57178c0a182c33440d3a1f2034a971c4910d724b8ab8acf2d1e860a5c7114f319e62389414b8f44ae27188416251dd89221adc97150f980ea47741c090f904ce0d0ab88c49122a1034e8ee838121f2099c36982f7232e050c0bc9419283655341b195250522034c0f950ada5ae1bf2822d57b21593a768228e9d08c240eab87d04b20821184751521580da01c4289921500ae014cb86c4910da61402b85c6cb09325572b84c06d00e2144cb82c6cb09225572b35c53d2dee59aa90ad21512f15c0e85382eeadef447c8bd920d0cee5bda90ad70300da01c4281898b0a265c1490a898f0d525c22b82c98b2e0a1ab44a2570580da01c4289898b2e06140cb82898f2e1347bc4b991470b8a5c244c893c38d7a4f0cb8357098b8a262c322855905de25fc35f853d0dae4a142b75705ae0a1cb44c85705ae06262c011806f0a061af4b838895107e1b5c2e2822321f95c0e4c185032e06263c357898b2e0a221c440883f20e25c1c4c8864505de438635f90e0ae0f18e4ac9570591d2427c4a25703ae062644396864500de01c42f291b50c4e1904a7d57038a0618e44c586bd0e26225441f907912893dfe03680710a25191632286c92b293de67bc84611efd51f6021947cae030484007821eaabb014c02b8500aa5b489406144538da60be4352443d8316114c34b86a32ab910ce21e843310a10df61be952cadff13447854787829a1e1aa5ec0572979591e30986052c8d57f6afe86091ed158ce1169632adfb0564a2a56fb9126425cb7cc36f27411f16a2b87c52a650ace37293ab0d025662156c2b30be60ab2871c27d06f218ec87150818c6609f43119080adef14fc90356f58656079c1975459a8b20f72b79d2030a3d200689c90f1100158462ed9610ade319e437b45b18d8e16c2b77d1610dda14c429a8429085615a4abd86cd0d495bb612392fcadd71adcb05559f816611728bcc6e70dee2224440959f185144a62bb86192252476a223d179069d110622385eb08815ba62c0857f0bc95b9e8d592b0adcb09f41b790e3a1c65b9433c931aadcb43fc33990e2adc7420c12545fb8aee186c20c85faa3a3209444c88270e8a4742b70c6252a9d1cee35c857f0d9a1bac302828d228a1a9439d954eadbf0bf41478362a71f18ec8cd91650fa619cc9c756dd88462112b6dc3bf09955b6614b8cdc8b6318d42d84e29843238a2b6bc41d0a3d1f3e04a803286a31a1433e83790f9e0d42a8fc6850cfa19dca6ac36f0bc3547c92a85e10ded152e212854b29a95b563fc96688e47158c39156d3ab1a4632b68c86f07961fbc98756cf9cce071c77154d78c6a535a15ac63d017e0ad2aaed55d0e555b3642e87f923b51e360b5841d21861e3488f90970a461a141a848098d820f5c31a8808a2cb49b48b2919aad973db47c587211f1144ce3609132a22715dc88956c986d20caaa7dc66729f619a2b63c61308a95b1613b9152abc303ac15f95e0a9bf074ca6f56c181aa39aab0cc5c5079656f2442d61921da101c44248678b8e219a404c5c7101158e631d9638ad7f0a740708298abdf1a9c34895eea4bf450492f51138c3a444ab4bc6390c762d6ab2bc63f24b9556e9a68b88a4cf1af493353098d7a0dbc38b52dfa50630528e8c36f187142f631d908d86e645c261ed0f522e130ee13e837b069930e68b887170be64c22618c55d2b6130a61419598983f1d043e64c1380fe30160418200975f03f40a492de8e2b1b8c31c84190e292d8e32190cc95ff222c95c46578cae1852541d1d10ed5211631495e2908755a46f745b990ba0b742dc47ed883a1fb22e8c40707cd0bbe17785d118761ac45d745d185de2d8c61485490926174429a88450a06210c60296b5175e0f1c3598c30908b1a9c5b18c290a92124c2638baf03321acc4b08c309087304c23a8573108a5a922e8cb631852180c541861685df2ebc2e88c3b05de5a9239dc3bf2af517462e88b6318521cec602921118721af43608c3d0ab2307a39dc5d116c630a42a4861f0a824824446874315fe1aec5d78c3906761af41cc8c3d06d25a5cb0145d18ba2301442186b90d6e30c461d861b0a82304c23a873a908717446028b63185215244218c3b0c3e15049048aff95fe42340c781991ebd) (ReplayFast.packedGroup 6 0x2c14599816b149915d615786070d3e15fc2ff85850b061a343358da70aaa44241b282291afa35e42088575052e33e40d69159099515d620885031c123354303860f0aea15fc2c08909121a2d1459d8b4115e62c14b9886ab0d7e0cec1768b330dae36dc4388167219e425c43194570a2e2b7c6a28e0d2a1a0b426bcc69f0d1a131c0d18d629ad7056c6b586610cca0abc2aa8e090bfe44246ff869f0d1a15ac6b18e0303465cec2658d73881a453a6b5d6a5055d35a620a8cc69a4709d4b8d4cc784e65ba20adc2af198e1a7c350857f0bfe16142c1868d1a4600fc2aa870f033606b46b4943b2e92132c263840d02b6144c1e4849d016600ca6b4c69f0d1a21540b384c69a470abc66394290c6e17fc3468d690cca1c24383819f035e348c42a815900da01d4a5f92f69a4717146914d69998e18dc157869f0bfe1a346b48045229e01c4042840d05d2155488484c728325c7a6b4c60d0afe17fc2c084591ad256946324d69855e17142ff86070cce331ca148d690e065d426b4c57f1ad2285450c9731196614ec67a8dfb086e37926b4d7652e49331e1578cc71ad235ac2aa858119960abcba9861d2e9e288c306857f0bfe1614346870f2e620d94b8c8229197a3104359821904fa35e429d95a508ba323c1d595df1076163a6b5c2af0aaa331c2e38581055e17fc3038d692ea65d3c511860f0afe1614346870f06ca0bbcb8c82290f8a54dc19d8b9d06d20db46b582cf158a506411e95252db135a62ff82af0d1a331c2aa870f0b025d4c2bf8585034e5c6411482191a8d331e15785550c6e359c66382af0b8a17fc303866b0d1a1c3c0d38d5f0afe286450a97311966183434f853b18ca1134b5a4d678afe16141144cc78afe181c2ff85c50cd60abc3348cc7190e1604241858307ca33146608a151ace35a46ce85a707ae36046508d73219e365419d97189ae71a4c34f8da29ad315fc59d85811982286450a86930d3e0b7414b8b9919de169c1eb973f19c1359e2bf8b3b0b02330450c8a150d261a7c6b48d7305ba169c1eb8b991ace5cfe650823d010e368e09d851109f9331e2bf858318ca50046638cdf1ae210ec6b787031af1331e2bf8b3b143228546638ce90e0633d429d973e998f0a5c6cd8d990876368a31bc6070afe17fc2c0858500fe01f411385e5198e18dc33580f3090a03dcbb396d916755d9e2bf858300fe0f242c2807d27eb089ca07463780fe16042bf807d0bca161415782270c0e18342ff80f101f2199c31b914f27ea5694bb297250e065d9c2c48dbeaecf35d466f84371ae15d96b978589086a35d2b97cced087237828a7c60d0afe17fc2c1942708b60f2231bc07f0b0215fc03e85e50bfe181c07c866705ce44bc07580f101ea0b64157857519822cec5cc82790c6e334466e8d011a920aac6a8839b0e06453c3ec8d5f08663192663c07f0b0215fc03e85e5198e03d46b14cc780fe16042bf807d0bca181c2ff972f0cd50abe3978cc7055e384a663d415198d5a362bf858104ea5a32bb1c45107915d7e34f868d09915d466748dbf086e371ab46c40f0bc952fe349869f0d421a6434691eb057e0b041994cc78afe0abcba88d5128765a34053819b198e00fc0d89731297d53c635f94f0998f0d9c965975f2ec6331c8e18ba2aec7427c35888892aea46ac9588b98aebf2fbc5fd8b570d5e55d2b46d68d055e50ecba8975f2ec65d94b6cd6d91a955d966898af2aec7354402081af035a5cc4bb194bfa97e2d1abb1cd5f1aca18342bf85ff2db2369c6b48ce30cbe116c6cf843918ca08645e256d9adb2351abb0c26904955d7eba882af1ac619846b2575d882a5ba2badc265225d5d462c085852ea25d6c132824b2eba0d9c0c992caaebb5d441578dd50cc2375abadc6a12ea21a4c1959749142f055c50b575780fe01f4b7457518e5e1a4c30386a10bfe19b407b97572ea20cbcbacc1572e515d5e34986a12ea20caabaacd6f1b320a5c67457518c0e15fc2ff85810cda19a420982690bc935ae6ca8d6b052e3392ba2c6192a555a36303857f0bfe1614a1494072d195bd6ba2832aad931a4c350832f287616142c196f5022200caa5fcb330a7a357a8acc44d0791381e34f868d099533362c0858309d60f9a50bc0f52e51284e30f85cd8a821bea157c5c52eaa33342bf8e07198a4564a5f857f1c0e456450a8cc52876183c35082af2eb60d9ca778362855f33348ac8e070afe33142c08cc10b9a173c15782e92eb60dfc1b342af8d261a84173912f2d9216042bf8cc1173218dc16c86a9142e284c59d82e90c4249b413c80d92ea222241a0833b0f5e1ecc3a48299055e1e64a2554bf8afe1aa434986a105ca099459d8b9906560da48b24e07a2b2333434986a10b021864bab82d92eb2332c162888d0e86381c132832b06d20e6a703c5812eb2332c2e2915914465d5ca1d97492852181c2ff872f0cce348c70380f902aa52fabadc57f0b025c6419d8dacaeb3171c8ac97572e921cbcbad8ac92eb2055c6b2575b8b8e16040a18cab285235fc2c48deb21de37d41eb8c8eaeb306fc6f78d649447288c2e38a2cab4b569463657578b8a5d562ff86072d1945662e286070bfe4564b465753968a171c5a0535986d20e628acc72f2ea61604ba785c50bfe181c33380f904e21a7c2bf85830d1a50a49828d7f0b1237ac022840b0792))))) (q (q (q (ReplayFast.packedGroup 6 0x14349869f0afe160406f83f106c2200c6af84af1aba35cc6b184bd0022345469284fd02a21344b3e8c730b9631d2008c803000a0d846af83cb1ae6358c2578d5d0afe16040088c831a8a0c646a686d51909004600283611006357c25e8d150aaa12bc6b98d631aba334406f80490b02004464585c7191900460a8803907e21abc9398cd5110e096ca3180690022040c08087f307b655cca4c4d738afe160c20785530791200e1b080050c1a02e423880df00920114307857f0b0a160c4018c47095e06540d581a5014a346c1e48071010a103c0198d3f81f615fc2c282271a3235bc6e58dd504b6518a68dc0b90aa6311a401c1a9034e373a1b0c0b908e2001429c83611006311c0c881a71a7d31f634f857f0b061a34b9083c8988f18342bf85ff0b06116c1e480712e4620160948db6900734ec240853908e218342bf85ff0b06116c1e4840d0ad63572240c19b1aa10d8629c860d017211c4022869f0bfe16142c18169011e14d42b583610a8214f462389bf08b658fc01980fb0902069c6ce8d1b28cd120658b857f18fa16145e48229237d0d862b585390d3e18340b4853508e215fc2ff85850d1a0d8463e8c810e1e2c5c5e482290432351c6bb81a71ae50d862b585390d3e18340b4853507e2037c29d8481011e05a405c80df100620143af8755297652dc05581bf02d636741b08ceb19ee33ec6dfc7210acd0d8630786a1034e5cec1b08c169b3b06fc6ce8d5d1ac236be27385629b371c942b04d878afe160c20591589ae337f42308df09aaf055ca454d418d3e15fc2c1868d081e5d8a698d32f0151346e9ef81729a0f014c02b84fc99db041409a47cf80de01c4b744709acb62c421d3c9f70a7a2882002c0051a36355c0d18dbe857f0584a3b421b85de30841eb8c14821701440854005800a0e9c6d7825d04b21c22002cde71bc20e9c6d7814f000a34c407e92ff0242086c07297491b35086e07e804b1bc20e9c6d7814f007216042c1876b0ee21ddc86f83ed07e2377c1f384cf026d00166f38de1074e36bc0a7803900a6378c6ed8771057e001468380490e8e1d546b38d710602514c0908d4101f6086c67694c72e5e37946df421b8b0a160c01f87ce800b15fc2c292fb1bb61dc46c38d9b1bce378415f8de300a60e9c6d7814f00720c04a2981211a820014007943d0e8e00fc3c98ced052e086a6c3c3a71b5e50a46b894531a820794b969500857f0e9c6d780d901ca037c0718d9b1a0e33b46ab91b3012607646c382bf019d376e6f38ddb1bf5380e13282bf225d37ee6f38de11bc60e9c6d7814f0072181c2ff90df009e01340248ddf1b0e341c6fd8085081244bc15f866a9bf700e46f38de11bc60e9c6d7814f21be013c6ef85810b060f926f1c3ed07fa0fc48a78de29bcf355c1d380f71bf65d240ab820103ba379a6fdcd671ae237ec6a080ff074e36bc0a792ff02421dc43ac8d9b1c0633b4991c297262f023407080a8a5ff0e9c6d7857f0b0a0c0497dc2291ae137ee6fd8d56a47721c436b43a7874e355a8afc76d29a50e9e1d38dfb823a1a7c346915e874f0e9c3aa8d411bf633b491d92fb1b3548ee070923b28554bee6ab816310a948ee2bf8585052e4bfa6fdcdbf034e355a6f2c19f1bc9376e6f080df01c6341c6768dfb1aad0e9e08e869f0d1a1de41d38319062634c46ed94370386355c6a0915f832a132a1e7c1d904010e9e6c383a7079e379a6f4c1e524750f3e18a8ddb0f3e15fc2c083cf00c605446ab8de3295e0774a278ddf004e457c6f484150131457ea5885a71a0e08e4074936e879f0c546ed879f007215fc2c283cf22be4bec10292ffa62e35c297dd3810466341c14f81ef01a90f3e1e7915f849e0944384cd712852366a1e7c0d900fe01342bf85810e8e1c2404c8de8874f361c026879f0ef200e434986a10d3216043468d31029203f4a1b8137099e4bec6cd825126964c8c03f80d922be0e9c3a38d071bbe0a941e792fea697052407e8137099e1a4c35086990b021a340418167074e378c9a58ddea2bf1a4c35086990b021a3403f80d901da0e9c8af8746a64706fc1008d56a5f706fc98a8d56a36708b48d980f5066a1a4c35096f4a3670cd40ab93229c13014c0848e091b6d457e6f083f11bbd1c261f6870907ea453e6668dde9bf3063c0848df89c1307646f74e03834e36fa6fdc60d0bfe5cdc9894df980a647a26fac177222137ae35986b1167136e6303860f2e565cd26dbc0412e8d369e0208db89b47014402a82d6830f061c02a86070c1e0e148af81878d42061a6cecd2503823402085c0410b0a160c04d810b006536462a984869aff09f4af44d399a5234e42d38d329ad735ac6f64d459a8a35626becd7d08020ffc6fc4d7da5f6380a6bcc57f0b06500a6b5cdff0b4e36226a2cd490b4e358a383c7071c25335630c86af29c649ca384c3fb0802378a383cd910b4e37d20c3c1872a9906267098deb0b1235fa0c3c1870312444231bc60f0d425d2a2bac1df21910abe95896312741056e15785ff0d1a056c3848707035635920adcd6b02b618dc2ba865f055e1a7c2ff868d0aaa442466a84c3098e103c0d6914e99ab0abca0a943b0bfe44241b285550afe1614a038d6b0c6e1a4c303860f0d42160c20a96e900ee020413497310a260cac19796c92366050cb948d3b00660e4c16880932db2) (ReplayFast.packedGroup 6 0x8040f081d90a0104fe022860d0d3e1a842ff85850b0604fc25b84af18fa116c6888051264a024c0ec81d325dd1c9630385ff198e19b209fc57f0b061c941e48d1101d21a7c346813f02ba4b9a392c07f0106344409fc20103c2383a080c54922c100460d0845a8013001400481010021048e34986070d3e080406281dd03c649e427e8d9a8203001405c810116f6160486e8d7101721a7c2bf85830d1a048c263855303520f24b9c807f010652d2091c58121ba35c4022860d0afe17fc2c1840d095e0f2422d81910d3e1a8430685350246046c2ff845b01de16142c1963f0066523434986a103c6465a080c00502021a7c6bc868d098e04fc07b8d870b024374392806f0afe1614113869f0d1a131c07b81650402015434986a12872348c6c7878703c60cca3c3c0491a6e33dc6f88d211c1a036c1fa87668e4b1a7c34684c702ca02e402286930d421a648f580c5818a080209fc40b01ee05946c3813f03a2080209fc05302ca02e402291e926aa04fc100412383ba36ba080c0051b0e02e40228df9000a12dc2bf858308160f242178d871af2160486e80b90d26183434f868d09fa04043ab94c719de33cc66c8cf509a233dc0c7853519b6158404781c10f0e582c29e89ef1009040600284b70b0243740808a2f0d3e1a4c27e80b90afe1614402806f13c6089c4a788f3043235ea080c77b0ede12dc2c090dd0d3e1a4c27e815d0816361c6bc80b9008a181c306818f0a6a15842b181e30e4a20140d1865f00de06fc1a1810119b633bc0918cd88203012401b80db1b9604046d895071be5040606d803702ba03dc02480b90c0e183c1f981012a260d846969413219e349c69482051796198c13a82d11a56021c14b82a511b92f2e69487a11a7208da080c15d01ee15fc2c2824d010e015408082271b1d040612696e88023160486e8d5908c2356c6b0857f0b06102c1e4842f1b0e3374a6387570ede35e434f868d0022345426381b529a6518469240119b0e337406d8037081615fc2c284b71aba0fcc0088d252a2609341138d472dd2096c6b140118f42337406d8037017215fc2c282290202351c6b186631b72352c6a48257054a530a004c0050b02002400890dd1ab1040e2b58d5e802300142bf85830022102c6c383c9085e040c677932b037e03dc5e58d3302ae08025e5d4c70eae1dbc9c194d31a86063c68e41038816361c07b8d790172011408182bd80ae1a4c34f86a10d321a348f48129098e33348f5410380ae3354062c1751be90046002858121ba001400880b91ae6040c623401181722dec06280110207069c6e140118172004406f8049008a15fc2c18d1b079231f40388085081a06540d58d3f23d103162c090dc8023160486e8dec801302e400280110206002406282bd16f706840d28c46857b002406283cb0c0e02e430785811a3e0af46ee8bcb191635ac6c482d705562dea645c3191a6a071ca1a4bcb9bba36cc5e583951b3d2f2e6d98d1f1bfe15fc2c094291aea0c045e68bcb0b8e2f3a15ecd1f017216042c28c83057a35ac6458db3285235d41808bcc991716044e380f5008a217c206869f0d1a131c0d497332191320e30385ff0cd5031634f857f0b061a342058d7901ee0f2421780c5265606fc641948d098d320e062857f0b06102c1e4842f265606fc07b80c782ba0802062cd87009233e41fa80c719c6037412f80c51906055c0e893909907361c66c818f19ae1d9e0a4967c818b03742058d87008a336c0628cd903824c0c3b1876f0ef6048a062ccdb011e097c06e83f501ee012405c805322de055c8f480fb0212335c3a6814f19ca433c1368ce119be0a9410280c526ee03263d28766818f361c67c840b017201140638cdb011e320c064805d01861d8c3b7877b0246336402991e910be0424672814f19ad03266c380f7008a032414f975b19c2169c1558ceb2eb2336c64180b90d261a7c35086990b021a3467b81e3119237bc0ae91ea818f361c06381d719ed03266c380b9008a336c641808f01921d8c3b7877b0246336402991e901f6042408f8cd6990703dc0e281c119d65d6466c40c79af203dc66a40098012036c06e8c831b0e198c67140098afe160c20783c9085e00243ab8763298e320c6bc80f71b0e198c6718c8b018a031c04781bf19b6335634f868d0402063c668c165098d322e14f82a52e6a3382004c57f0b06103c1e4842f001206fc9958c831b0e200e32f8cfa8247534c0828cd725d6322a004c76f0afe161440180090116023c6418d8719b6063c0c98cd71a46048ca0394249007200c2bf8583081e0f242178581018a1d843aa80ab190603dc10080810bc9322e25b8cf2990733c40d38dc6900715fc2c1840f07920a7cb9a88031b120a946cf82731ae618342ff845b01de0ba2401c29f2e6a361c3318803006e33841528ce29007200c07b829f2e6a01246c08c831b0609741b0948d1b15320e07b90c8900703dc02482a50cc6200c8648d949007094c1b0948d1b410d861f99504820715fc2c18d5b0816361c1e48cdd085e00dc04580db01561d5c3a9875f018a0a7c08197351a920a943318d4a82071dbc0248d6307ea04046ae84b71a2a534c69281031a9a053c130874a82070c646a482ab062a3552080c3f50f420124a838d4d2826351c12d95131a4a0c5418c8d5529623522008c3cb0092)) (q (ReplayFast.packedGroup 6 0x33662a484c499af01d403c96170a2527b602080450d6e27b424989ff8a8e132a4f6c6b7008201144f689ff092230c62aa84ca93ff158cab649ed80ea010402280792b5e23ce28985550989234e00c80750082011403c88d3139e28a4ad783910a2627b42628539186227fcb438821101a4c3c1eb8a1f11e6420a618c041008a124ca668c3099ab1504b504cd192922534666c48b275500660df807500e6080400c4cc78c3e48ba641c1c11dcd006600c81bf190655b42aa81bf06ce472a00cc0192ad9322e35184ca803306fc0208045098a4754641807500f2144c0df8019002e15640c6959c9907192403a80730082006400b804500f20a2c1c38c83098a322c955944f0a26124406884cb05a61a4442a832c9917010402286890d2a132a641c38705ee4a9a63ecf0f25b23b72623c36d1ecd2f2e195877c96f71b2c98848f3871a01cc00b801d269a0924a9886612b5e555a40bc6190c4223da3d6c6a927a11ea63108d7e8f2f022c06d8d312d211e1e2bb912b0f52477a3b9d2390dbd1dbe3d692b08e571ad4ada44bda38e4e82240c37b05da4952228c05500a2184c30482d6874f100cb31432b806e0124a0b42bd86ea0db45b44233894e12e43524127800a0eac70341258cca3592091c00507565d7a085c3a107b1040e02e8132820300141d5869f0d1a04a426540e7a59a526a058c3f521bd02be8579436812703aca85401181fe1d32005c00b0465002613a9198800b00140918093015e0024058810301ce04040ae86930d42042c0088c83010a380c9748e090665042e022815d01d2102c86794230401040e074810102ba4cea080c79701cf03a40b2820102ca014402280e9081a021c12684b718fa18342ff858103b207845e5845b21ba502c3328df11a6e38346908cf71b4a0fd40708766818b077c0f0872a8163024c0028d79095e002405781a9034a00440418085080635f40748051008a16142c188f3040200cc0ec81e1019a502c517912f1b1a33dc6fe8e011a6e38346908255006e038c0a89222801302bc0498009000a02c42578d790352004403f80832e72040410040b18162031434f868d19a103160738cfd040206fc0628053286a33fa062c0e704020114349869f0d421a6434680c50206069ca1791ea820731f4022869f0d4206ec0599111023604060ee8d0c8163069405840e78afe160c03f8c8a816301142ff868d16f6068c0c781010342102c3878805057a0e9a057c0930246001405780b10cbe2dea058c0050012024c05780b1081e15fc2c183c90d3e1a3497340b1881e5a342c1857f079216042578165188e179413482010162078c68640b18d261a8419540af800a103c2bf85830792024c022860d0bfe03a405780b101ce12bc0b2845b17960802073c005012602bc3c340b1881e12dc00840af8cbe048a049c1230012001434f868d1a0202bc05886612d1a024c6bc8125098d024e00281230012340405880af081e5ba46a68d4b1ab634540a785830afe103c1e48051008a18342ff858504d209bc6a48d471a26039c6ae84af08b6024c01980fb024251343b940e7809a352c0728d150072140c1fe8d41198e45aa058c57f0b0602bc20783c900a2011430685ff0b0a12dc25e8d5d0162356c22d83fd01ce024c01980fb0212049c692919928120534126826904e6351c6a48d4b0076081407293708163197c057c1030cca102c6c38d791ace351c34f868d2db202bc05884c6815f361c66e8d4b01c2359cb6c8d630b0243746ac83f5009e15fc2c1840b079210bc0768d4704b6011425b810b1aba02bc69d8d4d011a057c85d80ab219e05343ab8d491a8a34943d08205046a0a7c8ff8d608207114425b8d5d1ab612f408144519ac6356c1ff8d1508a233740718c830902053c0a88d4d2d1e3572240cd671a8e380c6a48205009a358c12d803b008a1d1c3b68481266e34ea240ce031a9203ac02885850b06026ca1e80331a4a03ec9b844519a2a11440a3814902a234946ae840d0a26139c6b0445180a2160c2c28045012600cc07d8d151ab6358c6b38d470d3e1a343b780e51a96380c6a48205283e0a7c240881702421dac3ce93771ab2100c66684512625205ead08d1289031a7c350848102351dbe6b18d671a8e096c6ad83ff0ede01442c18585008a024c01980fb0e9a34523cbc69f0d1a131a3b7c69f0afe160c346804f009635646928403199a5d8a057c57f0b06102c1e4842f1b0e33746bc869f0b021a346ae84c70802054c36a810b1a76464404680af0eae205c28684cf1ac243bc6ac856309a207bc69241238012048c6b240b1896e34542bf8583079210bc66e80450ede1dc43ac8797016202bc070800b1a964dfcb478d4c8edf345402894d31a4a50f40da41259b0e102c3318cc719ba352c070857f0b060f2421784b71a4634546a6814f01621d5c3b781252812344a663c57f0b0a501cb6c4c8b8792311e30685ff27e12f2e2c2858300a2024c019869f0d4207640e9811a91e7014434f86a1040203140ec811a8f0f103c008c60d0d3e15fc2ff85830d1a0f2497385530021048e0918004827f0764aa34123827e1e1c688840b01ee15fc2c183c90d3e35e434684c702ba160486e804500a2048c7074787827e160486e816501ee54a43c38d10874f160402880551a12343c6858d030b4e0e9a3c3c6930d3e) (q (ReplayFast.packedGroup 6 0x1c0c7a9489f8c4e1904334488384f21e1e16e872b8c3a1e1a218c2ed26390d4e218837311060d4c35e83adabee0b743ed435392be220c00c91af08620b741b982790c760eb4371804320ae227c3618a290dd21cac3138a0b143618743e282190b0218fc3c389871f223e4c20b83530c29227e218888320ae0eb4afb88970f5e54cc514872b1415220e1d684311206010402288e111fe1af4afb8895107e41e42818507135223c2218c019075a24ecafa8019075a24ec1b2801911b60064489890f239e5bec4768716875b274c1d68019086223b44418923224e2462441c01911b6243c84f8887107e006402080450a92131449a88178a0641e2218c8f311060eb421888f70c76187c8ed888120e2227c40b88f0913f43e447f889f0d7a58e2218c8f3075a187c21888e70d7a282a473c63b27b510c613c863b075a1b8c8ed9129111210648d595750862422c4a44883875a187c47a918b11ce26042bb863b0c3e1b8c13c86f7110622244a191ab0f5e214410c908b08620a7247ac6e30032243c46d892b122623b484f857705da221ca8f886491e71abc35888f291db006435e8934902f1b149ed43ad92ea0eb44e989a10032264c48b43ad91da274c1d6881711e9265e19d86d891eb468447a49758032274c4ba890f12ae264e31d8373187a476a4bac0190d6225d49368881123241c4b83893492eb18ec84f888120e24232479c9d312ad167e3128043008a167a475d0b920e20dec61c48d3a3a2483245bc04b0ecd13263579208875b00fc02284250a9a51120adc41b0a7e491200cc01902b623cc1d686bd116e26942e284c9135a25d44c944c982b622dc47989a511d617141d686ab00321af437886b711a630c44ce8539132e13244c9d7071325265e35e84890922497c4cb886f226526960ad88b711e60eb435580190d7a0104022934d134a171c853889512ea20fc4d686d722661adc2818eb5132d22de2a888b69367012c91048b791e60eb445b85c70b8a279c2e385c5003241f444090712e0e27b245ed70721ea41f245bc8b700320eb435e88f313665c1c4de88ed11a6273c2a088bd2d0926ce355889512ea20fc89989b311ea276424884c8936725d424988d30992240a4bac6ab0082011444a8893107e45ec36b92730a0614e426248b7875a006429d88b712ea140c28389b32e0e22643a090b09367010402289cf137226a635b8eb492eb00641d688b70a7625442a889ce92a3422485297068993225c44a91ab107e1aac020804525621b5c28184c90d6e259245bc8f300324a240b496f710e20eb435e86ab0a76440c8539085224e106c4e28975116e4d34af785c512a125d629392cb12e90eb60ad89a9075a11d44e443ad80321c442a8872f0032056c4798551145226a42a092731102450444491ab0d5e186c02080431366163c7d58eb9075a15244fc91a7213659ac07f8814936723cc47f821912bd23ce47989d3141523ce4e988f292a31af402080450d5241f44438881107e450436b91330a0613242448493092248344ec48f382b600644d08551141e41f444090712e0e27022a8c6b711e5056e00c871102b61cbc00c815b008642842a885c51366254450785c713cf4d3450f4951803215444d986a90d7a171402190a113ce254440b89f31381254602180450312186400c864312a226f44f9c63927b5279e00c85c513ce18642e391a113db4d344e249e78032270440b91a09367056c51480432142282c30c8073007e011403c89c9234227e42a28425288e115a2a8c01902b6010c850807700f2190c2a88a0b1452272430c91a113f22544b748e128aa3010c850815b008a154440b86a90d7a01044f386d70a0613144d985390a8a27cc89289c093cf1aa4438886f22f641c437e85390a7a30c4b23868d219a5c1c4de49b38086428440b86a90082011426285390dfa5a1444090712e0e23b445ec219129115465078903139e5c1c44b91ab256225920adc0750082011403c86b70aa2288a00cc0190c8627b435b896b1466279c0ad89b3117a14fc501415b82b6254429e8a0293db00644f689b30aa630c603a8041008a01e4511c4c513ff4e5426549ed803227b451988f380ea0104022807913fe124447949ff8082011461849ed803222f4501853f12d6279e00c89d3142a2424951888923564ac42e2934d1445274e02180450d72168a4a8c5452c8e433245ec01911a622f451948d38926010402286b713fd22f600c88bd08ea274a45eca2d20fa222c3a08541008201142b6850319b122ce2bb9194803301d40208043008a01e44f688d319ae22f445984910a26131429c801913ce27244fc9687104a222c93985a3141500664f688d319ae22f445984910082011403a80790a26131429c86a90032010c4a885a38c4a168a466c5070d821b6a459c8bd13da234c00c80750082011403c84c90996140c28995af119a22dc35491ef0aa622ca45eccd713da234c00c80750082011403c86a70d7222f4ad78513098a14e44a889e71392282c4fc861927a9254645e95af12a227cc4e089df102e4f524a8d27311161d044a892651371254630c807500f2144c03b834312a223d49ea88f092a3010c668895113b2086419d85071f2d334630c93d319a21a1466d48bd919a22f445b88ab118614f430c93d30d0a227c66dc33b2c99335e020804519ae) (ReplayFast.packedGroup 6 0x268c481806d00d61f1c49f4829929239a23e3c05700aa24ac4d585030d564f0c2e285c70b82269a2a1c071090200943e383c9099224d449d890300a620a42a18ef8905301c424080250f8e0f244a6893b0992240c02b81c722c622643a085730a0624ac2b489431335150e28a805700a63c0c77d83a107de1cbc1d786f10fba20a42a147c7890213244a68903084a53940c281691246014c31495ad08aa06441d5896512be28443e3898292bf458c44b91ab12be2414845896692cb071c770495fa2c6224c8bd91da92b718a4ad6494d80a2132474b856912064a0c44c874100ae126402986d309fa140c2b9493b899212040128071085e0f2423a8935085e01b4035894d127610ec1008f72929b01ac00f80b6927701b403582011c4124d6028894c89931204481806b003e009403888b9138624d444b889923561d0426489d1124626541e480b71386008c037893b044e23bc4a58219211610ec21a8e26927701b40358571127608047ba493b9386008c037822711de10dc714894a9247240c212862f29ca56b40cd93c6899324d4449917b09922654249919102d249fc4bc88ef06f65b32240c923090222e44a58935112645ec84f88ee926b015c95790a7138e417c48e44819246240c31c895b126a257c358848100da01ac49f4481927626ac35e848125c625ca4afc93b128d24d64ad89351205256e491895780a2150423a894d9d2a2526036806b00ae08047bc4935927622d247fc06d00d623fa491c92311a2248c49a89611455250e2689034926b248c4e68a2b06ca262c4b1837b22c6224c84b93a11201248e481805700a624d445c894b1292250c28389231375250e35e894300aa014483888eb255e25e48dd891c929301b403885030a261af4971897911d6250e4379078924712644914935ae0e225441f86bd1206015c029893512ce250c24c88171245250e036805700a201c42b489ef0a26141c74c4935920601b40358935127f15a447fc20111fd24d631586b52e0e225441f86bd004601bc49d89350d5a088c2ce85c5132d24d624c970711321d0402b8053126a140c491493b884a45d249ac947126311d42b94477883211dc05d846c9257126402b805324ae1a2427e49238da613f248cc1972b59245e02b8051205a3a3c230902a9207159c48149139dfa1184780490f80da01ac100490380da01ac481820111fe26fc4e8853d1f11242645f853d11a9240e036806b0402240c47f89be9207008400f805100a623fc45c8e6b1f12320c29d8f15132a41b40c648ff80ae01447c08e6b08c23dea47dc56b1f0123de02b80511d3923d620783c70bc923ce90991fd10f923b615d911c91c3506c10048c394f21504543411582b2045499e48abaada1b340f78332909318e4245841d216a135c3b7c56b08cd1c9e8f380d501a2121c04e864329ed1a7600b949687b31d943f180c3001a0f6212bc2570546530a2d5c3a107de0eca2d0c03701b61cda2cfc7270ac9154636984f709fa050c2b3452187ae4c3a1a9c5ab1092119a008c27d05da0864359861d1112221c44091ab0f5e1ef485c908b05325afc8e4830b069e0fec12e814f00210abe359827d0ede47141ca82ae856b005c34e90b722ed0ac613e95cc842f4e8419d9350819f3dc41ca8f5880f30fe41d7407780764b4a03ac14d026901ce3e68745104a223429080458bd61bea021c37f0c860a2c1674041a28242e439f403f834606640f940359e9e39742308f4c803b005c02991a2803700f421b83f724850066180839c802f005c4af8551002e2594354801b06a625ac3208019121e007444488870f6620fc89988e1129a09e416e95c511560ac44a4401d802e15444b2926d11c1006e00b895f0aa2005c4b285c50036255c1a9896b0032243c2e3895b2ae256f4479822d079622ac1b891db11121ecc3ff82b51291005e03a80770686005c1a98a2d003a274c50a401d86a60cec00c893f11da242200dc043008a168200bc043008a00742d0807700ea0d0c47a8017006a006c00c824b126a282c30c803f130e0daca95403f8d9a0e0c8d84035803224d42cf8a0b23b622243d7953311fd007600c807700ea0d0c47a8017126a17144e98a0b238623fa00bc6b100ee01e419d801d0b0e18648ed8889110e22348d587bd107e1d0c01f85c50bca1b6495895430b161b7c33e867f0d82085c1fc830702a2010432f8399073a0da49b380170abe15744dc93ab13b1005e00c807500e600d400b80cf040239748f88049054e1eda020d1db111a1d0c9ac9082807f0cec00e91db110e20fc91b807500e600fc1008f56807f0cec00c88f3126223b447d401d8086011401f85a1007e0cec320801900ea006c00e807700f20104479824b140e57141f3851313be141c7d78ffc80830064495807500e6080446183711e920e643ea909728ae0e0c4c0403f803200fc4e9892a807f1ac42e2807500f200fc28989d3008201144ef84c5226614e4979403f8d620cec32095c5003201d4039803f002e0114067820111ee167c46183711e963d6470e91651cba197c05f918f1e9d23de03b807913a6179247ac55111ea274c50748f58aa228a419d8019127601dc03a834311da240a479c6c90c82007403c85bb2b8a0f8a478c2ed28ae504418248ed8032010c16e8219235e3e3a473c6b32559216e360885a91b7)))) (q (q (ReplayFast.packedGroup 6 0x128e83c927d24590abe17682ae8137191c145837f04924b2c38c809b05ad004e009823682b71abc656855502b632fc2a98c6f2426209c3a28821101a2a5462185ef094612ac6708b4704fa11a4667872f0a0e5b4c7654ce1907e339265fc5390aa6056c3578cad197e21644458bfb0e8249946364cbf97f62c4a656c54902b6155435784a309221cbc6708cbc97f7187c9d49212952b4b0c0ad85530aaa14e46568bfb18de26dc5b9899722aa2a548b48b12995b4b0c0ad85550a9232fc5028b93132e455429c8ab722d22cca5fdc6af2426208441f85ef02b615546568bfb19cb5acc6674cad8d5e484c412888b02b614e483e885916891abe248815b0a9232642a98c570aaa32b424485390d5e22048a0920c99c70fe41d946af8922216459445ef8bde12440ad855318ae152464c8555240232b22f7c15b0aa615542a486c1197a31b49008cce82b717bc6778ce309521244244868f0aa6152429c8bdb17ca2f04679815b0d5e18cc5f58ce517e117be6778ce30a92155476484910d4612242a985390d6233d46798c5b0c3e4824952888711020da483887130bde18ec4328b8f05da4a9c6154cf58ce61b1464a8cf3a39a4f749008c5299df15542a98ce318d615242aa848919c633bc412920d197533be2488555113232a42aa91f3191933962ed859a99c715242aa8ce30aa612242488ce50a7233bc44c874124c933be8f98539190233ae35e850724be5a7a672c6bd192e315490688251132589463c4ce38a9212442a98ce319ca313c83e888120e25c1c6384ce58a721aa435e850724c5338e35486bd091219c2670c56123f5337eb2284c699b71b4c36890ee99b30f2435c84c699af012ca8b83f3243d3346074950a987b04140e081729863496c37e4c298dfa1c5c8b8882525752dee08e84c69467139c516c1dd2a8d28a60f18dee90931bf440887b107ae212237eca2911324b1c37e91710c72323237ec899258e222c29e86fc945328a4516862720d528b644c9163258e1f3461c836518290d2e342834a9453155444c92c70a72222c37ed1630e2e45c433985e70dfa3232511c36b22f1287e8579486848309042ef95ec8e73013439c892294371b94b3d47fd8c3e1ff250ac36f21fe224c84b917b0df2283e33c9086941737dc87891f2940f124486947fd806e00f420d853f0889163eb1d908a88cf18648ed91a5007600f4357858e82070704082875f0eee040ca1f41878d8e0f5c31a841d09161ff42334017802e061a501c01729dd27e600b97328c6f005c31b49ed802e5cc239dc0170e75279e00b952493bf005ca5e49d9802e41124e9c0172ddd273e00b968890ff005c43f49c9802e592a4e2c01727d9270600b957a937b005ca9f49b9802e446a29bc0170a6d26b600b963c893f005c24f49ab802e56224d4c0172b95269e00b95a2934b005caaf49a3802e55024d0c01722dd256600b89588147005c051499d802e50c2292c0170a49265e00b926e8937005c24d4995802e41a24c9c01723d5217e00b885e930f005c8314983802e428a4c0c017223125d600b914492d7005c8884965802e433a4afc017219500ce00b8032810f005c043495b9c7a0a5c7d049578dd65832476d2c902d25bca436c28b0dde1c6416b82cf0136027c32d886d0d4223b24a8c8732dc5253673781c71dd525260a5813291c3058c4704361809e0d823c6c6e122510dde1bb878c90131aac40445b986d616e24a1c6b92bad24fe2ab96b492771b9461449358d625932495c6b1239115d6074857488a7161422943518c760d42442c55b1109132632484c882170fbc0854923849e530a48cc55916f5227e396889e922f160cb6e443d871210f2481c0db2d21127617d849c91ef074c9f748d98ab25c2a0f5c1eb2c8117d637285f4918f1b84acd48ab8d664712414c6b12a4d1f1e37295988f57563c7a147678da21eaa2f6c03d28d5006e00b841504e63852001c4372a061d5c0558003001a006a2c5d17b212e0bb49c685ed0691150e36294d489930be41c78289048622ac16b4481802e0614292906088671adc8358199098d0a563679594844f0d944b04035844e275c4818035146a255c4db8425052a45d450c4295844e275c01a8a3512ae26dc1138035146a2364481842529ca24340b4818513220db4b664035844e00d449189b6806b089c51889d711b201b4035805100a611d401a896104023b847328365038e24344b78217132100d611389d7085e28c4481806d00d6015c012805100de01c41e484930d6e132c1009305006a0cec4b742278902240c01280710992150c2c588b5079211d414a822711ee15a4495850312a22342113c8c7116a01ac00f802300de10ec11380b71146389c10c88ae852b150c24088c70b1622d403880250792132423a85770c721b8c035801f004601bc48b88d1044e02dc45197071f4a38fc14a8433112d162e2408543118e248c46a86190d5e240c21284c900ae0154314845507562344b8388972356162c2e285c70b8223222a1c4c90902240c02b8055004601bc2a1847b08f21f1c21294e5127624d4414856b127e118479a82271e56093c481842529ca015c02380510ece39243148918927f05a40288e67030a48541bd94db22c520a60288828927706444ad493580ae01440298e4f08c23b7a3e3c93b099201c424080250792) (ReplayFast.packedGroup 6 0x5b6c0194c8b865a27041dd8c8a9b1751cca38818c9b132f0c29e8bba9b0f0e0c96a4d83a832144a6c0c6b709950ea60198975075135fe29e854118b535f61b381b69af74fa41b3402d805200b26bcc62b2a9d3586111933f1ac135de2af8559031935ae21d8d6a9aeb00ac7fc4d73880e47e26aecd5d04b209847d44c8b8d22322a016c02d031935c629d85411569342e30296c6953b2a8454e8a9f14d253c454d4c7d98fa342c72b81c71da135aea818d6b001b00f43a58757087651bc00692429ad71d5c9b940a1814200ca105c20b045235862c286a49abb3e6412d90009ab301541328086879f03a40ab83ce9aab39ec78e81c11dd9350e3af9486929b25347b84d419d9e50d47854d3f80564eba69dc2ab0f2d1d761fb875c9a730fdc1d94a0f80a2283a69bc055010d34d62b58fd89a673c6473781c11dd503ce20580f29a4710bca6340f381e6348a698c53d0c6d34b60a58ea69a570a348f682d09a53015c20180868de70a5c3794d2781fa04da692c2a70f2d02a604580a89a4751c49a14d21a6861312058c04f0161347ea5185129a3b21a496e94d29a37101ca564d15807a490a3b4c3f707421d7222cc5ff0c1a1162085c46129761da40854d139f6209447df4d11a6ae16aa687c3bf0065343682f953124a200c4aa747738d520cec3b982c49a1731f40e281c31c9d320e78a8c831cd534260ef92e081535aec0544d03829e1d32680cd011a06391421a8e409a0710dc21c90309a0340bc721843b208d33fe73d84611fa1000e1fb800292b7256c7e24cfd88ea15b4418882f107e447cb2e86da903b141c40e968699f71714ade4851877600ca340c62104f21b8420e863d0d0221444118889232619dc95046818d0219d49e94cf98c6a4e9267ac48b24665a1a679c27d0c425bc41a44cef82d6450485c928d20ed1a760b180f70d39126eb00849a856b1a8415a4cad872a477a621c53b298d2cee1b587452cd12ce631090e2841308241114b378d221a8c26143db88c252dc3b483da966b053c1809700965703a40f0955907c5165e2cb822496470444aa54b19a6fa4f5a585c4d101fa205257ed2cb05ee0a2c1c686cd0c920ccc16782d701d64862575c6e12529150e17686b10a852b668878398948b151c30b86032925283e0758086935b165c9d848f980a6015419448ed80aa09a4043420b841608a2420c8e71082422a379c589008117f630285fd1b451abe20d853b0a3d17a62f586770de6146a020c8f911da2ce44d68b2b0d5e2bf42f4836900822cec9c48b0b0c3e2c649e486fa91f323b459c86af11f22bf24d6c6af15fa26b48b68b38935b2bac3578afd195a17a41b48041167630a444986b119dd17be2e2920a8bd323b459c8041167617a457e85ef06de150429e8b0b16564e648c845e991da2ce447c8041167617a41ba8373148a439c56c48f98a8233ec29e8b0b24fe2caa2f4c5e911da010439790268bd317a459b45ef80822cec1b785ef1126425c8bd8a0f19dd17be0208cf5167517a629c88ed1672010459d86bd0d5217bc57e8a152a3e0dbc319863b0bd24c3459a8ad905d655222f7c6a900822cec96185ef15b2224c1b98cee91db57d41b28afd0d5f01046798b3a8a4f10a421580328083149c3968aeb11da2b640208a4506e22ce46f58cef0faa0e6419d8b36808323e45958b390d5e010457e817915d637ac37c8881228226b42af8b232d0e2c624d6c041256a2bf247cc04115fa0e0c4d6804115fa23e4240927e935b2c2c4d68b38940720bc85849ad80822bf447c89ad148a23b456c8b3720fa310c44446af80822bf46568b2b14062ce42a086ae9407010457e88f9195a21fc59548ed80822bf447695eb165523b60208afd2b7e010457e92cb02d20bdc65688f91672280c5758deb11da331c20b8845161532b629e853b167241b458545e78c924fa2020c52700822cac2f38cad1489010667c80410a4d33e659b8cf9148a157c2ae8b2316561b042838aeb05da1ab419d96b310e221bc3dd87ef060e50d48c64cf98a4e32b6656872d167132fe9a8922c995b0db465645278a4e21d457e452799fa2ce44398ad90d9a46e41c78a45166e33e42938b2b0ab22c8c65f909728ae2baa65fc6c110e232fa67ec87315b20dac656cb370d5233bc3ea8cac99f714f42498b2a99df425c8bd8cef0df133e6366918499ef0a0c1bc834c99e70dbc6798cf5a58e2cda679c89b0e860dbc59b8cad95d61c6619d83988bcf179c38c96671645179e2a48ce516762ce46568b19084a18e4585854119e62bf4b0785e7164533ce50a86bd166d33962ae935e8e33151c38c8603195b05eca4947198e322cec2ae96b08e334f141b28afd06de32b22f3cce5148a1c64449917b0df61b142f385eb0c3e28549228b0b15fa4e2c5954cef8a8214f45858b2b23224e240b4906715f932b66568aea99cb1b141ba8717112a20fc59b8cbfad662baa656c6c50e2e225441f96b3166d1bd617683488c6f15c437a86fa80831cb459c8b370a7a1aa437c888100825a645224527997e3384585841b0a7632b42938afd06ca18da65fccbf1616338639691b4997f32b4906463791f218dc24591dd164532b64118c438ffe4a4c58c4b47832a3d1254ac6a509860eac00245ef8bde29140698b230e3347cc58c46afa7122c2a2f7c1bf255e429c56c809b1669)) (q (ReplayFast.packedGroup 6 0x16d4bb0511b8922132a88cc6290dde109c148845aa2231bbcae8510f824e137226fc4e909bd3cd670f8f351e7543e624984c6a1e311d45d24de1a76209bc3168de0889311242624f4791f61c0c7b048db91b63d1a14ec2190c3a0a72877d27d28ad43ae35e833b05da0dbc9df934ea0e741cc85250e580de01b41a188f8875b0dcc1d64ec984fa1b9cabf47ad8d663b222f5d1330f5a21c42f5966ea1c75864899413d827a5312869c2ef269a5a5a1bcc3791cba59a21f5c3e907d5433e24585f4a1971b8c31d8279225942ee199832d216f50644b250b580620f9a857c6c70d82332a1f5d0eb07d542b616e8279053116c631a83d70ffe1cf423796330b6142961b9919aa147216496792bf161d426e90d8c369eeb0a247ba508d8d521b5a718c6bd0d8a3082039d51f06de01cc83390e51c61285631d8a14a113417c17750878d7a4b6a842c7cb1c7d1b7e17686de9c5f15dc7175077856a48c2835c6ad2765418e35c859a9c630d2c7184cf78c5a418a5bdc48916f60c1a4e7c37919ed005e00b8385108a11444e750698d62331a831c3c70d72553a830c42b0852114401949c5831607ec4e2435387ae0d4a54ac6931529415610894cea08f21c48bd8deda3b61bdc310804095d71ac457549a7934e37b2822c28b05d1168e312859b0b46192c6f04d7382c235ca816c1610a2533de96d909919ed40ae2129444a0030a3c17e820e9ffb180c30486669ff313d48c34f159e2a3dba700c8f91c013fbe06d93629fdb189c8d44fe984a609747d64fb181b639ba4cbc2f7132d116600283ab08b1265e4cb83628a4b149429a4f23acfe4542789c26d06512a5634686a10d3e2a5277bc25d04be3fa272cc26d04453946580850715f135d66ba8e891dee07047914d759aea39640e18e509dc73c4c7b581c31dc5399e7b58f13038a399a32ec08d011e385a329d1e70cba194ca764faf8c06182433540a5851a02927c7d3fb1f1d3ea692890d528893e9620788ec9f47454439748519eb621447a34f6d92ea4a1c0194da19b423db27cbc6b105da111a7c9d04f1e12134481e4f159e2a070c7734da3acb6368c3844f918d2a130a7c7c20905a13de60cb84c49c4318847104f75848a0b427b9c6bd27ca1b627abc6ab0db13d369d794010cd523ee47d8f889e97122c6184f4382f614d279ac2971e513cae98596b29df73bec7c54f178c425b92788c28916c533ce84b917b19e53c3e2428483010d3c06041932c9dfb124c2b485309df73e1c2b58f829df345f47b548fb91f63e1240fc41d103e5892762cc1708ea3022747cec51fda0c047d146518ca23a3a235c47508d53bbea9a922c9dd341c4475926725bd3b9630186090cd93b861b991d32bed3b7e180829715c51eae3d58f529dbb18b4aa74d9d82365b7c6ce836288b7116c328861499e3001421d843519e12ef65de8c608e4b181c2ff87250ccd3b4e1b682169da30e2c1944ec9912a1ef444b91ab04323ae6845968106153ad635e836f05da594c83c4e95a7421c9e84c92c681db03b43934e8f8cb218526efc72f1f1935d60e281c71da502860168d75022202825b6cddf16d939b620a84110cd539a620894f89ccb1054208866e9cc740c4a2d903c9cbb1d14a734e5786ea3dba727c6412285392681e90551f71391620d908085cb0b9417380869c870dac41440458a7a0112720c61f0a8211d431b4c1f983e15ca2f4c6fb0bd21be2714c53d1c510116a8f836f18524744449851b22f6011271fc36b2cd138be939861912762222714d12122461be2713c2ed0d864c72710c6190081004644480112dcd19ee31c862304fa4e8438a87450cf647da383c70714110aee8f182ba9c3b531c99789029c2b05946f74e138d225d3250fce9f207a411c2308a1e85870ae4161861487b70fc41ed4e0987420fbc1ee48699cc63b7c0e08f1087b321a41ec877c8a6f58a429b4e07893242a2700c9c10659000e071800293f3077c4fc473b85121cea6cac1571b2937fe37295aa8b4301242d0424f849e4be26fec373271d250e37689429a4f05246934d878d9a361a6fdc6272c2137e6127950e877b108c1de443d8aba10f21a9c63506a537de35890ac93931b3c4e44d3b9a763f2a15ec37105791846300861108b9287e7228ecd1d3e3c2450f8868819f033c7a24c3d811e30f2073c0e301cd127eb1a849e9beb015c01989750746132a6f9c6b9270d37c6717843908763fba293c527292537b6959899722a537ae22e8613041e26026f3c0ef2919379606f80e51cf5378e07080e31fa9112e22581bc9bc3082430a4ddf8a8214ec5c84ddda86a3aea6edc6b127a9372e21285629b8f05240a78eee9b6f36dc7ef4dc3857e12dc22b4db98d1a1a8434f89929b6f3eb42d38fd09b6702d40ff81b88e7312dc0d68456840b081439c4db19cda3c5c0e08ee89b5f1e140b94da5935e14ec5004da38a762cc25b6cb710a7a2db2160c2c1223935c61379252951f35c4549853d151d2fee29e8bfa9b433b940e38e689b3f0a4c17c96a2814b109c0524851872a3cea1d4c98110a20ea26cec2910065366e3908c7c9b2b07746f74d83810a4d92507c273141d059e0b38d829b1b25d46c646df8d5a218c91d43e9880e0fa22dbc6eb2ae256f486a85b68dbb1b7433986de9b1f09f4a0e4d0f8aee15e46604221a43608846874d8d8d72) (q (ReplayFast.packedGroup 6 0x2ffc21e8c4f18aa1aa40bc8bb9160e0cecb898621110e1ef441f853d188a1a049d58b6b0cfa1a1496486d911ce0c1434885c520aa3142414c99918aa1aa44148b6b0c92571c6228c4f083a14f45dc8ce9259e0bb419d867d091e221c44587bd107e1d049de830720f21b640a8850904b61d3423d857090533154320836b2b8e313c29e88291771346669581bf1a3134ae1b6837117fe53845b54d199eb6314c5dc833b11c23f8267ec4910d1933c631f85db2cf133a629e92030a3533762458cee99b71ac496b909e99af1b14886848b22612ef6acb82ee96c70cec893469f87fa0fc41fb8fd91fa23f3466d869e966b053407e9332963344941684b0b8e2e30e47184a9584b63e82517cb73178a3194a998b1293f30f5c67a49ed858619b24ecd555033e4ad2327c873146d0d4e3638352800b0014327499d800a37824c9c0052221137e00284de9307001488c45a3800a168a4b5c0051fd9194e002865292af0014788486d800a2d8a328c0050ca1028600280a085870014161445b800a116a424c0051a55211e0028b18812f001404b4115800a0452422c005108903b600280ec900b001499e4803800a255a119c00504651f3e00294748eb700144ec4725800a477208cc00502311c2600295e28e0f0014aee46f3800a4332164c00505911a9600295188d4300149fe469f800a4d2234cc00520e91a4e0028982821b001408644dd800a137230ac0050c291a3600286a48c1f188430f8b128c1b399c4238ee28c0f0e841ee45ff800a4f3a2c4c6050c16199a2c2ccc907ae32a22c1d54718f9160635f833f0b9e1b6215dd11d000a03ac15d457fa69a0bba192c00506490b2e16583928a6f0e2c1694533a256088a1bcc63b06f11496292853288d7106423544f58d4614da0d8c06f0361127e19a8d2c8937191c7ba445989ea127a19ed55d0935088629d8cfc840b190c43641b1844243f20c4c14d19ad049e35a8d78824b096459a412387e62c2a062c03b040902663638848800b1a342ff860d000a0eac0918099018a049c0c481a3031e0684387916108ba267a062c099024617fc346833d0246026409280050756183406280f70822049c0d09446818b048c0d8812501321a4c30385ff0cce19ac70a8127100a0314397433d9b721c3a0d8c0990312048c0028127034206c421d880319e106c60918005075618342ff81250132049c0d0845d03461a3438789ed2eba09bc6b481892eaa1c220c4c0990246049c0d18dce813300141d5857f0b02161404c806f00aa015c3e78d451ac64fd45044101899e3dfa04cc123000a0eac04c959f020225aa04ccd510312049409181271b4e02620c4c125013210447524099831202640918127024a05842e280050756181c2bf85ff036233c433588552852503c5de8d4c8363048c0d881268133358c04c865f1ac902660928123024e05840c480050afe16042c285831ac6356c6b49757082a5d7447683f7086a352c04c824d04de35246a68d47009a04a4019808903623374b6c800d0eb60cf458741b1835a35420c4c1231abd049634c8a950247155409181250d3e1a4c0d8807126aa55740c4890f0abe1cba0c4c1230f9e015c02a86070bfe062433441b19a3204962aa8124831315fc2c29319031104960918d65024a1a4c3509483232d04963e7805700a61a4c34f857f0b0255747bf8a2f13d6278c4f285c71c19048e09181a50361048e09181b10b1204940d581950c1e50a422c8dd68c1f4c5470189f928462672092c123036200141d5869f0d1a35a4b614123824616240928d670de504960918589036215fc2c29407024a197c9f38ce88b1306a40d844598cca11642c441b19aa2048e09281230e06181c6bd872e824b383c091c1b1024604940d586651bad04960d881250247048c0d581a9034a06c40ca8707262a50a422c80f504021c943308589800a0eac2bf85892ea22ef46d641239aa215540d881af033e048c3078992824735a409149938c0e17fc33341b1836206944c98d509adf09d49824993835e06c62aa81230d261a7c35086990d1a06c40ca81a90e0e453ca4889928363354409186930c0e1a7c35086990bfe1a348a781b1033e154c4c98e690cda183e30786a129065d02392c0830e4909c61389304933f369429e8541133d346634f868d000a0eacb614ce988b200141d58d991a3235bc67497511dbe36b2383c6930d321c1a6dcc1a3024d1c1e0f081dd1b7116260028d6f0b1237520c4c005075615fc2c081890e0d1bce3798d989b4f104400283ab0c1a511c734806b1b4d1bce002857f19d235bc3798dd4a2df01c403584869a97356c0728d4a9c071a4c34c80551c060c646dc4e659cca144a8b5c4012a25453e30385ff229d3c7e3208f1ea2b3124c93d90f88caf097c94f464f8c9e195a8a7c4e7229d3fa64ba84c69a273fa46894e078ace381c2b4514f9cda52028a2d6432c15450e80f901b0ad6406278fc66f26d619b2742ce851de2070478f512f8cda19bc31f85e4a25b4a3c20784c4a21f1adc8879710a25709bc2cd8228a25319042b34449824e11224efc49128be277c27d51278d7a4ed436d40b184aa02c2696cdc71a59445e1459116819f07c4067493b92761f2a085c10b1fa91ed63d087b482173f4473d8fcd02163c72892c60523813d462b58f50a24713f41d384c2a243) (ReplayFast.packedGroup 6 0x3c7473d808f01563bb408281bf0822101c7ea8fd1297615843b085151b5d030e02a8fdd03c63f2c0f08e7b03ae3c7404080c31fb2042c12585a5020610442068407019d042e0618fd900aa02bc26780ab1dda3f740eb8f1d020a078473d804b010206fc0188203040e3e5401d82470ba23f444f3808f082210347ea8fcd29760e8491240cf9fa23f547e683a107b5030e7ee81d71e3a02ac7768105037e0534061877d0265030e05784cf01563bb42688fd101863f7c0a68fdd03ae3c7408281e303c239ec04081bf019e10147ea8de509da3e54103810a819f04140f181bf019e042e4a881330ef21e142b085151879033e018824707cd030e20491210b6a42d2057cfdd03ae3c740df80ab1dda04140578fd900ea1de40678fd503c239ec3be8765011e379406184750d3d040e04089e6819f06fc0558eed1fba075c78e8105015e3f6403a877d0fc61d943bc876d03c239ec047804b0102033c1f68413081610147e68fd1007a0e8430380150b4a36dc101824b053e240c6778e2a819f3f7407b81bf01563bb40eb8f1d020a02bc7ec80750ef2121c217869e815f02ac7768fdd03ae3c7408281e31f96078473d8081037e140c0b280af019e11c407b80871a6e3eb416682ab1242040c09c85730ed623e489d877f10620cd417589110f4a1ef4a6989230605033e0df8fdd03ae07840578081019e015c4f340cf9fba07847ea8de501563bb40eb8e7b037e3f44085874b07e20f640e940af88221034203810a8103351c77680811e3a06fc7a2818f1bb902060c48085037e11cc0578f4501563bb404081a1034a3ea42718fdc810302040428d1f1d7502be05783351a323bb405580ce9a3302bc7ec8473085e3d1408281bf0d3e1de44a4469f8eaa1db46778e2b298e1a7a677c1a126a63aea239cf4508e61a7e34f8e7a88e702bc0558eed0296167c126807d010a06fc68c8e2b12923fbc3bc877d0eaa0cac24394c708e63f520c4cf451a263f7401b80af1fa23d146778f1d01563bb40828d4b0efa1d9469d824d037e078473d80db297606247ea946d1fb1352e0558eed037e2522677ccef1e8934ee69d8d47815602bc19a80cf819e3f7269dcf451a7633bc78e4d3b8d3e39ec776842f015e06fc08289490ef21d54a638d139a3238aa677c1d71fb91d2e67f869f83c23f72057cfbf015e3d120e9c4b71d7502be03e8085010225947d6826d037e02bc0e9819103aa064c73d8e2b12b634ea057c07d010a02044b28fad1e3a3f140d181a71d7638ac0468fdd01563bb40f081e31cf63f2c06d80ae8b3f02ac776810501fa33bc78e40ab9a8a3aec01c81571b520f3c2778e7b0156076cbac939101b203bc18a8fd51c563efc0a7859f1e3a06547ed8323063e532468987570d3e1d2a2cfc157079e02ac0ed975927223f5473d80ef1c56351c3ab859e9a9306ac7e24d479a8a3aec05583151f7e053ca7f459fa9923f140d58fda81570f3c73d80ab03ba3f72055c0b91f96351475d815704024e440778fd51c56351c78e80ff038a3f140d58fdb087202ac9958fdd0a2a33fc278859e9a8f064c7e24d4583463f12696c41311d934ae042824d07c60e7c68a4d19834e3f12677c18f1d75315e99c94c88157378c0468439265202aa62ac0970c4a4d1a198c0fd06620c04a104c5384ea257a628c13b0da6144427d49139226394a627c56b20a131160418dee87830f0422b47238e46224c84b8bc12df22c3a391c36f22c63122386c6410e1a46f42ab81930d121a3c854872290d70d8c0c9909c8ebf3afc778886b2b19002e3af879d001603025ffc64721b902be0e380af28d12efe6b994d897730d041cc4bb79d6a140c35b868696f749f49054b6b8c824fa2583d53323b2239a511d5230a9a381a1a5d0b902d60db41a58cee8ceb0a0c51186750cf21f1c8424a53878e154c924462d86de2a32308c6350af21074373862104fa363c76493b71102145c950445d8bb646dc9fd94ce877b124435c8df3078e18b48a393f70256492420a808709c602d41de861108ba109c3ad482986ca59da298d16d1052294c28e853117821b1428392c7112a224c406883f212e2b8c13e83490d0a19e426b913307961714b168a530a3a2efc1eb8bb694a714c428e86c50d6e15545298a8d9d6a140c3434a538d8a2c3c93496f88d0f0bb498f87bd0d5a0cec5bd8686905314c428e86c50e2e225441f8a53174914c628e837306ea14c44144a53a0f6301a414c36f174a301c83d886f20e25c1c5fe453186ca4534adf8a528a3b34ac62a853118ae2ffc28e8a8d0c82314c41492b68a3b2ee435883831a322c1c28e8b6b13330dc48b2451d97722c1c84f888b0e8222048a0899925864b2c57e8169033606140c9819927f6313c29e856f0ae214747118eb31e5a0ff4071848f02a208543a64bff98a22ffc546838d06ce34625ffc8731052314a298cbb91a563154358853117fe0bb41b785e10d7a314a4cdc53d218914c66958c5517722c1c84f888120e214c46228a8d13362c1c84f888120e24b0c5b58373210e314a622d09f110241c41ba91631889266e4cd8179259645545b5898706e630a462745318e22266c29c853d189e124c0c289870a6245542b44d2b977234ac38f8c569a5734ac8b68bfe9a57314c1b78e95160d31465b58c5518a61aa45ff836b22ca2c1a414c72d1052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44e43a809995de044c5f282b1178202645fc872d17ee14fc42c888b0e8242c45e74099856a0264afa8bf681330ac45e082c701322ec40898be52206082a163c2b5058d0ac618782b117f20ad604c8bb106ca456a158c30f01322ec40898be50e5a19045fb853d069a22048a082b109be29ca158c35d12c645a41588b5305160e1c15a90c106c50c3e04c8bb102262f941ae8963061e2fe43968641069a2fdc440853d228213a4539916920ee2d4a274c11317ca1cb45fb853d01322ec426fce4f17b65a1c5e7434d82262f943968bf70a7a2162187c711278e1cba163c099229a2ec2158c35d12c60dc45a98afd25961c1c121817d130102660898be5061e44141588bf701320b1a19ec5190699026618782b117ee1ba40898be50d6e2bbc1b7827d067a224c84b834d0a32137c30e8beb2cea33dc5f88bcf01322f6c248845289bf4524990433d86de458c5e7431d8f96225c61c430f85622fdc3968aef04fa044c5f28bf923a20dbc6148893212e0d243429193179d0b1e3968bf88563044c5f2853d058e29cc0b590c705610b1e5e782c716a65af4320811317ca0c3cae28bda861f107429e848b2d0e33a4413867916750b1eb5e811317ca56bc5ed848b179e43dc9d542b18e7e209457f4113979e0ac45e0847502262fdc30f85410c6d0ac60898963058e0ac45d842c7a4fe061424094832a450ac62a682b114e6044c5fb872f06da587c8c8913702d22facb668aee8563044c672872e8227258c2a7887f17621cb45fc836f056229ccb038bdb0d8a2f3c38b8639112e224c84b96ab02262f02158caef0e5a2fe41588bc112c621fc5d8836f11d61f4c8528b53135605a442e874511364a0c5e742b192c621fc5d8836f15de188c13e85f70e2a2f3a105ca73255e429c5a9809b17e1044e341913d15dd004e1fa85a700260f72086c6d30ba2283424886e90d6e114c39284bf021a044c65e8ab317ca30ac1ba8cf7165e316c33d8c7e82271ba439284910d6e1a3417584bf02262fa45368bab0d7a0dd438b8893212e0ac457441138e4a12fc089831d156d044e39286b7097e174435e898514fe0b1c1b785030aaa1a1a086c5d127c61b4c08695f50ba212fc24886b70dd21a3427b945f061e0bdc2818511100a0b1c374868d02261a84105833d079e068c6f782cd057a3f247478fb51d160a945a8433d9cae32f45f4831d96663b4c61742c7858e29fa187c491064a517a086c10d2be90b2e615833b175504362aa810c858f2acc5368a0d1d6a2ada086c69f0ba212fc35b86e9223649240d1850309d2346c26f810d06ca582c18782c7156e2acc75a8a6c858f189c35b84910dd2114c2e88c831e2a0b2c4b58393063a0b1c424861513920cf2187ca7f18562eac187833b1ea91a7e2e883a308060e9ca13862f0746015c24886b70dd231443ad80572c7e3c3c12090dc88e71b4c23946078d5a49d22e8c555097e5bac2b345b394ca2a141778a3b15020cec41b459f836e06ec29ac0ef040113f62489122897f12442a3853508521ba421586b7232259442ac875b22de00d2239cd070eb50fa635e862c861f0c3c1888f1487b71af454643d9adaa1bda052c0b301490c0e35c8033077e5b8211cc6891f21074e0df890e819f033c741806d00de0d0a085c5870203344408f40cf80a63954080810b03a6033c72641d38216040402a80531ce6094c72a814b066a015c749806d00d601bc4a783290da6124427e89df096e12cc7488e9f07de074c70b8d6b01c23ec4514808083a70684737410b804601bc08582231ce1042e1808e4d1d0e068c737410180a6395402b8e9309a2040474d410383c6243a067cbaf1a4d031e1fe81530e9102ae0dc84bf0365020608180811e8a042c05580cf1aaa03a4063410b9e8a344c75d8f450156033c0818f1d1aaa03a40408da91f8a06aca468fdb04023f649a980830ee203b43ac949d1fa9040e7ee8b471fb6040c7a280ab1dda02040c781911d7638ac0a4811f0ee21d640858e7b18ae531c7ea842f02733c049c8410b9e8a02045a38fdb292254347ec856b1fa9040e2cf8f44819f3d140558eed019e3f640a6859f02063aec7ee81d302723f6c1818f1d03223344715823902150c0e7a280ab1dda033c7ec814d0b3e040c75d811f0ed61e0c0e984cf1fba02042b1851502e630f4044961b1cf5074e0818ebb1e8a033c7ec80ab166a3bb2081cf45010205740e9810284733d1407b80ab1dda133c2688fd1080a494486a944683a73d140d28fdb1a6a033e0678fdb027335247a240cf9e8a0594040939102723d1404080cf1faa3f7421c81d309c608e473d8cff265508e67a280812921074e7a2813901020b548644189a1060fa209ccfc51e8a02ac7768fbf02963d140b280810346069c9c894911d7638ac2cf810b9faa315c73d4103a7223f52067ce2b01de4322061c161248e0c7c11940af8b664d72040cf45037e02ac77680810ec61deca1b8d451d7502060df80ab1dda3f740f081d71e3a078c7e580af01023eb40618fd902ca39ec15584cf287e3794a3b8fd4818739ec15584cf029a13449838fd10efe1df43d28765287e017c6f282391faa1694a8d408180aa02044f380c3053e02bc0558eed1fba075c78e810503c239ec0df80cf1fb205342688fd1080a3f546f29301287d033e7ee81e1018621cc05784cf03ae) (ReplayFast.packedGroup 6 0x235c05f89410c862c6448682d922ce5c4a118c057006a014405e813113ae5c3c0f18f7c826f014402b8f7c826300d403780710c8a3c7c037806b10e60ba205ec0352d4a00d402880cf06d201bc03880bd22c6225c449873d026204dc1618a110d2617941188a20862f1a4c51042c3a2f61aa46f642318b8e219c230904c826f0b0c515413186d2458c44a883f006a04c4515813700ae0144067823114564eec510862506d20c5c27280530dba282c2818a0713dd04de19d8966826300d49dd836922c6224c8bd81370262287209bc639006a014406781370a7e24e405f88d10702262c78b89008a7f24041bf858313150b0e1b49163112645ec48082a5a13e026209bc62506d2458c44a883f112e1cf401a8051019e01ac03786a90a7e04dc14f82c305d2171404082a5100114fe31c8f7309cb17141614137806a48a41b486c30c4a4eec2c38051019e014c16185c514164bc4846880108c2054c781920b09ca3e9ca55902f026e1f7c2d541378eee1e749b0813689cb512c3c88922858701ac02b805500de19bc6c98ffd05860ba2118cffb08c23fda05ec369139a2744963889322f608c201ac0350de202f439744dd85ee465a1e4d615214e266c4bf40bd8e1e02f2117c4911a0d00d605e862d006a1cbc117806d00d61c841e4820111aa015c02a805113a208147b3837112790f263228a2100da015c03780710abe144c4f789d112ce0d0c28383d706763fca117c98f0e5e19143908a21045e28041e4855f13de2744283848b030e11d431a83d729ae26bc837939f14210f26036806b00a2014c0378071040223546c58c7c845f01b4035805700a2157410088d5188e274201ac0bd0e5a015c2aa95f5006a0d9411787072d56124487283c90e7215421e4c1ed03c60da4248802319ee01bc03683430d6e155431386e900d6007c02992e71b02443c0da850309ca485417590db0d2614fa117c72d0aaa00d4afa836500de008c11186270dd20f2409396a91bf6171432590e500d6007c05b802506d2078c0f681b5096e12b426e855b1a0e10b435d861504ee08bc4ae896f128e25144728e4512a508be905886f20e24b1c11789d689bb04741b487150d4a0bac1c581fb0d5a13744c894f51281137635e84dc8e2b0da400f80230d760e2c1498615082e1c9426ec6ad0676482c438886f212e1eec8388b0b060e0bb44c843c9abea0d942aa80350d6e189c374806d00ae0154012805100a601c41e48715007e137431f85c3052a144c11c44dd804a01c41e4806f00da0d0c01a805500a6137459b8239065d1c964ae896f128e251484088e489bb0da4037806d0686007c012805300e2140c28984e509ba48542ad82eb085a14fe1c58d9f03f6185429f86310d5a2d8ca9b890c8e2b009403883c90d6e01b44ff8f228e1f1c84872462d8c5a28aa383c553006a5aac2b0462d8c5a1a4c50e462d8e5a28c431390a71126425c26fd109120202641b296f913150f5636986a31a0d08c6b8988ee82631aa4098422fa41621c4437909720e21bd4b83899083f725bc4a28379122104c693688fc817b18b426f805100a61c1c4e881fb1172243c64180bd12f206144df853d13b23e2205ec05300a222e46418021003e0d140c688d91376014402b8645138e227402a80532ada24747c08ee71e6e3dec7358231045e0fc41ea80df017a04c20fdc70709be27443169705137655444bc870f00ae014c29e81fb02d25014413882522821d14445882d0e2a07e40ca8f070add1c561b490668e1f33944df47078c5a5a6447f41fb871e07ea37bc553136d18b639784df80a20154316872d1462275c37b866109be1c1c3878fb71d2e0a944a082cd202e0e2c38180348e1f28c4036805100de11844b7834306763a02383c057146201b4037896f06860cec7fa46f780ae275c3138055004601bc2e08a250dee171c50c86b50446167237bc05700a240fc7508461209118b6316805700a65c3437b80570aaa014474e8711006a06fc35b8053129e47cc4498913223e50d472587f512a610749f5853b02d214c40fa81a324e11bde02b85550c721c4401a80530e0e1bdc35d86bd0d8a517c4f5470780ae014474e8711006a57c402b805100a6485427c8e99122625f4268856b20691bde02a805306de0bb421890ff277e224c3e990972df20e6446e83351da118b62aa86b70c4e1c3c4e6894b06ca1af4316897889bf015c02884df1f9d1a7e344869121751a4e02b80550c7e4bf2343c05700a2014c43446838a0e33d233dc05100a631f469994831905160e31c8f168a7f28644978e27141114660c2965889ff107433c868519d113de9ad928b098a13dc274c6b9074d137e73c84611fa50d766358ca9242632ea1a6cb7b28ad0c3e2c582c790e241ea15ac53d219d082e32086f28227160c0db40998132044c5fb835d0961044e0898bb104162f9404c82b502d258545fc82c70e8a22348ed8beb0a922f3c8c08e41226e2f0215ac20b17ca2f3c72091911781082e04c820b17f20ad4ae98a72858f044c5d880992b0e21cc5a942b582262ec4158c16b0696220495c853d218d082e1058b530de2044c5d8809906de17c4539838b06ce402a089c09906ba258c0898b5309fe2fe439492d11096424c349870702f20d943658be517ee2f6c6e58bfb1781044e089916d17ee2fe4105cdfd15dd)) (q (ReplayFast.packedGroup 6 0x7e37480210e2200d4035801f004601c42438561084a4814149865080af01541ea9188808f0114af890e502060da401086c3008a00d4238806b00ae014c0388627090e155c2a580470dfa44e43a08893212e15cc28184f909be141c4a78bb712f9011e4a989fd21d625fa022c021008a1a4c51086c3008e43944b3838b070224f4218898e808f011401a8693144201b49c888d5004a00d402a805100a634cc343865f1b62169c76b8e5b03823c32022c021004a1c4401a806d00de1cbc1a1804721ca0da40988045115e033c4684045804201540298ed1008a026405e89110d7a2852022c02100ae150c2c58893258e27ac02290ed13f904c68728035004a0084388872f008e01bc036834300aa014c0988ed1070224544a2898b0d7a0cec7704131804222bc45888d106fe229c82b88a2819f1ac417686bd0bc102f629e854112a646444a3404780da014402981bf272234ca012c047004a02f44a2818512a614f429d896720da251a05ec0bd008e009429c80210e2200d403680cf030a05e41b293910ace3d82067c0210c4e48544bc898b2e0e225441f907b12fa124421940bd804a011c05e80210e2200d4036802300de088c067818502f24e442b38cf70262241450882191e5d04c63588ded110241c429e8909250626fa067c0470042263c4bc88e90c72188481b898a817b267c0c2898f0a8225ca023c16900420dbc0238745113602f4b52802106de44e4011806f04461c4401a80cf0cbe257450e88fd21fa54dca1940bd804205a405e802102d2585205ec36f120a21743a2889b22720c5a039c03500d601c49088486808f48b442e88e4804b01cc0bc817b02d20084023802512fe58545004025804a263c1e4869305dd00961b786fd104a0092023c04700e607b405e85550c4e00d4036806f06861eac33284b080e701cc02380210e22159c0b48021030a22c41b781310e8a226c96388d08263217445140bd80da01aca44407380da01ac0df8201037e011c010871100ae014402980730a5206146d083690726417c010803508e24b9431c8633138d01ce02381bf00421c442b34047808e3e347c480210e221554397404783a601b40358047032a01cc81281d5040101ce0238193004201cc0bd817906d2015c02a836f12fe43cc4bc87ed12f901ce1b9836f114e5384458404780421c44023807306d20dcc05e4073808e01cc45f8f89006a01ac038854d090d01ce023816900da01ac03780710a2a362c039819f06aa4092039c021186219f494e95f511a9011e0b4802100ae014c0fc817b02f20da4023921512fe13e47a5897c808f07e40bd81691f121554010804706d228041c58927139e19cc33f924c804b5b5c012404780e60da4618838b06a224f2012c07313a100860108025006a011c51280cf80ae015432f85c0808f00845188025006a1cbc32c865f004601bc35b890d044625bc2ce833b106e2862010c131004a00843879698804300843879708804301ac396803500e2011c01084870e1e4842010c06d00d608043228021003e063433d88d5119222c445788d1117e22ec48486a9259e1afc17682b4808f1b2c1174025806a01ac03880251b22011c02880cf2dd62744ae988d5017e21cc49e40478c8a0144067803508e201ac02b805500a601c402388d90d9612442438d0710c2140c09b8fb91e1240f42b68831105e20fc88f917b24e6066c11889c7139a16a42d3908c8463118c8c9851f0cee19f40e088c911a2169c36b419b80da01ac037807113ee27f44fa85a90d52496209bc6f100a2033c036806b00a601bc038853d121226fc05f892721264e4c6c58d32808f04dc322803500da01c44f2851313d61aa40cd89bb0c82011c29e89dd2712489c8c886f312fa278c0b48277129e0bb430c8446808f10bc02880cf00ae0154023805300de3ee4784903d1c92413c1e983cd0cc623d40a68081206203741288d14833745bc01a4137806a01b4267819b28ee04da0cdc4cf006a01b4a3b853d00ae014c0cd8eff1dd6191401a806d00d601c424382312b924e420cdc53d0c8a0144067803500d601c40cd84d309aa134470284870c8208c49c492270de609dc14a83d708c611943c68a08852b25e44e1894b0c322baa118c9f707ae26fa0cdc05700a640e42839041247a074c468855d13f904de02b80531f25009609b8a05033628d429e82311c1600d4238801f004a0a5435c82c313e2124415c850308e50ae64f88a310d5214f415c85c500ae59ac2b689b7106220bc1e3883f223e398c36b867d23250b0e09b8a05033628d4118853d099e158482942958a7a01b40388a31052a27c428996b8852b01bc03882b90bca193414a42b980ae0154a8a8e49144908c601a86f700d601c42178486833704dc502819b0aaa008c0379241121a088c4b78a1904323eaa0cdc53b236a26da09bc03500d601c424396ab13ae0144067806d00d601bc03888d7144602fc4a0890d10da190c036806f00d601c446b854d0c52008c0288053040225347b282b9033619a481595091e6104c6366838309b900d601a90e4817b01b4035806f00e2235c45384510bfa1c241b788b0806b00d409880bd2d4a274205ec0bd026208c401a95d3026d08c601a96a5146904de036806b040204da098c0bd0262275c518803500a2033c1b4806d00d6015403780710462) (ReplayFast.packedGroup 6 0x353c02e80630afa15e402c8dc902a205340a98d171a5e36ac0c7831106320c6c69e8d85046e1e7c3aa8cd3034a06846e68ce7011a51bc3528dbc80b3019469781491a2e017402d80590afa15ec0d2818f0342373469e8ce7020a0234398875328de12dc6de44fb8342339a064c18f1a79019602e80630afa15e403281bf03a2076c0ec8d3d1b76341404784fb1b0a08dc064946889f7334c18c8321064e16a2032c05b00b2018c2be857b0af213ec682806501f604440848d3d1a2e023c0a787331b561e7c18c8501846e3612032c06500c6051c669857d0af615e49eb845f21b2133c6e083dd0fe21e9411b85c089f70194031814719a615ec2bc80e90a024f5c22f90d9099e37041ee87f10f4a13ec2e0cd8506320c842d4cdab0466053c68b4501804e034227dc57d0af208da1f2c49109f6140428783e48a4f149cb89459d883a122c674446d8c7211b22c0d24921ba441a16bc6470492417c23982d707c20334081455f86de09f4afd4427a41648e483e401782f2005a14cc39505311086422891705164b2c321837f084e05f4b138032883f107c2108730802b0054a16454387060f4c2ff453f8d6e582c029451b892e0bfc346437bac6e0dec72e430990e61cb4184956d0a86146c2ac907d111a1d0c445874111024504443883f0a82187c72085710ade25dc607847f2402467c342848f0a7e2e9a28dc51b184241f444587410a8242c4606453f8676482c1ce8df704be518a28dc53f17f615046158507249641f223bc6a92d150c2629f8c2d187e16a461195af150e305c2178ec50a76106c4c690b1106620c441787ff0f7a20fc88f851b0cee19f4342848f1766157c19d920b0a1614242e2934d05de18d42c0923708ee30d43a686b90c4a0c242ce45a9885e3b1460b85838a76207229fc42f0a7e55b42ac854b187e308c76286c10a0e2ecc2afd0790a9b4a142b9454b8a925baa29fc53f0a87390460a453f8a7e150cb0b8c0c8a8741f444587410a8242c229fd07d11161d042a092648a4b14945ae8b650a8615146728a510a4a2d745b28507159e19042a582d90a9a157c29f8b670c4e1cb438681390cd914fe2928b5d16ca141c36086a924da221c41f853f0db515b635493cd24d9157e7c38f850e423be47b5860d24565bf4b67454d8a960b642928d83252214fc2a681671eaa3d243908f588a9b0da4366883d21d20d9c428454b8a4a152c6c182d525220ba429f90e91e71152e528852516ba2d94283854b2ad237bc7c38f850e4244747b5860d28aa5b3a2a5ca510a4a2d745b2850701023f5c7a0872125c23f1c73b81c51f86064c78d454596ca14945ae8b5f169241ec438911f22f6484c5ac852916ce18bc258872d16ca14945ae8543969241ec437907116d247cc5ad45298a7a17a2293d0f524cd14962938b690a4a1c7c5b3452796b614945b3855516ca5c1c44a883f0f7a225c8d5852516ce1af424886b716ca2d2456786ad20f20cec90585030b8a4544261811d07560c34845821121fa2d82292c52916be1494b53888d0e86222c3a088812282221c41f853d0a4e2da43208b650d5214fc5ad91930cfa15c436c847108ea17145ac86290cd60b641ce45298a4e2da43208f6906d214a44468743073214fe5b2833b169114a65b2907d2bb62d62292cb610a4a222c3a0852916b214f48588b5a8a531494443883f16ca1aa424896750aa60bbc35f92588a4f2d9435486bd0a522d7c33884890a7e2d842938895220620fcb578b588a7f14a45af861923422d6a294cb650d7a1aa424c8527112a224c41f917b20fa2d642a2925923b62d82293cb652e0e2d6a292c53d10b22b3a27cc37506de2a1227ad53d00a1139634490428503055c6f7426384c63c4a048c09105060a043c444dfa0b242c226ec1572721135633e920a89a705ec44244818e5a21ca239c143258111961b683990b161f52231d66d20f5116689992ed214d0de6176837888a30efc01944478f12147a219c53d0d5217aa1ded213246a41ea00fc01f07790c0e00f83028863007c34e43d5803e3fa21e9c01f132d0f2600f85248753007c7b64351803e3c3a050c01f01410b9600f82e4862f007c6ce42c3803e13d215cc01f0a4d0a5600f84588463007caa9422f803e269a0fdc01f1bd507e600f8c8a83eb007c6c641ed803e0ea2004c01f0011074e00f84808037007c00d419b803e1cea0c6c01f13cd04de00f875a8263007c4e9410d803e21fa081c01f1381033e00f89bc817b007c4dc40a3803e26aa043c01f134501ce00f945c80e3007c998406f803e2562036c01f014501ae00f919880af007c42f4055803e261a028c01f1301011e00f8974808b007c86b4033803e00ca01ac01f010d0096320861480434144b7f9040803f011c0368035003e4e44022802500421c4402a805100a717442b440518aaa0084012805100a6320c45f88af1146429c7c488930a76425c45a96f9278e0d9445840558a2a0084388810d0ad201ca023c06d006a007c9c88693008a0094010871100a2014c4648c83008e14540868568808f008438880238ba2159200fc0450d26007c01095f105de43944ae838b05da0de4499401f80421b0c01280472c920da489c8893212e008402295f1004a59241c5805100a607d41b4871100da01540378343003e462402b82eb242a07ec9d0843111b9))) (q (q (ReplayFast.packedGroup 6 0x36f402d840b089a3a9202ec0631b7a12dc02e8dc8818f06fc076405d9a9e017467380c900ca02540318dbd00b6102c00d8d2f0096334c2be857b020a0234399877900ea06fc0e080ed1a09025601c80371a2e339c02ec1a11a9d016e6a780631b7a01746e4840d1b8a006c697804b00b215f42bd816501e634f4082805b19ce00dc04687310ed6025468280e9006a031c99b8d16812b006c697810503820252063c57b0afa006c69780f31a7a041402d8ce7006e012c04687330f3e371407180631b7a01746e4840d00b201f41268747018e0ffc6e9405b80b6068468b405b80ba372400d8d2f01e634f4082804b00b215f42bd8039023e00543b5808f1a0a374402d949081f3006c697804b00b215f408280390af600540478d05011234740df961a81e703cc02e8dc900c636f42578dcd003634bc0c78d1701fa05942068dc5009601642be857901c6315c08f8d050ed603a447b879d006a0a7c12682350e9a36141ff8fa51ba5017600d8d2f1a9e017407e81050192345a02ecdc51a9e019402e8d3d0ad606546e6405d80ba345c07c81090ad63732084c01b1a5e012c2be857b0352339c04687330ef2349a02ec56b00b903e601c803709f6345a079c19119cd025606f80631b7a006c697804b00b215f42bd8733012a1de423081351b82133c92840958afa15eca96406580c636f400d8d2f099e13449288dc080c701946e485770af6018c6714067a5d64da404a406580c615ec2bb83b301e637142088d4f02ca03dc01a824d00ce345c1fd83ef00ca374c6e0879f086251f43c98dab024a35b2079c0630af615dc69c406780c615ec2bb80671ba60fec1d9406780c615ec2bb83b302c215f42bb806707ee0fbc6e28dc100da365c6a7806501ee1e7ca3e87931ada087414b84fa80c7018c6a740c78afa15e40b088ed0a0102562688e0880cb15e41fc83f707f60fbc6e48dc51ba637040b280f71a5a51f46c2824f1ad9018e3e88775003634bc03194d31a2d018e3ef803d003634bc025857d0af606840c78ce71a7a0234082873080b7006c697804b0afa15ec0eb81e11a7a3414082805a80bb06946e6405b811e1cc200dc05d1b0a018c0ac805b1b7a006c126825504a2374c6cb806b01ea353a00dc0651a2e00e402d8dbd00c601746c2804d0036372402c857d0af208dc3ce87a5012a09b40638d9701e637141fe936d0e92339c06f8d4f1a0a076499240f3881603e400e40c780c60254136857d0af201746c282370f3a019468b803900b636f4026801b1b920164a8e8dc5081626846a740958afa15e402e8d85046e1e7c3c9805b1b7a018c0ac801b1b9215dc6b68df9012a0ff42008dc51ba601b413a8d9701e60a5c67340958afa15e402e8d85046e15dc03180650f4e213c3d28d170072016c6de8159009a01643a480d9001217546e9406580b636f4031831b0622334c352405b80c60c546dd815900ba361400d8dc90afa15ec2bc857707f2016c68b8109022209541288dd31b2e0ecc3f387df0f4a1fac11d82ab1a0a283c2048dc107ba133c6e881ef0289016e00d8dc907f2018c18a8dbb00ba361402c857d0af2016c3f387d10f4a1dd411b823b04a20a7c1558d971a0a03ac6f4806480c701746c2801b1b9215f42bc8dab04a608dc3cf87e1012a018c6de40959b5601746c282530afa15e411b879f0f26031c68b81251ada006c6e487a7109e02544d68dd2824b15f42bb8301043d031e00d8dc91b5615f42bc805d1b0a094c11b87a7109e02546e9879f0eaa05540888dbd081e353c0c781a11a7a339c01b80c704e609bc6cb93231ad9031e2be857900ba361412982370f4a013400d8dc9006a268406c80c71b8904462be857900ba361411b879f0fc2006c6e480638af615dc671405d80363724669857b0aee0c6419083271b5601743528dbd07f20ecc3f3882b012a374c03194510d1a12446e88a2d1a9d018e00d8dc9063236ac2bb857b06420c9c669805d0d4a36f41fc83b30fce20ac04a8dd302aa35b412c8d4f00b206940d08dcd19ce35ac00180d91a5a371202ec3231b760c646d583270642006c6e4805d109a018c6de80951ba609a420783951b2e353c0ab80f5006902562bc85770daa098420085d680c7006c18c8d171b5637242bd857707f20ecc3f387d10f321dd409293fb1ad9017668b8dab1b92334c2bd85770eda1e4c3f081251ada081c11286b90d1a011c02e8ce31b7901762488d171b9212a49a98d3d1aae02540de405b8af615dc1d9401b9a9e334c0318dd30036365c02d87d100ba36f425a84a5100a0c946d583951b75016e0318dd300b6345c66985770eea1e6c2758d3d1aae13840888dbd096a26b44028d6d024a36aa088c11103a2117c6e08d57099e15ec2bc805d07de5162031c23300b6345c1da8dbd00ba1f7c3e8877509d61fac69e80631aad13ae02c9336876b334c2be8579096a12944028dab04c208dc6c28321064e1a32119c05b1a2e016466985770f3e1e9c3b687930fc21fcc02e8dbd096a12944028dab024a35b44d68dd300c6355c032d3371a79018e2bd8579099e13ac6e083f507b901762bd8577076616ac1f68dc109d64d5202dccd30afa15ec2bc857700b6353c0d28dcd00ba068425b8d8519ce36f411b843b0f3e1f841da405b80b636ac66982531b0a017619083270465016e66987ce80b3) (ReplayFast.packedGroup 6 0x3bc32e8e3d1d0e11c4035800b1dea12dc25990111a024e0c230875d20260e7ca3f40379eca0694810901f006e3a1c06f80fb1e42023c038800b1dea12dc8088095009e38f4a379327187902567b280371d0e03ec790800b1dea145404a94b9001d02567b28071006e3a1c03584610ac6158480981e3031100de038800b1dea03ec790810508e201ac7b281a5203e40840f081a1096e38f480884571a02023407183f7293e14743a987550f0600dc0b985150e162a3a01bcf65034238f401b815d00163bd4025812f03861d1c805824d145215d401a8081082a3bda038cf65034a01c203cca95204501c6238914280d73d940c7902100163bd4790810501e601ac80884cf1eca057403c9013012a068471e808d01f206fc03840f9a03e406c0058ef500ea1de48a18755080a0134a374095834a3d9203ccf21001603cc035901107423bd4082901b099e3d940d281a1203e38f404a843b00ea503403c40f380d640447b284b30a1e407c81084e32026063c0d08f211c7a023421d804d01e651ba035c4b72042013c71e901b099e3d9407c806b0182102c7b2800b1dea05346ec8105011a01d43bc877d0eaa1d9408481a501da407c7438c432cc104267b2815d03c2078c743900b01b6240ca3482a71f663f1407a82651a6e34a4205901328ce406207dc18f1ec903e67b280950183063c7904095837e3d940ae800b1dea01c60e0948f1d0d01ae7b281a5228501960c88f20809f06847b2400b80164082007c1a11c7900360ca901e80173d940ee815700163fac0068a33289e3b0c07d814f295e404c027800f20320fc403580651bce38f2035cfeb04a609647d993fb1f410196071874c801f139ca3b400d9eca0774006800f1c7a038c26e9018801f3d940d4914303ba1372006d01b1eca003471e81a1001e3c8476180ff00163fac0a980652026013c1f9874d04ba09640648fc51f424044085919c80cb003c79080ff1eca03bc0058feb02a6055ca59806509de1d34126826112be408a006c00b1fd6406c0a9800f1e423d940ab81dd001a404c278806529a228b401780fb1d864cd480c8063086e404404a80c90e9900360058feb2036054c1f98037009e01ac86f8771001e3c847b2815703ba4cdc7619547034a133c006406b801e3c84046800b1fd63d940ab825d04c203247e2902301f201b480c400da03e406c1f9804f014e00dc7f5815306c20034962875722864044b09942b01ee198c035826f12b5003e7b281dd28c2065426e914280170c647d9831520160424743800f1e42071404782ab1eca077409280c10ec61e8409184ef1bb204540888e3d03423b0c07f80712046002c3b593532962406c68d9012824b037498a8fc480e33b0c218827500e2406480d80df28c5048e7b2815704aa51e481141118556071448187630f42248c7d093e11cb21654101902304aa4e02007c1091d0e13bc7b281571aae51840c7819109e20c6480d8ec31c7a404c7d9815107e6529406d85a10e9a1e74007938082130f3c7b240f98ed24042064cfeb04b203247d040f38eae1f74a60406587fa019499a901880d30534268901120460fd401b804b02123f1407985ab27fe1f7c3e887eb1c1216942d385cf1f66044403440f38096408c80884d1029a04247e2850307420fd409187eb10261434b098f6501f203ca091c1091f8a0fd401b8e090b4a169c2e385cb1f664b14088d44301b63a1a084c3f5006e038412f87470e6e4b143f087eb0b56171c70440f9829a404498a81bf034a063c80f8f21087604141d7940d026903ce0798ec310aa140cb09812281e7140c0b1815d2c26048c7614009828e052c0a480351fd63b0c136800881933fac12982611f66165c8114095809e01769289012809b376407180db20323a1c01dc1e101d9004ea7e940080133e841338fb304ea408c0428057010200ec126818f03423c8471e895b01c24c5c3ab87952a22404426080091dea12dc8b5901a8013376402e4007a03238f40b180f50fca001c8118c53001203cc80940078fca1f8c3b287a3203238f40718057000e3e8412d8095009a406c76184ed1dea0c540c7900b1e42023406490110806404ca5b8e87027e133c18c80131f6503263ac949e800f38f480c8057019209c400340c98fca406471e80572026032420680f3a02210dca6040d181ce407a064d013019209c476140c9a036406471e80e3006e05440588fb30626402c0648439203e0344073c1951e4103463b294b72bc23a1a064c7592032038ca4d8f21032a450a003c7e501c63b0c1f684070806406c8088151086e0edc03c8587000e510411282551f6501363f280e300ae0fb404a901b02a213b403b8ef5009a0c647d9409587da101c206901320220e8421b83b08113164ca03406587e60fe480983a32021018e073933680bb12b4402405b892213da02cc5030989006e02e8d1700c637240328d4f0036339c0c880f91a79006e02e8d1700b6353c07b80c9003634bc07e8095009601642be857b002a022404580d11a0903260df801b1a5e017468b80fd00c6372403280750ef2006c697805d22be345a031c05d00b604240798d050192018c6de844b1cd104260798d0500c636f402d840b19a603b40f08dd081e7016c00d8d2f012a017468b80fd0192339c025857b0afa022c39a87571a9e348ca3640c980c6)) (q (ReplayFast.packedGroup 6 0x32ca09fc33b27462e341b78481196504d6597871f21d62cca097d053209610d4819412598c201042af8c8482470dbc1b985448243190c4f64101955e04045f041179be238cc7f8410b99822e640338ca0819b0dbc08540a582ee0334052411386de12f2088c09b149d042e1ba8a648213019c6864101984e32bc769804081fb457438b40fb8d8e27e207cc1a30356131a067c6a305f2045c06740f79fca11847f140f384225a0c90540ed85da1ab443240e986121492073d56f0225038e32490fa803b007419940dfa762467433440dd88ea18d43fb40db963609f460a40d986ea30a2068c33b2ac641ea033c06708e6417c144828d05f62692064c4911005014e2a3805328f5031e146884905920b4a061c2f92c550306b8e8fe6816305e40dc40afae7a5d0c63740258dd60092056c6d12cae135a054c5c50d5644ca04ac6a908664f542e291471c4102269ad84c7098a13a42dd40798f6217ea039c367000d01c631c83d719ad01b62e1952f0b7901ae55d833b14dd01a62a9873880cf0e2c16b40658d564382030c1e70185017e211939a80bb1bbc28d40578dce1b7a027c6e720d501362498fa280971a2c224403d9e8e3e3201dc63321a500de3828e12801f1bb414a400d8c521152005c68f0d361a8c34a8491108e0cb2004c26d21d1001e7b29021000e3a1c0f094b3006d001e006901b00163bd400784d12026133c003806100be0024761814901be037480c8fc5080a546c02b86630b4a4d0481196130bb1003e003800b1dea003c01d8e8701b607040328e3c8077003c0df9325006f001c6ec8e3d01c6038480c86531f89003e005800f1de9001e0058ef500123b0c07e8149023e003480d800b1dea00dc2689013099e00ec80c83fd00123b0c0a48039009637643b890df000e3fac198825304ba09847d08fb31f8a408c10385b5224202bc044905d056e1852003c00b1dea012c0048ec300720524006901b007640641fe877121be09343b58777006e134480984cf2042450c7b280070102097c811803d286d00de006901b0076450c7b2804d1d0e002c77a80091d8603f401b876b0eee01d40e080e680773d940279013080a003480d800b1dea002476180fd0292012c6ec80f7090e10bc01d84cf0a0a49441f1951b21aa40441cf863f1a5634541d780350fa2058c3ba8feb024209848eb899d204500ee0279013080a03dc243842f009a3a1c0058ef500123b0c07e81491a3a047c0e087711e421d64a63803a809f003480d800b1dea002476180fd0292012c1f9874d1eca03dc0279011001a406c0058ef509a20fcc0048ec301fa052440a9379020210bc2e99565204501360269020809f102c034404d801a406c0048ec300163bd46ec804d07da0ff42829019018e3472026c00d009e404c02e90191eca450c0f0819501d23c840d48e3d00ce01340048ec300163bd445b8069849a03240b1803480cf03a4602405d801a406c0058ef51bb23d940f0932501da38f4205841300d1013e7b28dd901d252cc0f08cd12c36478c71e92e11e420274027840501d9013e006800b1dea002476180fd0292012c6ec9019228601345ff8615089e0e9c2c8859900f21d32026c00b1dea00247618149202210dc031403d82c6002c77a80091d8603f40a484310812406459580731d0e38f40e08c5701a100ee0c88e3c806f002c77a80092cc9003681080372032002c77a80091d8603f40a4803b007a3d9447b81911d0e38f462b800c807b3d94790803b009a002c77a81c103863a1c684900a80770a7c01e803b1ec901360048ec3001650d477a403b8076002c77a80091d8603f40a494a11d0e01340df81d71e424d14a1f404d80123b0c0058ef51c2a523404080ef05be02a471e403d807600dc80c800b1dea002476180fd0292012c3a683ed07e2404c27193551ec900ee7b280372032036406f948d03c23a1a003c1a9000d00de7b2939302ca10440058ef500123b0c0df8d1e801f002468e8ec280133d940608f65006e406407b815d290a002c77a8105001e00ec0049010807701ac0058ef5096e406c975805c80133d94007800b1dea041401b901901ee408401d901b08220024099403b806e40647b281a11c7a069480f843b01ee01ac0ae800b1dea012c0a692eb07f2404c2028035009a34aa007c03720323d943bc8755001e406c20884b70966404480f81a11c7a0234036946e801f1de40058ef5029a013c743803b20220fe43c0881b0fc2041401b9019001e104c20290232026134403385ab0b8e1432007c00b1dea05340278e87007640441fc803d0efa3d9401b901901ee05740258035001e093486f400f9eca003c036c04d204100ee01b90191eca3764205803b2041013e7b2804f01b6003a027c08f00163bd40a6877d0eca1de40828f65006e406407b815d009650fc14f804f1f8a01b481184ed1f4209ac01a840b080a4044809803d0742019c05887330b4a3ecc101824a809f002c77a814d0eca3d9401b901901ee0574a328fb31a5a408c200825f0656003a01bc06b1eca002c77a80fb1e4200dc06c80f501d203bc0408e871c7a0704027901b029a0ff403884612026494480880950ef21df43aa8765065602b416d943e812b03ec79080371eca03a4743804f2036002c77a814d03824c1a038c00b1dea05349b1404f81f63c847b2803701d2) (q (ReplayFast.packedGroup 6 0x3c09a833b00121ab403e8c0b160a216c5838837009903ce03382ee80fb03e42bb8013001e04d400486ad01fa01f4589861b10b62ca40338adf163e24eca2b407d81fa03e42bb80130aaa003c09a833b001203cc15782190c3a239c420807d04fa17143df87af053a042c28e8067145d042e50d843b0c6216f49fd8f2d1f3207fc0fe90b681fb003c09a86b70aaa004c07c80fd06762d0463482af160e239cb93853b0b8a2e743e082d90c861d04940969281fb15dc19d86ad0d7e171c91b8837009e21dc4388b13091646ac3dd861b165248fc18383ab023a446a07cc01322da155435b800f026a0cec00486ad008230dc63280f9274614ec07e8d0f1982216c35f8ca1028613f46438503044103f65cc85a520be042c1e58c870d821a0a009c557001e04d419d916d00261aec03680f9160a010436886d30aee2d0459485c70916141c02b40f9801e04d407986d10da6343c03e8ca081e71aec19d88e710821f0c1d5887b102e08e2036c2ed0da22c1461b883705dd004e8b686b7001e04d419d86e900260bac33f82ed0d1a2c1461b8491106e4e5c61282ef0b8a41ec31f96d10b75004e8b6800f026a0cec0048013160a30dc2bb8b07106e01f4026c52505de019c6124013801e04d437286ad009a004c594804120f61b04245964e802701340078135067603cc1d583bb1082004c650864300fa343c124806c81e718bc19d93a3009a57d435b8557001e04d4004856101e65064a0d816727c2130c59b84c5092e04ac0d6896503f503ce19d8db500fa32845c582190716030c2998f9a80fb1b9435686c109163caa026c6b70dd2124434684910c5e12c435b855706761ba422982fb00a224fc1d583bb026e58fc328828d002656ec56f4013a74621045cc400f821a153c004817b2cce5aac24994930852003c0098af7181a306482b907b0a4a21bc83895312e05004e35b83e905da004c35b833b0d5a275458f8c7b04fa41ec0a4887108fe11f484b87bb069e4ef418380ff042a04743a684c719be051c28940138a623132007c00902f6153ca4984290856105c24996ab0d6e599c007801307b6013428e8b1320f649f49d0404d867611d4079814927462ca2009c609082e1adc19d86ad02aa058423a86bd0c7203f438d91271ee60b6405c85031ca217147d784c320ae102c24380130a4a01f47c7400f801205ec522854f292610a421586090c26105cafa84932d561adcb33833b06d2053c0aa847502c21af4b838373112e225429287ff107e11b483c80b90a06003c02680f90cca09c47a7416182aa11d40a48c2482ab14c4605414f86d20dbc1b580f316e6147483d953110ee16c463440f38dce1adc19d86e908ea05245c58b29020654c4311827d0d1a329c35d957f106e1ee44378ca101e64ef20a4c5070a9a41ea050c2d518a900f629d9065241900b61dd893e80173d4400540238d6e1ba43158d79077e031c01940098e3e0022005c8db1eb100268b6813f001255845268a8905da56ec10b8a6306d257d400580a10d6e05240168023029e3e3401e87010cbe19949a68ac5106e2afc87e944927f608248c1414faac252a4874934d04da2b1487e8837157d00b609f8009149a2a2417695f5014205242aa827d2ac205a40cc802d069e39643e487bd107e239c83d8abf155a43f4a5497108293155435b95610926014c0c1817f0332132c87c83ab295243a442081b1157d028609f8009151256ec5318a4d042e0da4afa800b151256ec53195611eb2190c37f87030e02085c1b480a100a6060c0bf8199029e37d40fa905f157e20dc56240a18dd205240cc80a11d5650d476c41498a7e3d52005c6e911c2068c0c981ab0d6e002c02984cb098e008c9488e1529220594369849d059a1a84a2f824921b90516582833b0f7a20fc0a490790dba0eac33f85c511ce426a08cc16b0289002619d813f02aa0024769814502d62cca004c1552bea155435b833b027e1ba461781610c5600242b291290a7e066408c8697221d00262aa81891f12002429d90a1181506262aa92412bea23840d38fff0a76302c1e396b7228d00267c48f550a765064a0d826d008a002493b8c0a82c32c1419d8c37043220dc17786270c7e0584011818904564f84a658f5483133e6c4708f2e82c357d42aa86b70dd2064c0cc8119005a1b3c9ad82290aca059c7574155abea155435b833b027e124c0298169030605fc0cc90f90996140c1d58145160a05243eb839d07320b741b482bd0c86053c6fa81f529d220dc61b414f8512589a0a4cb050fd220fc8459079186e1aec35f8cf105dd05161b68cbe827f0cecb4d916d029204fc19d90eb20ae1af43568525029e190cad382ef0c66429c0a28f73112e0e742e2910b05b2451c90d969314f20eac238853b0836188c21f4149a1d604fc82b86bd22da14940a4814f950216ccacb9396829304fc82b90eb22da29fc2a785250d7a1ad44b095a705de18ccac98895107e41ec83c8a7d0a0612fc0cc928a828b1af444787d2827f43ac8b68a3a826b04048b68c2b184e04d438f8c2e826b0cec35e8afb20ae20dc9cb8bbd0a89040609a81010f8a0abc2e2813f171e4d342408cb5022632f209fc13502020abc2e287c504321874abc85c721d60b6444f8cb91725040609a8345195e040419d93a3171a04fc9d087c9107e41ec64895af1d2a) (ReplayFast.packedGroup 6 0x5be402088b30916040201dc0cd22da002c2678c33160204f444b91ab0f5e1ffc95895330b8a2d949a6803b029e0bbc10d841d0fda1dbc038413da3e6053a086c0ff1506047a066c0090269031e0ba81290279028632480c680130334086800902aa599c05080530abe0746592800b15cd0286004817b292a10a420b966702aa0334086836f0bee1b1438b8893212e02840e8800b2df22c6a0e8cae50c4642048658bcd2a622d32050c547001205ec0aa842f292a1824050812905720434066836f063a1ffc31c855f10fa3b1c9e580b907960744b768aec83a3151c004817b02aa10bca4a8609014204a415c86270c2e0434066800b06f22cf456d849b048a19842df415582aa033400496ab0a610556b338008821b04340e880cd0e2200242a7966702f60554081814f23e618e420c8475112e4eb43ff82ef279618fc1e580a102525bb415c40a189261adc2a7800902f6599c374915922a2132c66f80a103690746b558008829f2e9c0058c1482072ea40058c20819b152c09280090a8e124c7a184290856105cb33810d0d6e152c37480cd0206042c34686d103121b9c0e8800b15e6053c5fa41d18dce2d14665814f8c4609f40a74189976a002c62040cd80125aac2a580cc829f21f42bc86350ff50496647800b17a5042e655800b17bd0336636800b1789014e5e3800b18ed00262a58189019a00240298a2302d2042c57281d124ce22643c7810d15c2430c56684250a9e0492066c10b03a2499c44990970d7a00240298a2302d210942a7810d019a21745d3837d029d07660368bac83a300240298a2302d210942a7810d15e62ed42dc812516ad06260298a2302d210942a7810d031231045a285b9024a2e820c4c10b0132014c511818302fe153c0868189163630541bc837b16fa18cc4ab8c89010e417c4d285688313042c04c8053144605a4212854f021a03348b188931132425c3c7922d039a02fc0a7c525024b255c043806f0a5600b2029c54f021a042c066814f0016152c0d886b70926014cafa8169033245442658503075604945a28b1b1dd220b44984125831220ec3e9882d21160e6c16e8931191e305461d90990abe049489c8b7d2b4e32220d8c161180d062685c8ee9274231020b0c72318d9053e2a5854f021a042c066849300a657d40b4819922a2140c0a78af3176a2f145e9885d08ea307a0a7c09924ce3ba4449882d212e15cc0a78c3b15ca11d4571414fa1e22e9a09fc10307c2417a085c54b029e042c08680cd22c6224c84b813f147229942af885d14ce05a4511413f801629249d08a8482172a8c54f813f14d10336066814706d2153c8a240cd86ca0da4086810b2a720332085c3692a72042a0a7ca7700162b220a4c6130c1210ac214962702064184250868c828f042c066c0cd14ee0db45da410b8016042a0a2d0b1191d042e27c8ac906ea0db462040fda142451c6b8894280fb538452e401380261d3a007c6cf19e1002e38f8009801643ac00586bd0dd200248b686b70aaa003c44a970715ed003e19d86ad0f7a20fc83c85031ca24a2c026811d05d60c1a004c00b20ae1af400495f10a4a003c0369396801f002400595f120ae149419d86ad001e3dcc319863905de4d342ed8c10801f0024007800b2be2415c29286bd0b8a4d3417790a7112a20fc83c850320f61adc2aa80fd00fa306a07ec0092be2002c35e934d05de429c44a883f20f641e42818893223e1ef400495f106761ab435b855501fa307403ec6d300f903f635b86e921fa451c10883050d0a0bac906804d02a903e60a180670b0101b62e285c70afd01161d5875d2ca9004e10c87e90f7a3ae2005c013001e20a4005806d06760024356907b01f243f48a3906304220eac0228c0b060a30bc58286230a761efc88594eb1831011600990fd04221ad419d80090d5a1ba4478804515be2ca41c58143009a098c92940f98aaa1ad42e285db0db21b7435d86bf0a06329c03ec1430b01011613e86e700261554007800921fa451c831821127f60f149de87b921724e841a7836902d257b4022814319321474653841b0c4655fc63d4045a7f6098c1948223031a506c02293750369002e0098829002621c43dd806d01f24ef410890fd06761ab4183811d212e515c315800f00121ba40058b33172609f4258954507160d3c330864b02d2031c01180470279002e00988710f7601b407c807d01fa0f1c004806d0f7601f400993bd042243f420785392482178c0c6865f0c96198419d86ad060e047484b86e902164e8413e834f02d206d462a931328360da40f981f71e7e002c27382d4821714ec58940fd802621c43dd806d01f24ef410890fd06761ab4183811d212e515c03e8009021643f43158adf096255141c586610c9603f40ba802282174e8413e8369069e05a407ec40f0c561ba42aa84b1078e198432585e3031a1eac0da941b18a903e643887bb00fa0eac43b910b002618ac19d800f00121ab46178b05060a084487e840f0aaa12c41e386611816178c20d86230a76063422280a72e2901f6009833b0d5a5824adb406d85da0bac00986b5001e1ba48b68c2f009a309483d83bd10de302c3f79675261e0bbc1eb8c18809b1b4c67e40138676003c37481350d6e45b4009804d0d0a0bac176806d0d1a302c2488c25241a141c0a28820809b03e42bb801322da))))) (q (q (q (ReplayFast.packedGroup 6 0x28e456680f90716019c281850f0a222bb4032864305ca008c020402d801e45b4580800b15c100260078009165e002c5744013801e2bcc0058b44801f0004016871f019a042c0098bd30dd21adc248845300122fa413e86e700ee0eac0228bef001e33dc5fa803b1789011603b800917d2107437486b70132013417582fb0922114c31395f50aaa15dc2c3861d008a2d5c02997110aa204ac0d690dd074e09041a8823080a7190c02682fb0922114c281850f0a2212dc02982e517ea417c12488491be901de0048be9083a1ba435b8099009a0bac17d849108a6189c2aa9249024e140c287851117de15dc30e804516ae190c172805317ea417c124806990922692029c61d00ca3b244374045927638fa009c0cd021657d424885550d6e09f4373800b05da01dc02283ab2492446c0d18c8f0026332c3678cf101b6331415782190b8a2efc79740138af25a94313800b2bea155435b80090dd2107431a8013198a049c90d93f70b4600c4014865f00d210b2022d6a50aaa0334085800b00ee0bb4afa84910d6e09f43738045191e10740298ccb0af218d40098cc5007631b46f991470cbe01a201dc6230a7600ea009c61d0d66004a029c00b0d9e33c466287c5055e565c5d040458016155435b92492e2204740798cc5001e0f1c6658c6d0c4614ec092803b8af20372016c5550d6e1c44000916d00a6040c248802d001601dc04586390076225c449889922161ffc88f8741008a06c400584910d6e1ba4026845305d633dc3d68c3280771c4401d91628117002c8b68053182900b6000916d00a6053c000805322da00245d5809902061244b5286270aaa1adc37186e9083a18e4b8388971126226488587ff223e1d04026845305f601145d2802d00a233dc09b8bad016615dc30e845b04ee41fa022c6230a764834a758ec721661234045804480a71c442aa86b700121ba413e836f00a601dc0058bd5009a1c9caf2405386de17c4080800b2df2044c1bc87451136458c0298a9f16fa019c644410186de17c42fb827d0d6e1ba404c92c7112a224c41f909706925794342867911a60134535853100a61af4b5286270aaa1adc38886e30012107431c856120fe18745eb83c3078e451c9fb85c50cbe063436b850311f503ce10c86b30b1d036e9fd93b1236d01de0048c95013232f409a82271856044c0078cb48077051c004836f0246429c07981028003000403b871f01b61acc2bb8627001600ec24586e522120d945a28c410c3a0bb413e87c5055e2e842e2934d215e332c42b8dff191d036e00580db0e3e31b401d871f0016122c26780090aae331435a957d078659d466583e7228e158464785c5083a18d41eb8353207615ac83740db8e3e002c06d86d119e2331206dc03b0016332c4798c8e819b45b40c4402d88461254016407780ee0262056c27d08d101de03b800100765a542aa86b72c162f1203bc09900ee000401d848b0a0e02b48a396750b8a2fd467c8124815b155cb024077800201dc38f8bee80ef02642bb842f000200ec24586e50d82141c3558ce115e625a44b6916d176a01dc0df80ad10ee21c443791ab223e218c3f782f505e6135c1e580cd2b0a53041d087df0e62107c0b78522819b1714b169718815b09f430e86ab0a0e15dc032913317ea171436895ed29b24d3411683cb16ae4c3c16e836b101e1ebc3d987c705364cac156407795e62ed413e896d12d2141c245814714ee337484787d3105a21bc1cd8bb90ae644cc170865680e3141c360880f10ee438c26b403b8076002409a96a500121cb45f4403b8c5600ec258872d001232f201dc62b09621cb4005800917d10006000803b00e201dc0048829185501de2678829015a01dc29840ad905259d48a382ef0b8a282c0a74077a426209444c813c80e300ec00080710132133c362836f0e2e224c88f848b241a14c48a385c52cea425c1a296f90dea036c5058b3c80e31b141b787171126425c01d80992df20024597403b8002133c01d85310aae089c0388893212e002c004807715d22eac13e9675228e0dbc1a48be30b8a19e422c40778002133c01d85310aae089c038889b0e86225441f880d1126425c88f8077015a59d41778521029d02b636285070916136c8c6930f00160dbc2f88ad9015a148c0b7810502661de4066834904fa0a1446f8ae507a21cca066c5070d8a19e49cf86d6815b17e419e4077891633aa038c6b50c561c4400492c7214e01c201dc6b50c561c44004916d0076122c906841b0a76209492286fd0c6601c61b7814702460424177403ba2da002c0048ae91756157c5e440018076026428386c522da01dc00480ad091601c400084d7241a0f2c41280cd0df902b628386c500ee00245d58ae917c20dbc13e8717112a224c406883f212e44cc03283490b8a2f8c34280ac80ef19e43558041175a0dbc13e931b0e2d000601d916d01321b1400480710002499c2f8889515c22eb441f83ad226601b42a240718fde204443786fd00e244ca000c48b0a0e1b14004930f09b2136c1e580cd0e2e1bf444b889511361d048d5883f0e8644cc36d8bb9067e01dc2b980e5000103361b7812300e2116484440778fb61c5a038c36f03b2048a000c3f50bda0004099877d21be01dc46f95e712a900060008105103e4a7a01dc6c50dc6002401d82ed06de4c7c38b8893212e) (ReplayFast.packedGroup 6 0xd7491680fc86bb2b8419d8b0080a70d440f9805306ba1524908901d0a822bd21aec0532ada1b34375836d09261524b2c8169019e1a3435386b91c4237b4927888105da42e407ed5871599014e1a8801303e61c8407e836d1eb60d440f984930a922384948805302724e4426e812b09ca4b9a07ecae115f22bdc720813501fa01042318b0086a757f40ca962e86a306142a4838300a90d3e672824380862c5c32095c5165e2c8435484771612090c4438ded2cea451c5968ae90b8a0f5c19d92f4848720fc83d8ae880872cbc5218ae90676119457d834f07320e741b882d915ae010c9658243030205f401989171612390458b434f8d521f5c3ea883f22f641ec6f692e316410bce2a082f286930c2409a433f8a7a447c8bd969d2325005e05f8016867b2b7c56981251c522b5a031cf831d6e38947378f8702a24cdc031876b08ea350a017c4f129a200bc1f1430ba0e642f20e0d09f1112221c44087af0f7a42e40e093a084c3162c4498c390ff24252129c2190fd21ef4958908b11ce0c2c13083fb1a05028e19f8253164a028c655833d18422ce45c38f170c66569c651433f84a632748ed833d18422c944f480110131028e0518169067a30841298b250c4209f47cb80988147028c554833f19ca325219fc25318ee0cfc720851c867f094c29e833d184231dc19f8b87083a1b84592862104fa2164444958119464d34b3a85c5193a0abc04c433f84a61a0459240a3867a308412980a305623252051cc77067a30841b682531c820d2428e87d501460e6c5c382dd16490cf619f8b8704a60cf464a853d164a1a0463b433f85160cfc8aa8aa8867f0cf40df833f0ac6179a19ec185069e0cf421e8aa906e22c948cd83490fa90cf60c2833d110241c465590bd069f4b2c5c3433f867e224c1a4d17b223e094c8ed8529193a325489b8a130a390cfe5548cab214e4abc651809b170d0cf61298099213e2c92198c6b908b90cae332813910a10ca688f917b0a510a4614889a503d90c9e892913f0b110c8607a82e904e6162443540d781ae48ac1b1425f8a0e15ca002c6050c0618049a6800526f504d612f8c0b026a301c35e86a906424f6c3108af48643097c605863917f90c7635e8887112a4984162425f980e097c19d8ba484bf097c28e8c070a0e04d436086a90db621c48bd971315e9097e603831d180204d45fe853d0d5225c457a862110b24f4c31b88871116223433e8685091e11ec23c87bd107e1d043a1856f0a162e9419d860724160e7412f874c863b15643208f6906d2301c24c86eb026a58a45d2833b07321f548bd92cf23b614e4601953b0d7204da14cc1f301ed070613e8621053224aa0d2c28b22aa026a0d0c5c529f901fe10c827d274232b44954027805e009c0a08e008007000c03f815d0a25052e7928f0b03823a8a07bc2b9000d000e25b81a302ba144c2038d83094e12e40d081a51b86529ca94948d0b36052c15c8ce505725a6415c86eb02ba0d0c0df8a2d03c21c746b0800301ee045c190831d1c710c8621c843b2019045e179833b1afe096207bc1171cfa38b407b932a82970574a538321034654a40c7858906be004a001cd5d1de6403c80a8e3b1fce052c0014321864e0c84a468d8305720ba41c28012864f0e3ca464321a91a0e3c0ae82b91cc90c7621a8e3681af0a2c06b431b832e348218ac27d069d0006000835c862700042c243118002368a180c00116d902be00080ae85ff00046be42f580022a72179c0011b110b6e0008a8e85af0004a4142d38002230a168c0012ab50b3e0009672859300048f042bd8002289a15cc0010e5d0ade0008b90855b00045cd429d80022d5214dc00115550a560008b8884eb000460b426f800231e2134c0011541099e0008bd084cb000453042638002330a12dc001168509660008c6a84ab00046464253800232a2128c001158d093e0008c3e84970004611424580022eca11dc001197508e60008ab4846f000461642358002325a119c001196d089e0008aca844b0004543421f80022b0a10ec0011991086e0008b9e842f0004667421580022dfa104c0011745081e0008ca48407000463741fb800232020f9c00106cd079e0008a7483b300045ee41d180022f9a0c4c00115e1058e0008bf282c30004625415580022dc20a7c0011525051e0008c5c827b00045e1413580023022099c00118cd049e0008b10824b000456e412380022cc2089c001164d042e0008b1c82130004525410380022c0a080c001167d03e60008cb081e7000455e40dd80022e5a066c00118c503060008bec8117000464f4077800230d202ac0552dbe0f241b18429085601ce17f803280cb06dc0b1859e80a74024802856b200d0116000961d1bbd00ee0608ec0805b0bdc1bf832c80474b8473f4017853e06fc1b896cb25c23a246df8e9e80270004039400f802e1082005c3c7228e154c85086430cbe198422b8d0b27f60b44abb82ce80133e747e082971c69000638f8001001e0744016801306de0024007800b0046458c58d4023801e004c004802d001602642f88a4906f22b6c2aa836f0dfa1ec444990970dea17cc13b84910d6e1ba402686d308a603e417d850f0a222c6c313864305ca185429b805101723b1c0b0400b86de1ba400586bd258e225435b855509220134369883f08a60bac17d85f1263a)) (q (ReplayFast.packedGroup 6 0x1d042b78517062a04220a7c1e7053e00ec365800b044a01943e1887b0142053c10f95a701b5053e3e1887b0f7e1ffc885833b0af21afc91b8635241603cc2e2914720c6053c16d83ab227a3b1c23a8797088108be0f3833b001608941768089053e00ec03282390dca0844050887710e221bc39e87bb060e04fc10f85790d7e18d43a8848f023e1dac3ce89230b5a17142e3822e827f002c11282ed2b4e03cc473810881431bac0f3833b0d9646e404a825f0b8a198432a920b01421afc10f813f0ecd097e9a694fd043e48dc079408980160224112422fa9fa03ca0e7c0950016043e3908012812b002c11282512ada022613295bb03cd002e5b580650ac6019411c86e504a200ec20e81e706764b8c079800b106e087c04d82650c7a220a032c35100ca48442ac913701e60a6c11282510212079c19d82ed20f64f04473401b83e6006a032c09500ca0a6c02dc5590a92016cb2c818f03323d82032c03b04a202540a782250c82124c2a4806503ce087c19d86ad05da41ec43b887123561eec183811d21f2022426286b90b8a0eacac180f2812b02540a7803b08ea094416a81672ce2079c19d81f31fc902562a48503044a19042ac8f69226a043c128808706d2079c30981691dde128c10886bf2a7a087a032c47510fa1ffc419825f04a1002e005810880770254032803b04d208bc54c853d0df222243d792e315360bd4534809b039d08be04a8a690922019401d826924fe2a2c2a0920711124b8caf587af1536073e52a9533147d025601d8095039e158c5b541cf953e09a41178a96812b09a454b806500762a8c9ee8a99012a0dccaf58a5480cb09a43548a9e8077073c551826914f600ec54b8a9f00ca2954ab68563045f29a483d846310e22a6c8bd913720fa2a2a032ca9704d229a41b5830e807709a453d822f039e2a8c1b58a5506d257e454c80490f860ca44388a690d622a7c9de8211007633a433e920b0b8a4d34a7e82f4807729ec0e78aa3045e29a4176826906d629541b495f9153201243e186b1153e0cec183811d277a084429e87450df222048a0929b02d2106c54581f30aa6019401d422f839e2a8c53d8a6904d21ac4176831d045e2a6218ec2690ab24844b2c8a8b02d21504926422f84d20bb4358853d0f5228fa0e7ca7b04d20dbc1308a68812b1c441348a970ad21b1490887171516224c30f8cd480a71ae41c09157045e5b7c9ad81290605010604a801700a6073c07b804103e649fc5878e411635010604a8041039e005c0298375063a0e6407b92c70676224c8bd81f320fa49fc571431d812a01041ba87d50fa645ec8389094839f124c00b40fd8a923bf206cc18503e5010604a801700a60ae40208043830a004a020d6590ad24e1458f8e411625005e00b8095008614f41588329105e224c2b780d9160a01041b88adf25964b0ca7081930ace3e22020c907121614f4194882f0ae20ff4024874307320e6c12e815301ca437c5798819252e0cec286888117f6122c8a09193100d005e00b809501fa14f41588329105e15bc0208e508093209c44685288083005c366809500a6158c02083692c05010604a80530ac64ad41c1955503263dba00bc09501fa133c18e853d002e428c440888b111a1e2c3a087430ade15c41fe835d07320e6c19a815304ba03949718d87008204b41a38467039e0cec02492c486bb025418e80fd0a7a005c851888b0e8212441b892e30bfe0104353834706ba2c3c56894f101362c321aec53d2162331cac88ad2868f2b8c8588ae4802f025418e80fd0a7a10bc00b88df11c602649678881111622343c587410e8615bc2b885090a160d1c1b8800f15990d1e1cc839b066a09740728d87100e1edc096917e802f18a404a80fd0a7a014c18e8641252e222c3a0857108e24fa49718e210aa610841a38b1b002e2b6a1a3d297111a1d0c443883f0d620cec1cc839d06e20b64569866b27a6171426a431d81fa025429e82b1063a0dc4074813503e60d742a98fe711c23d7a18ec0fd056214f4570835d2bb24a5a04aca49068e28f40058a41063a293407e8095147d0d1e0058a41063a29345fd80fc8017002c710861f147a0c7452686eb09221ae41e384531db9002e18e8a4d149203f429e86fb111a1d0c0058719147101a637d888d0e861c62005c31d149a1b2c07e86eb0dc20da451f853d083a0d7c51d836b146e193c324956d00161bec44488812282147c1a39581148e4d34ad380db000a1d9c124905f0cc2551417d806880170c74526835f14760dac51b864f0c3e38840058a3c86bf0d7c9718e2086bf0c7452680fd0a7a28fc45093ab067e19f4342848f105e21c451c92e3008215bc2b8847b08f22924905833b0a16174c3a68df6863b28fc388831d1c52290a18eca4d06be28f418e8361147e291c31c96751c4240dc52443618c661b0c51c86b1214e4f6c4498e2122f64a5c29c801f24210c765268a4114920c7441f907b14710d7e526861f0b9a220483880f714921af4afb8a372bd607ca07ec243069e124c02980fd14820d4451d8a3905da0d7c93c81691492082c83d82772c4621c21afc05301fa290451f8a3d08ee292207ec35100a628ec24c85592c2e485c51b8a39147a0dacaf9405380a6585c2ac849906a21bac2a49659010e58bc0b4845306d21a9c35c8ded1102223485c87430732) (q (ReplayFast.packedGroup 6 0x1668538ac8809b002c044909f110242e444387bd11121ebc35886eb009a2a149d0945705da01fc1b48a5f056a2aec0cd8ab30d9a189435c8149004901360058089213e0d1446788cb1102450400586b106a22acc29e82b5020e501201bc0a90676002c044909f110e20fc35888cd154e03cc377833b0016022484f88870f7a22243d791ab0d624b8c55c88e70432422ca9982eb0cfe0c341d5807d14ba01342b6811d06fe00dc02c40f38676002c044909f110242e4443883f0f7a22243d786b10c420bbc9d094572df201fc1b48a5d158a2ae432188cd154e3da401d8ab1275619f42f780c88153022405480130016427c443883f0d7e482c2e2833b0ada53c444090b90f7a1ac415c85070c8203cc064800b0d622a049d082ed06d23da401d8611155d0326a7e86b904220324175830481e7002c53e8aa5035e0702054c00b0112427c443883f0d7e482c2e2833b0ada53c444487af0c4202a42838aa529fa08449fd90ad05ee295c1458afd06fe15a415c81e4815300ec0058089213e53c444090712e0e03cc08485590151042601d834525c645040058621118a230455795df0a7a4eac07ec41d04fe09ec247848d088d03ce01d800b0112427c44090712e0e53c40798b6b057103ce9dc80a9a5c62afa022c2b91f19002e02282510d7a002c07e80a92bee099404d821f0212079c19d883701e502a602282510d7a02a407e90ff06de089207ec1e701fa0994022820904a103f60f3810901fa089404d821f112e46ac00582512c4203ce97180f2835f0844a7e40fd83ce094444d8743008a0dbc38c40a9808a18e401d400b808a094414d800b0c7618cc132821f2b4e4d3407985c50d5606bc44a883f2265002e022829b007647cc449911f112a20fc40682510a0e002c11c848b2326335c29082db0796087c368967529b202a4079400b836605a400580fc836706bc0d98045044a224c84b836f10ba02220d9c00b03660a6c0d78893223e08e49f5841d0075082682b8108835f011412886bd035e08948538713043e18ec04d8264835f01149848250833b0e8c883415f891a03120a7c3d5008e04a422884c281e31aa4358809880cb5c4c152406386820ce404c405380c6082421e8e4f017a1aa403286cd00a614e4078827722a903c605e92cf11024504443883f11120cec83d8b8115aa2dd48c986211bfe1a145c2893506622e0a05ecadb0132028c5c78b7d0c42376a029ce4f087a08243548053067601965668b4f16a22d3431093d480a7393c21e820900a62b345a7850700c9014e1048e4f087a014c032834f15aa0ca41634065ae2615b4440867d0d8245045c08b750a7a464a029c2090d52393c21e81790a06141c5c08ad516ea14f4024862100a64f4c3e18b830d0a239a031c0f700ca0ae405e836902f206fc17b915501a6449419380eb064203c416a8efb1e3206bc03140bd80ca0ae417b838122aa44941908f7080cb0e04104806502f2053c56d80990d62085c5c78055017a14e45be815f0339085e10493dd01a6028a0a7c20900ca1aa410b814f138a2b5c9ee80d315a9085e10486a90d7a11c431089f30c6e082429c853d02022dda032c20900ca2b7c5ab9713110e20fc83d80d31715082610d8217056e10f410482270539085e10d829d02f2034c14a822f04120e24b6f907b077a21dc437815523561fbc98783cb059e33ec10b422f853a086c113c0d3052a41ec437907123e6085210bc29d024a33dc95880dc83cb0d8c1ad81cf83263e32039c2fd00e5070e14481c2838f1ae452940278da6009a067c0cf0585017e0df8d1c8073125402f4015807200520e1c0292c4d06ce0c280fc833b18e484840578d5a122c37286c110c6015c40585c524ba4c3a0c5c19d1ef1057e35e86c50145056685f81f682a3154cad440eb864e03ac89240e38d9a0e248dc40978c861bbc98980e305ce196c04b414f8d521af40a78ad527ba2b5c56988bd13e62b4489b8e20829f156c19e41458cce102ca7d413f9e4a070c78541159afe08ec29d82588203062c02a40e1a0523a8c0e38f0a812b03849c9816501c237bc04a94a90cdd038604a81670157034c0094095812a059415c941b0c820804ae1816681430b741804095a8360594100838f07020a62017c33f10a500760178f5b10a2028403d801d27f2427472c86050c1653843778e1f1e763b6c79a914d01561a6472f401d9eb62144050815f00f6020c0178edb1d5a001c04a8f35003a1b3415c4095812a50d2050c8511c3e3cec0508f5b1e76387c07088512832506c1a18965049a09b47998f290546095c3da82e2812b06fc04a40ab838e349204ac04102120db408140458016089a017cf5b1e7621440178e1f02b2011404a80a1852e3ca41368342812b349472f81e50113010408440459aa602ac0d981b909562012017c1bf008a387c6a98159022a0c643448f3328f250641a18f63005e53641368f5d1e52169c14b8041020100769fd826d24a60072032c065197a085c29e8b450132216444487af21ce45540698ba1051e028ca998bfb198a33dc6364065842e2d1404c909f11161d0410b938918da15040a2401f8aa6007a005c09500ca158c128800b0d5a079a005c1cf0112002c112806504721b940f382ed0676053c9de8307027e0844117821f014205442bc86bf10e221bc43c8751212e) (ReplayFast.packedGroup 6 0xc15c405b8d5a1aac060404d81e21be201dc5df0bba00d2001c6cd0005001e24986b90d1a189402e82fd06b20c0c21586148007000c37584930d721a340038ce50076152435c849302620bec17c81830a5a01bc0a781f51d6240b201dc54900061bac24986b9019e1a32003c5490dd6124c00186b90d1a15640674003800601342ac855d0016001c2a4805b030a05fc0c1852d00c218a410581eb03e606f405a806900f60e34061803b00de513c1dd84c480f70a4c17c820d099a0cbc390944f06360c9a034c00b0dd62c8c0b3803b06361c84090832680c3000c0038549009a016c0c2855d0016156403081bd132a4c9403d92bd021e00ea030c003000e013406c805b8a92157400585590c824644a4a81b50c0610ac214932500b63d342628e6d05aa360ca4084871b3644ba02dd5670369001e2a4804d0aba15640018641252245cc262800711c2016c6ab832c80b74644a4a860308524e746228f4c800f000c2a4804d0ab215743209291098a124c3908007232252543018429225a0512003c193000e01360018493242215246729659241e54ec02681390326016c609928e80b7532c2a48e150456016a026c5190099000e001854919ca04ac00580e7032e066403080870ab25154049406181ce1524249806900c2124c37589190972114a030d4dd0c2615643208f690dd60184191831f2b66083c11580db010a4792034c4930a92000c073819919ca551c034852f032e002c049c1070076024c00e41078926152400180e7033201a4003852e81cf33942a48003292a59642ac80e70e42041a073c00b00aa07cc0734107aa8e002c3758d3301fb180c15d80a8800719040ae818f2322152467294952cb237bc30184290ab23d34aa38003166e37bc9c888e11dca1c8419640c98572002c09f90288153479c77240899f7640a41558ea280ff1b4c24880830a2204ac09d84c5033a4a3a035d0e700a5016e77284290c260ae4672806b02ca4a441a9859f0d961564037805b2a7a0f92035c1b700d314b47b0405b86460c7c107404d83e63d8201dcf5b27b23b6a01bd029038a3a8a003c721000d002e01b804d00b60264005808900ca22243d7809b0da2297ca998331157500de005808900ca22243d7805b00d201ac01b809b0da200ec531953300fd00ee0058065110241c4b83803a80ff0cc455f406b80160224032888120e201a453b86bd2bee293c02d809b214e29c2034c00b01120194443883f0c42016c320803b00d211dc83d8ccd14ce29b44d4927e80d3022402d806914d60e0c45488ad0076002c02d864100ca22048a0888900d63da453680a90a7a29c4340811080d300ec00580890c42016c366864100ca22243d78037067601a404d807f1ed20cc406493ab0a7a1a14340893514b5032652c9533155d01fe02d86cd2c060d442b140698706016e035800b14ca2a1419d805b14fa1b0404485070ad9016e035807f1512016c034961714fd01a600580890c4201ac5328037150a01fc544805b061204d4083803b0d960cec9d58685066224d4540405b80d62a14532800b00d2171402d80c914fa118c2198a81226e29fa064c06b00fe2a245328a850016041caed92cf14fe221c440883f2282482c33e91930075016e03485c500d601fc5448a65150a002c09a861f084e1dcc33e86c10a0629f401d93ab00b629fa034c06b0a4a01fc5448a65150a0cec00580f101fa2224443888d0ffe1ef441f874320f629f40648a810aee53c41778a7b2b7a18f41e58069026a231c23582a105520e5a034c06b00fe2a240058a8514ca03f444387bd01e20cec41f907b14fa032454094f105de56f41e58a7b0c3215dc44487ff0a4a041caed8a7f0f8e4aa41548068820f002c29c853d2c3e29fa07ec06b150a002c8ed92cf1502451c16940f386761ef441f83050cfe41e203fc711053101f629e926480d702240358345053101ae366800b00ca220485c88870f7a22243d780f3023a01f401b82ed00fe0cc40358cda80fb002c03e800700ca222413e862101fa04dc0848491020d04de0058065111a1d0c527836b233503f60058065111a1d0c1b4838d01f903ce0058065111a1d0c44090b904fa03cc1b4838d0dea03f68cd8a4e81e71b34005807d000e019444090b9110e20fc3de88890f5e03c413e86212c0603f40798107021200dc03f934d2b4e171455d913315490426005800700ca221c41f88890f5e03c43208621013229ac89988cd0b8a0cd49a68a710b8e29bc35c9147065642aa083c6cd2c06190437585590076001401b8a711bfe29b2002c249000a417c9a6876707c219843488849026d03ce005807d2c06019444090b9110e20fc406888904fa188407985590076041c52788a5006e00441988a5a820f002ca2b82b314d903ce00580f101e60daca2b875f07b20264535812d0d0a19fc94c40fd892612442b140f3949e297c83d8a5680fb0d140f940598d522332026c099006f00dc56080590c82013454292b700fa002c044909f1102450444482d700762a1446788cb0ffe002c0548ab303a6156493f80a310fa2a42054c6210a7a4eac07e8dfe809b0164320807d0016022484f88810c4209f402685590076577c559407d8016022484f888121724fa4542958b274101660058089213e22048388058809b028c363800b0112427c4409071009a)))) (q (q (ReplayFast.packedGroup 6 0x20fc02a805d00a6002a02ec02d004600bc09a837116e64b2ca7092c303260ae47c54055805a008c020888d0e86222c3a088812282317c4d889b50ade0e6c1cc857104ba054c07283fd00aa2f1419d92c480ab5a1c4034053805a008c017813501a62f1428e907b18d9010601680230c1e1bea017c02d004631b4017800b178a0cec232402f805a008c636802f06d6010428e830f17890106011802d189a00bc02091f518bd0106016802306d631b4354860f22f100be016802316e600b40118c6d071600bc28e804118be05ec0298539292631348808bc5082e184c3048c6920f616c443b4053805a008c636851d259e221c41f907b17890106016802318da00bc01e851c805f00b40118c6d0d52019c63484d3189a1afc62f84ff0c222c4a016c0050c8200bc016803d00c21884587403d865220bc03e402f800a000c62d86a9005e21c48bd926d161100beb56851d000641ec5dd402dab8a1472011c041005a00bc005871105724b2c1bf92c3034a061401e888120e20dd40119139204e14f462c4041805e002c01180410a4e37f45b7402f805a0e04017403d804603c401e402f80aa00b48738053005e57da02ac023005a05e4449917b01e200b4011803d0df214e402a403d804649b418886f8805f1b14069851c805b04d41b78023026a098404c92c7112633cc5714027a1ce004a011c7110046009c0058375005a0554a7081a506fe4b2caf581332182045caff402d8616049a013c13d004e04d4873812702aa415c12c40278e220d14011c1b1027a43ac09a401f9c32017c70d4019a24a1624139904501d603d40fb40178d82423491c82c4801f0cec5d440098a0e0762002c00f0046002c002800901e20ac400b801916a1005e00582b108ca0cec00c8b8e801300240e882b72b7608ea004c009053a0ddc133400982d60db49d387cd0f1e07340168255017e086a002c00b001e008c004801702d619043758873071a55b42b1802704ce021c09e8491003e0014060818902c6187413e80ad1bfe1f2a013c4cf02d60db408c93a70696018c19d83370f961f343e982bd04aa1cf4412878f073610740438523039a072c16c8259091219f424780b901760b3400f8005136608b4131821d0b920f342d740178016074411d8ed3024500260058023001e0db41a282b1071a55b42b1802f066a009c00480170676162c08a8c7f1406316a00bcbc91c822eea004d56d0ac619041c681c3001618a40288025002e07cc1468f5b2c3635dca658e85044604ec6ca8535001100be005836d07321f546798016805b0cec08c4023801e0d1402e8012801f000c0058023001e03c41c1838d0a4a00664cc8016801f008c00580f1001e006400b97130c422664440852522821b34b018563005a14f46988471005e2d3472096d705ee2d2c0b480d70c52154cb6f8d752c7e13c40a081ec805f5c4c44587410a7a15bc2858509111a1d0c44387bd06760e7417082df005e4b8cb8988870f7a18844968b791252437c9e987710d0a123c08f8606805f188410c88e7061a1a1417893ab12361d32016d713111a1d0c44387bd111246ac5a8892506764b8c1ce8b8d05c20b7c10c88e721164ac4079830d05e20fec285874c8033003c011809901e2002c00b86211332427c5c7893716fa02f4443853d275634c4720802f0d0a123c23d8b6f0a06071c1298b94801f00b40118641002e00640078099213e221c31080f11856262460a81c3275634c423d8cf70d0a123c1298c32803300b404c8023002e427c4468743022a0d2432095d5040a4b2ca70809727f6067c0c997151e5a066416c80191d6500b6011800b0c821b34aea905b0386158c01e82052596538400b823d033e5c4c007817d03022204019878b29c24b2c0cc816900fe0d0c016812d09ce072426280b907720b9488b403d8c82416c2b181c32baa0a7c01186eb061204d4314801703e65c4c3108889110e223439e883f0e8633dc11484910aa6001417786bf007a2e9c5d58bad0c6a37fc29e93ab00da16b413f8f9f091e057a01ec6bf067653c4905839d184e171416c8d3108e219aa011c64100de008c0fd825510ea0e0c9f48563007a0814133833b00f500f60858255001608541b882dd007a210c470826706763ef201ec10b042a0b7479e956904aa099c42a926a804721d4042803d001602fc1b8838305ee035c73088431cea0b7412d8023031100f604286cd0c82086c09282b707064fa417b856325c60a7406e833b007a20dc0aa82ad0c52036c04d817d01260d6c9fc829081370bdc1b196df052204a424e409382fa0d5c27a8992810b024c04281d1259605a4043800f0279021e29d8086812708ec965800f02d2096408a808789be1aba042c3870c820cec04281232596026c0e1817d030208cc41b830301f1021619d8387040a179c03d8562807b0cec356853b08ea188c858803d106620c441c868522161ef43a1830508860a5c1ce407ba7f64b8c96594e1047a064c0cf800f00fe0d0c7a98f270a760c4410c80cc80df1904375824f002601bc29280e9071a55b409a856309220914002801f06760bbc03b8837020501be1278275048a008e00580bf06e20a7c19d806f00462384a0d80d51cc1008e0118f4880df002c05f829f1b7e01bcab592e11ea901be470941b2d8101a609483d480c333345fd8c4880bb) (ReplayFast.packedGroup 6 0x3222015c003171e0daca95862104850096000800306761b04283907b0ada21c48bd92cf0a7a090a00dc0010006001400d8c71008214f4721401b81460cec000800300362e049d182428037028c000841d19d20ca4024867d10e21f0c3a2920b277a515c2e28211170a53f4a788b82802b00440008003002a2d3c5ea8bc70cea18845734015800202640018015007a2f2200ac0010132000c00b80230c5200342a98891002203c41a2859d17c62d441eb836b00da006a008c0010022026400281bf053e00340788003008e008c179861f2412222488587ff002e2f6400a8bc6802f2fec23b8bc88023003400080f100060044002804700462fec9048889110e1ffc41f907b196a21f463f401185da000400180a306760014008861929e2476c6498c751112221c023853d2756442c3de883f004619f4a758e8d2415004600080a3000a0cec232829f0006011c011861f0a82482444488871102442c3ff87bd107e45049de82110022324c63880158af218d476390b3227a1e5a008c00105da1504051833b0c3e37dc8349201241a05b49059079091a171428594fd1936278463980611bfd00360088001000a1b2400a95b1001a14f49678881228201243a28345065221c40788085002e0bb494d81690f860cec18381bf286a0474a79839104824d3412481f30bba1984166818d03de05447794017800a1b24a79839100aa2f5c5e3919304824d3433e81f30b8a17743308f57031a0cd44284011802a003402a8001000600445ea8be10a0e4d3430c85c5002d004602a8001067601bc02a800313b60044648401580aa00040018025002a2e045ea8c9106d65d1200ac025001a001402a800101e214f4967888711021ef441f9141217200ac19d82ed277a515c183929b0082247c5c180ff02de464c109867d091a41e4285801480572f1c5a78e2f17ad009600686c9000203c40128329010900960028055001a00ac28386c900020d140018bc916a22f8423b838f04820dac141863d0c32008c3c680170c52105c2e28025236e0834049402b8a0e1b04000800308c641e4438911f212e45eca2b85291719003602a80a301320004001800d13f632bc008d1db0022090a006c099000203c429e859d009a272c6428011163500061a28003005a001400680a30476095403680010626087447980230c52154c448804704360dac00dc1f320050006016800d0036086c001823b04aa1074373809928ae1f2c3e68825000259d4131911304b5006e9a695a704b602642e282af04c500361a2801b009e0904320802d00da575402d805d000a0d140179531269a417c124802b07460e941ef81f30cc2197c166818d003a032c05b8553001900be28386c90c82000c15b802f0539016e02e800306d6016c0fd848b0159016e141836b053e01742838003009e1b2401686e7068a18f402d94d9236e0f2c928906300da090412380930046025c9e5807901f1024e36494d90c8218a42a9807b016602d40f9829305d2401c73685b680b7013c02e86c10b8a0d342ed80030dce0744060805b083a122c03891130311017601681d9005a013c19d82ed00ba0dacadc405d85a217142ed808b1156044a027c005005a024c283826f040e15e431a81d92b760a540238023009e208c89e8112809f000c01680930a0e08d4103826f03b2013c246848f067618d435f86af02de017404585c70b1a48dc1a68877018a548202ec02d0126141c10381d905da1ab419d86bf00ba1ef441f8305241608440d0405d805a000c11a853b04de11d44188570809f1afc2bc86e7009e03b42e285c71042022c906805c812700b40018093013609bc0fd821509160dac056c6c1015a099a04dc02d0126000c04d8235056e0744877907a813700b4049809b09161b0405082ad02c60dac056d07b0d5a0bb4ae740a1812e008c24586c11012148467c87ef0b8a21bc8a390790181026e0168093040e0a5435f81d921de41e2049c0050126026c1378207008e1afc01182210676076204dc093000a011cb4a8022808f13243148553112202940f68047018d025e23a8582812700141c88641000608d40fd82330d82202407c86250336009420b85b110ee41e40e840878a8214ec11a40858a0e1b044058871261e1b5c1e585c529b101fe25b806988ae01a203ec483078101ee9288fa90906115a037c5070d821aa482386da80db0e3c00240699a02008a033c0a10621018e8198e47086e412a030c285050e005202ed1470045015e03483a880a70d140094037879e00da020d6ad16e900b6b5680048047008c0168203000a008c016820300825ab428e4041805a008c1018005005a008c1018003028e1b9402081350d9a01ac12c8161027a049c13c863d0a0e1b0420e907905ba21bc39587ef019a14841988132808300b401182030006051c2458641099e058420e804104b2141c029813329ae14841eb818701f618d467c80cd101e202c23885390b8a18943ff911f0cd61ae4a7e921d08de4fac13583eb078a02e40b4818d2b8252047bb4053805a008c10184cf00a6033402ac6250bb656f4928921c80a7008c01682030d9209642838003028e19042bb802f0279010601680232ba6080a017c2ed00ad00b6017813500820614965802d00462f143588b731626427c4cc8887001620fc0294041805a008c0578041110e)) (q (ReplayFast.packedGroup 6 0x47ecb2f904a801f0004008800500060ae40078179229a455c1c091550356056400c40118002000c15c8026801b000400640098002001415c8e47000200240d380f6801300040228005800200142a4800d0ac1001600080110012001400181bf057250d475b4011801200140018001057206fc00b8e25002606640088f191eb2041404680151291004e00082b90162004a00bc001035a03da008cd6f04e2004cb8b9154801b000c15c80aa80170afc03f40098002001415c8eeb0006002400082b9000607c40a185610202004a004c00b0ab60022005c0010006050c2b04009800215242b04005800200140d580f6800b000400181dd03c20ae40028561099e00240058e5500be3932005c0010572075c0ee84cf001606fc047800d1e123a9c0088f05012a371c029810c8023000407f808f05724d4c3b587710f061d640b98c4301ee069c70d400d80020ae40eb81dd099e002c04781bf020a03dc0d3800d002201d400ac7790f0a014c0b840119a3a3b2a006c4cf03ba07840fe81bf012a138c0068ecd143e104468f400d820a06fc68e801f1d7a252424f87792cc21d54621400b9daa017c75440098002001e0d180f6800b000c0ee81e103c6000c0fe81ff0d3e0004b0380f7007e4562001c001000600242b486ed00160ae4002800d001e005430186130c1210ac21480fd002234cc2798141064600cc00380df20010056001800d29290046007800d2229003e0008298801b000400182b900850016000800d0002000c004856909320ae45118139000a068c0d381ab29ca01a42148ee51ffa38542078cd8801300240019659000200360c980f6801300040224003801a00042b3800b05720044004800301c2065426e81570502414c1008ee501023fe49f980668013000415c85670022002c0078629002a182400b80090295005e26e8a170cd90056000800b057200541c980f706aa06ac0a593f32eb100560008629057238440058121001213740a5401180020ae42b38e1125c20f3ca6f961b013a190c064809f001e18a430a400f80020ae42b38e11004604e4825800f00224b8416080a90241004600082b90022391c21c883520a50046000800b057214d40c881570295003e00081390046159c15c8625001e00440d4853501de04bc04193468023000415c904b004638440058e4700c610e4829815b032a12ec192814a801f008c99282c12c36018c69f866e801b000415c91ac8013000415c81cf000b000407b40038002002c15c80c91f1a00dc7924001800600140008e4f00d60e240bc800d0a86454c35c8277003a00240ec8029022500260018005000205e4004800d0a861ae4035915304ee007400781d1012e099a007c003000a00040bc8009001a150c35c806b22a609dc00e83bd004900360028001000600242178541214622048a088890f5e05e40358e4f001a028c04c854324261ae45979533195d003600280010006002421785412146222430f806b1c9e003419d8017002a2f543408bc6801b00140008009085e1504851888d0e86221c41f888901e2187c03588cd002a0b741ce4001800a1904ae280010012000c006824f005608da006c00d00060004004801101d200140df861f257e2224443910b107e003c5fd87fd12f6028c3548c0d00364eaa007cc2b00b2306a006c001000a002400182cb2d5a00b430f8bfb001e0032016c24f005709141de824a8037331c247848d003500462a0853b046d00260028641071e570c008800100060024164824f046e09d41258245083a141c83d80a110ee21bc17787ef00aa4c3c03b83cb20be14948898102801319041c795c30022000c03581790a86454c35386b904ee0074015826703a2030400481d90312107437280a10916444c0388162805705e42a186b900d6000c008802b004b03e4012812280570cec0bc85430d721a9c1c796df07a6455c17b806b0c82570c01180110052044c24586c10a0e233443787ef261e13641e5812d007207b4094831680531904ae182dd004a0344045402585ba0ceca9987af0fb20e7200ec23b0132095412d82630dca107431e87868023008c002806d0d9a0044078802503e6154c32095c320b600a40bb817503d2075c015803105f21324700833302ce506c97b820d006a012c00e402b8d9a154c31481ed00a249448688fa90316065c0b381f8805303c40088025000200b401480a500561492016c0f1002200940f980130e3a00bc2a98db30c82570c000803503ba06e405395750a4a13240164035825604a42a990bb0d3e0be402b8d7303d900be2a98db30c82570c17f81bb03ba07f405990bb03f2059c8b9402d8aa618a4094812b03da014444890d1007600d411f91b6805707cc032888d0e86188407885530c52000400182dd2aea029c0dd8129073a08c416584711a6100962a986411c9e01ac8a5838901c605e4aba83d32dbe029c03e8fa9130600e40f680730252046c0ee81b48023000c008838902f2090cb6f853d065233dc02688711c4222244409141002a5a1c572907b16350056001824302f201ac7278b152d8a0aca008c00100062bec000853d009a221c440883f22825ab4008801515f1006e04882b2802b41ecb438ba68023028cb438c14801b028c6668c14800300b400080f1001a004400a82ed00360094015853d0b3a122c02685f50d8e) (q (ReplayFast.packedGroup 2 0x29c03e842f037e121400590511f1a07f40c6824d0022004c1e78f0b00422cd40038ece802740a47518e1d054e02246ac80808023410482883f3037e076c0ea81df1e1600847928ea3029a2f2c676400b80020ae405381bf001652046a0400f80020034001800526be002415c8023001e414c04381150872) (ReplayFast.packedGroup 1 0x20024053800500060ae4006800f0aa601f403d9053000e3e348259355189d001e00082b90aa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34350 : (runProg 6 (evenMask 217) (s34350,get4 s34350 0) p34350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h47 h48 h64 h78 h86 h90 h91 h96 h103 h106 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34350 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,Z7728,(R u1 Z5 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z4644,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1838 4),Z5524,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),(R Z6678 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3873,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1036 53),Z4973,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2053 u56 56),(R Z5730 u103 103),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2926 57),(R Z6989 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4180 u86 86) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1302,(R (R Z5112 u86 86) u124 124),Z1302,Z1302⟩,⟨Z2241,(R Z6042 u16 16),Z2241,Z2241⟩,⟨Z3199,(R Z7280 u47 47),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z633 78),Z4398,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1591 91),Z5277,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R (R Z7476 u16 16) u47 47),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R (R (R Z7767 u30 30) u47 47) u64 64),(R u65 Z25 65)⟩,⟨Z894,Z4704,Z894,Z894⟩,⟨(R u53 Z1891 53),(R Z5556 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2762 53),(R Z6787 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4051 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1132,(R Z5010 u103 103),Z1132,Z1132⟩,⟨(R u121 Z2128 121),Z5806,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),(R Z7034 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4220,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1381 91),(R Z5157 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2320,(R Z6158 u47 47),Z2320,Z2320⟩,⟨Z3247,(R (R Z7361 u30 30) u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z689 78),Z4490,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1663 1),(R Z5311 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6474,Z2610,Z2610⟩,⟨Z3501,(R (R Z7530 u30 30) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R (R Z7831 u47 47) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z952 91),(R Z4912 u86 86),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1946,(R Z5585 u124 124),Z1946,Z1946⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6862 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z302,Z4097,Z302,Z302⟩,⟨Z1163,(R Z5048 u124 124),Z1163,Z1163⟩,⟨(R u106 Z2182 106),Z5856,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3002 57),(R Z7133 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4252,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1413 32),(R Z5186 u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u48 Z2362 48),Z6262,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R Z7429 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z716,(R Z4530 u103 103),Z716,Z716⟩,⟨(R u106 Z1749 106),(R (R Z5360 u90 90) u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2663,(R Z6541 u30 30),Z2663,Z2663⟩,⟨Z3569,(R Z7643 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3833,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),Z4935,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R Z5695 u124 124),Z1984,Z1984⟩,⟨(R u120 Z2903 120),(R Z6937 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4126 u86 86) u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1196 32),(R (R Z5074 u86 86) u90 90),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7196 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4303 u90 90) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,Z5229,Z1498,Z1498⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z6338 u16 16) u47 47),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3384,(R (R (R Z7450 u16 16) u30 30) u47 47),Z3384,Z3384⟩⟩,⟨⟨Z740,Z4599,Z740,Z740⟩,⟨Z1805,(R Z5391 u90 90),Z1805,Z1805⟩,⟨(R u120 Z2704 120),Z6606,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3633,(R Z7688 u30 30),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7737 u30 30),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4676,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),Z5530,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6694,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z175,Z3877,Z175,Z175⟩,⟨(R u117 Z1062 117),Z4978,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,(R (R Z5744 u103 103) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z7005,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4186 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1312,(R Z5130 u86 86),Z1312,Z1312⟩,⟨(R u48 Z2259 48),Z6074,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3206,(R Z7289 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z639,(R Z4411 u124 124),Z639,Z639⟩,⟨Z1595,Z5283,Z1595,Z1595⟩,⟨Z2576,Z6426,Z2576,Z2576⟩,⟨Z3446,(R (R Z7483 u16 16) u47 47),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3745,(R (R Z7795 u47 47) u64 64),(R u65 Z29 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4722 u124 124),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u117 Z1914 117),Z5561,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6802,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4057 u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1143,(R Z5026 u124 124),Z1143,Z1143⟩,⟨(R u106 Z2167 106),(R Z5814 u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2947 57),(R Z7067 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4229,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1388 91),(R Z5164 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6182,Z2325,Z2325⟩,⟨Z3261,(R (R Z7401 u16 16) u30 30),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z693 78),(R Z4502 u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,(R Z5331 u90 90),Z1706,Z1706⟩,⟨Z2633,(R Z6492 u64 64),Z2633,Z2633⟩,⟨Z3527,Z7562,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R Z7840 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z961 91),(R (R Z4918 u86 86) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1957,(R (R Z5660 u103 103) u124 124),Z1957,Z1957⟩,⟨(R u117 Z2847 117),(R Z6886 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z307,Z4104,Z307,Z307⟩,⟨Z1174,(R Z5055 u124 124),Z1174,Z1174⟩,⟨(R u106 Z2186 106),(R Z5866 u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3036 121),(R Z7160 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4270 u90 90) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1469 u30 30),(R Z5194 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6298 u16 16),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3352,(R Z7435 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R (R Z727 u16 16) u47 47),(R (R Z4542 u103 103) u124 124),(R (R Z727 u16 16) u47 47),(R (R Z727 u16 16) u47 47)⟩,⟨Z1761,(R (R Z5365 u90 90) u103 103),Z1761,Z1761⟩,⟨Z2669,(R Z6549 u30 30),Z2669,Z2669⟩,⟨Z3593,(R Z7657 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3840,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R (R Z4941 u90 90) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1999 u47 47),Z5701,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u120 Z2907 120),(R Z6942 u16 16),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4136 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5080 u86 86) u90 90),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2223,(R Z5990 u30 30),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7200 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z599,(R Z4309 u90 90),Z599,Z599⟩,⟨Z1553,Z5234,Z1553,Z1553⟩,⟨(R (R Z2452 u103 103) u112 112),Z6354,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3390,(R Z7455 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z744,(R Z4611 u124 124),Z744,Z744⟩,⟨(R Z1816 u103 103),(R Z5396 u90 90),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2722 53),Z6622,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3641,(R Z7695 u30 30),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R (R Z7747 u30 30) u64 64),(R u1 Z16 1)⟩,⟨Z864,Z4688,Z864,Z864⟩,⟨(R u68 Z1862 68),(R Z5536 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3881,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1069 117),(R Z4999 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5790,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2934 121),(R Z7015 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4192 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1370 91),(R Z5136 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2272 106),(R Z6098 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3211,(R Z7300 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z680 78),Z4420,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1599,Z5290,Z1599,Z1599⟩,⟨Z2598,(R Z6446 u64 64),Z2598,Z2598⟩,⟨Z3488,(R Z7502 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7814 u64 64),(R u65 Z33 65)⟩,⟨Z930,(R Z4728 u124 124),Z930,Z930⟩,⟨Z1931,Z5572,Z1931,Z1931⟩,⟨Z2806,Z6833,Z2806,Z2806⟩⟩,⟨⟨(R Z254 u14 14),Z4068,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1153,Z5031,Z1153,Z1153⟩,⟨(R u106 Z2174 106),Z5826,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2953 57),(R Z7076 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z506,Z4234,Z506,Z506⟩,⟨(R u91 Z1392 91),(R Z5170 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2344,Z6202,Z2344,Z2344⟩,⟨Z3317,(R (R Z7410 u16 16) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z698 78),Z4509,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1735,(R (R Z5337 u90 90) u124 124),Z1735,Z1735⟩,⟨Z2639,Z6506,Z2639,Z2639⟩,⟨Z3536,(R Z7587 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3800,(R (R Z7847 u47 47) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),Z4923,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,Z5674,Z1968,Z1968⟩,⟨(R u120 Z2893 120),Z6913,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4112 u124 124),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1178,(R Z5061 u86 86),Z1178,Z1178⟩,⟨Z2198,(R Z5895 u16 16),Z2198,Z2198⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7173 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4282 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,(R Z5200 u90 90),Z1473,Z1473⟩,⟨(R u106 Z2391 106),(R (R Z6310 u16 16) u30 30),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3359,(R Z7439 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z732,(R Z4548 u103 103),Z732,Z732⟩,⟨Z1776,(R (R Z5371 u90 90) u103 103),Z1776,Z1776⟩,⟨Z2680,(R (R Z6557 u30 30) u47 47),Z2680,Z2680⟩,⟨Z3613,(R Z7672 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3859,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R Z4947 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R Z5717 u103 103),Z2030,Z2030⟩,⟨(R u120 Z2911 120),(R Z6958 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4154 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1245 57),(R (R Z5086 u86 86) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨Z3158,(R Z7248 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z620 u14 14),Z4375,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1561 32),Z5256,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),Z6370,(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64)⟩,⟨Z3417,(R (R Z7460 u16 16) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z750,Z4620,Z750,Z750⟩,⟨(R u4 Z1825 4),(R (R Z5409 u90 90) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z6642 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3649,Z7708,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R (R Z7758 u30 30) u64 64),(R u65 Z21 65)⟩,⟨Z882,Z4692,Z882,Z882⟩,⟨(R u53 Z1874 53),(R Z5541 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),(R Z6747 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1098 u30 30),(R Z5004 u103 103),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2121 121),Z5795,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),(R Z7028 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4210 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1375 91),(R (R Z5142 u86 86) u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2304,(R Z6130 u30 30),Z2304,Z2304⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4479,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5302,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2605,(R Z6454 u30 30),Z2605,Z2605⟩,⟨Z3495,Z7518,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3764,(R Z7826 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z942 u27 27),(R (R Z4905 u86 86) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1939,(R Z5578 u124 124),Z1939,Z1939⟩,⟨(R u53 Z2820 53),(R Z6842 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,(R Z4080 u103 103),Z281,Z281⟩,⟨Z1157,Z5042,Z1157,Z1157⟩,⟨(R u106 Z2178 106),Z5831,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7094 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4244 u124 124),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u32 Z1406 32),(R Z5181 u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2348,Z6226,Z2348,Z2348⟩,⟨Z3325,(R Z7423 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z702 78),(R Z4518 u103 103),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u106 Z1740 106),(R Z5354 u90 90),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2659,(R Z6530 u64 64),Z2659,Z2659⟩,⟨Z3563,(R Z7629 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3806,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z984 4),Z4929,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,Z5682,Z1973,Z1973⟩,⟨(R u120 Z2899 120),Z6928,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,⟨Z1182,(R Z5067 u86 86),Z1182,Z1182⟩,⟨(R Z2212 u47 47),Z5962,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7191 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4291 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1484,Z5223,Z1484,Z1484⟩,⟨Z2439,(R Z6322 u16 16),Z2439,Z2439⟩,⟨Z3376,(R (R Z7443 u16 16) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z736,Z4590,Z736,Z736⟩,⟨Z1787,(R Z5385 u90 90),Z1787,Z1787⟩,⟨(R Z2691 u56 56),(R (R Z6568 u30 30) u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3617,(R Z7681 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3863,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),Z4967,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u48 Z2035 48),(R Z5723 u103 103),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2918 57),(R Z6979 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4168 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5106 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨(R (R Z3181 u30 30) u64 64),Z7266,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4380 u103 103),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1568,(R Z5262 u103 103),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6386,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R Z7470 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z756,(R Z4638 u124 124),Z756,Z756⟩,⟨(R u4 Z1833 4),(R (R Z5416 u90 90) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z6654,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3680,Z7719,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R Z7734 u30 30),(R u1 Z8 1)⟩,⟨Z811,Z4646,Z811,Z811⟩,⟨(R u68 Z1848 68),Z5526,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3874,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),Z4974,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u120 Z2068 120),(R Z5738 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2927 57),(R Z6991 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4182 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1309 u30 30),(R Z5113 u86 86),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨Z3200,(R Z7282 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z634 78),Z4400,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1592 91),Z5279,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6406,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,(R (R Z7478 u16 16) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R (R Z7768 u30 30) u64 64),(R u65 Z26 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4706,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u117 Z1903 117),Z5557,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z6789 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4052 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,(R Z5011 u103 103),Z1134,Z1134⟩,⟨(R u106 Z2163 106),(R Z5808 u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2944 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4222,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1384 91),(R Z5159 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2321 u47 47),(R Z6166 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3258,Z7366,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z690 78),Z4492,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1689 65),Z5312,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6478,Z2611,Z2611⟩,⟨Z3503,(R Z7536 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3782,(R Z7834 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z954 91),(R Z4913 u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1948,Z5586,Z1948,Z1948⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6873 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z303,Z4098,Z303,Z303⟩,⟨Z1164,Z5049,Z1164,Z1164⟩,⟨(R u106 Z2183 106),(R Z5860 u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3010 57),(R (R Z7136 u30 30) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4258 u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z5190 u86 86) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2373 u14 14) u42 42),Z6266,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3339,(R Z7430 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z717,(R Z4532 u103 103),Z717,Z717⟩,⟨Z1750,(R Z5361 u90 90),Z1750,Z1750⟩,⟨Z2665,(R Z6542 u30 30),Z2665,Z2665⟩,⟨Z3570,(R Z7647 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3835,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z999 68),Z4936,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1990,Z5696,Z1990,Z1990⟩,⟨(R u120 Z2904 120),(R Z6939 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4127 u86 86) u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1205 u56 56),(R (R Z5076 u86 86) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7197 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4304 u90 90) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,Z5230,Z1499,Z1499⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6342 u16 16),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3385,(R (R Z7451 u16 16) u30 30),Z3385,Z3385⟩⟩,⟨⟨Z741,Z4600,Z741,Z741⟩,⟨(R Z1813 u103 103),(R Z5392 u90 90),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2705 120),Z6610,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3635,(R Z7690 u30 30),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,(R (R Z7740 u30 30) u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4682 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),Z5531,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z6700 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R Z4991 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2095 57),(R Z5745 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R Z7006 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4187 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),(R Z5132 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u48 Z2261 48),Z6086,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3207,(R (R Z7291 u47 47) u64 64),Z3207,Z3207⟩⟩,⟨⟨Z641,(R Z4412 u124 124),Z641,Z641⟩,⟨(R u91 Z1596 91),Z5284,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2581,Z6430,Z2581,Z2581⟩,⟨Z3460,(R (R Z7485 u16 16) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7799,(R u65 Z30 65)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4724 u124 124),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u117 Z1917 117),(R Z5563 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),(R Z6828 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4058 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1146,Z5027,Z1146,Z1146⟩,⟨(R u106 Z2169 106),(R Z5815 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2948 57),(R Z7071 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4230,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1389 91),(R Z5166 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2334,Z6186,Z2334,Z2334⟩,⟨Z3263,(R Z7404 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z694 78),(R Z4504 u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1712,(R Z5332 u90 90),Z1712,Z1712⟩,⟨Z2634,(R Z6493 u30 30),Z2634,Z2634⟩,⟨Z3528,(R Z7563 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R (R Z7841 u47 47) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,(R Z4919 u86 86),Z966,Z966⟩,⟨Z1961,(R Z5661 u103 103),Z1961,Z1961⟩,⟨(R u120 Z2890 120),(R Z6898 u47 47),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z315,(R Z4109 u124 124),Z315,Z315⟩,⟨Z1175,Z5056,Z1175,Z1175⟩,⟨(R u106 Z2187 106),(R Z5867 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3037 121),(R Z7166 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4272 u90 90) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1470 u30 30),(R Z5196 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,(R Z6302 u16 16),Z2382,Z2382⟩,⟨Z3353,(R Z7436 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R (R Z4543 u103 103) u124 124),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1765,(R (R Z5367 u90 90) u103 103),Z1765,Z1765⟩,⟨Z2670,(R Z6550 u30 30),Z2670,Z2670⟩,⟨Z3594,(R Z7659 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3841,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R Z4943 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2000,(R Z5705 u124 124),Z2000,Z2000⟩,⟨(R u120 Z2908 120),(R (R Z6943 u16 16) u47 47),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4142 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R (R Z5082 u86 86) u90 90),Z1235,Z1235⟩,⟨Z2224,Z5994,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7201 u16 16) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z615,(R Z4310 u90 90),Z615,Z615⟩,⟨(R u32 Z1555 32),Z5249,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 Z2465 48),Z6358,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3412,(R Z7456 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z746,(R Z4612 u124 124),Z746,Z746⟩,⟨(R Z1817 u103 103),(R (R Z5405 u90 90) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2724 53),(R Z6626 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,(R (R Z7696 u30 30) u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R (R Z7753 u30 30) u64 64),(R u1 Z17 1)⟩,⟨Z873,Z4689,Z873,Z873⟩,⟨(R u68 Z1863 68),(R Z5537 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R Z6710 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1070 u86 86),Z5000,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5791,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2936 121),(R Z7021 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4198,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1372 91),(R Z5137 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6100 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7302 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4470 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1603 u96 96),Z5291,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2599,(R Z6448 u64 64),Z2599,Z2599⟩,⟨Z3489,Z7503,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R Z7816 u47 47) u64 64),(R u65 Z34 65)⟩,⟨(R Z938 u27 27),Z4730,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1933,(R Z5574 u124 124),Z1933,Z1933⟩,⟨(R u53 Z2817 53),Z6835,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4074,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1154,(R Z5033 u124 124),Z1154,Z1154⟩,⟨(R u106 Z2175 106),Z5827,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2955 57),(R Z7078 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4236,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1393 91),(R Z5171 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z6206,Z2345,Z2345⟩,⟨Z3319,(R (R Z7413 u16 16) u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z699 78),Z4510,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1736 u42 42),(R Z5338 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z6510,Z2645,Z2645⟩,⟨Z3540,(R (R Z7596 u30 30) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R (R Z7850 u47 47) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),Z4925,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,(R Z5677 u124 124),Z1969,Z1969⟩,⟨(R u120 Z2895 120),(R Z6914 u47 47),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z330 u103 103),Z4114,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1179,(R (R Z5062 u86 86) u103 103),Z1179,Z1179⟩,⟨Z2204,(R Z5914 u30 30),Z2204,Z2204⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7184,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4284 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1475,(R (R Z5205 u90 90) u124 124),Z1475,Z1475⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z6312 u16 16) u30 30),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3372,(R Z7440 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z733,(R Z4550 u103 103),Z733,Z733⟩,⟨Z1777,(R (R Z5372 u90 90) u103 103),Z1777,Z1777⟩,⟨Z2681,(R Z6561 u30 30),Z2681,Z2681⟩,⟨Z3614,(R Z7675 u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3860,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R (R Z4949 u90 90) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2031,(R Z5719 u103 103),Z2031,Z2031⟩,⟨(R u57 Z2914 57),(R Z6970 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4156 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),(R (R Z5087 u86 86) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2234,Z6010,Z2234,Z2234⟩,⟨Z3175,(R Z7253 u30 30),Z3175,Z3175⟩⟩,⟨⟨(R Z621 u14 14),Z4376,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1562 32),Z5257,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),Z6374,(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64)⟩,⟨Z3418,(R Z7462 u16 16),Z3418,Z3418⟩⟩,⟨⟨Z752,Z4626,Z752,Z752⟩,⟨(R u4 Z1827 4),(R Z5410 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6646,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3651,Z7713,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R (R Z7762 u30 30) u64 64),(R u65 Z22 65)⟩,⟨Z885,(R Z4698 u124 124),Z885,Z885⟩,⟨(R u53 Z1879 53),Z5551,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R Z6763 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1100 u30 30),(R Z5006 u103 103),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2123 121),Z5802,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R Z7030 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R Z4211 u103 103),Z436,Z436⟩,⟨(R u91 Z1377 91),(R (R (R Z5145 u86 86) u103 103) u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2316 u47 47),Z6138,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3237 u47 47),Z7338,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z686 78),Z4480,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5305,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2607,Z6462,Z2607,Z2607⟩,⟨Z3496,(R Z7519 u47 47),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R Z7827 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z943 u27 27),(R Z4907 u86 86),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1942,Z5579,Z1942,Z1942⟩,⟨(R u53 Z2821 53),(R Z6844 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z290,Z4088,Z290,Z290⟩,⟨Z1158,(R Z5044 u124 124),Z1158,Z1158⟩,⟨(R u106 Z2179 106),(R Z5835 u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2999,(R Z7117 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z529 91),Z4246,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1407 32),(R Z5182 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u48 Z2350 48),(R Z6234 u16 16),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R (R Z7424 u16 16) u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z703 78),(R Z4520 u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u106 Z1743 106),(R Z5355 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,(R Z6533 u30 30),Z2660,Z2660⟩,⟨Z3564,(R (R Z7631 u47 47) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3808,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z986 4),Z4931,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,(R Z5684 u124 124),Z1974,Z1974⟩,⟨(R u120 Z2900 120),(R Z6933 u16 16),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4122 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1183,(R (R Z5070 u86 86) u124 124),Z1183,Z1183⟩,⟨Z2213,Z5966,Z2213,Z2213⟩,⟨(R Z3075 u64 64),(R (R Z7192 u16 16) u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4294 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,(R Z5224 u103 103),Z1495,Z1495⟩,⟨Z2440,(R Z6326 u16 16),Z2440,Z2440⟩,⟨Z3378,(R (R Z7444 u16 16) u30 30),Z3378,Z3378⟩⟩,⟨⟨Z737,Z4591,Z737,Z737⟩,⟨Z1788,(R (R Z5387 u90 90) u124 124),Z1788,Z1788⟩,⟨(R u120 Z2693 120),Z6570,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3619,(R Z7684 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3864,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1030 53),(R Z4968 u103 103),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u48 Z2039 48),(R Z5724 u103 103),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2920 57),(R Z6981 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R Z4170 u86 86),Z387,Z387⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5107 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2238,(R Z6026 u64 64),Z2238,Z2238⟩,⟨(R (R Z3182 u30 30) u64 64),Z7272,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4387,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1569,(R Z5263 u103 103),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6390 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,(R (R Z7471 u16 16) u47 47),Z3425,Z3425⟩⟩,⟨⟨Z757,(R Z4639 u124 124),Z757,Z757⟩,⟨(R u4 Z1834 4),(R Z5417 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z6658,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3682,(R Z7722 u64 64),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R Z7735 u30 30),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4648,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),Z5527,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),(R Z6685 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3875,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1041 53),(R Z4976 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u120 Z2072 120),(R (R Z5740 u103 103) u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2928 57),(R Z6992 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4184 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1310 u30 30),(R Z5114 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u48 Z2247 48),(R Z6061 u30 30),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3203,(R Z7286 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z635 78),Z4403,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1593,Z5280,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6409 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,(R (R Z7480 u16 16) u47 47),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7791 u47 47),(R u65 Z27 65)⟩,⟨(R Z913 u86 86),Z4708,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1905 117),Z5558,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z6792 u16 16) u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z225,Z4055,Z225,Z225⟩,⟨Z1135,Z5023,Z1135,Z1135⟩,⟨(R u106 Z2164 106),Z5809,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2945 121),(R Z7036 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4223,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1386 91),(R (R Z5162 u86 86) u124 124),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2322,(R Z6174 u16 16),Z2322,Z2322⟩,⟨Z3259,(R (R Z7396 u47 47) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z691 78),Z4494,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1698 65),(R Z5328 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6482 u47 47),Z2613,Z2613⟩,⟨Z3505,Z7540,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3783,(R Z7837 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,(R Z4915 u86 86),Z956,Z956⟩,⟨Z1949,(R Z5654 u103 103),Z1949,Z1949⟩,⟨(R u117 Z2843 117),(R Z6880 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z304,Z4099,Z304,Z304⟩,⟨Z1165,Z5050,Z1165,Z1165⟩,⟨(R u106 Z2184 106),(R Z5861 u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3011 57),(R Z7142 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z541,(R Z4260 u90 90),Z541,Z541⟩,⟨Z1447,(R (R Z5191 u86 86) u124 124),Z1447,Z1447⟩,⟨(R u106 Z2379 106),Z6286,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3341,(R (R Z7433 u16 16) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z719,(R Z4534 u103 103),Z719,Z719⟩,⟨(R u106 Z1752 106),(R Z5362 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2666,(R Z6545 u30 30),Z2666,Z2666⟩,⟨Z3589,(R (R Z7651 u30 30) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3837,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),(R Z4938 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1996,Z5697,Z1996,Z1996⟩,⟨(R u120 Z2905 120),(R Z6940 u16 16),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4128 u86 86) u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1215 120),(R (R (R Z5077 u86 86) u90 90) u103 103),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2221,Z5986,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7198 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4306 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1536 78),(R Z5232 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2450 u112 112),(R (R Z6346 u16 16) u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3386,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z742,Z4604,Z742,Z742⟩,⟨(R Z1814 u103 103),(R (R Z5394 u90 90) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2716 u124 124),Z6614,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3637,(R Z7691 u30 30),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R Z7742 u30 30),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4683 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R Z5533 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R Z6702 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3879,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),Z4993,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2100 57),(R (R Z5750 u103 103) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),(R Z7008 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4188 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1314 u30 30),(R Z5133 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2266 u42 42),(R Z6090 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3208,(R Z7294 u16 16),Z3208,Z3208⟩⟩,⟨⟨Z651,Z4415,Z651,Z651⟩,⟨(R u91 Z1597 91),Z5286,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,(R Z6438 u47 47),Z2582,Z2582⟩,⟨Z3462,(R (R (R Z7487 u16 16) u47 47) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7804,(R u65 Z31 65)⟩,⟨Z917,(R Z4726 u124 124),Z917,Z917⟩,⟨(R Z1919 u103 103),Z5564,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2785 117),(R Z6829 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z251,(R Z4059 u90 90),Z251,Z251⟩,⟨Z1150,Z5028,Z1150,Z1150⟩,⟨(R u106 Z2171 106),Z5816,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2950 57),(R (R Z7072 u16 16) u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z493,Z4231,Z493,Z493⟩,⟨(R u91 Z1390 91),(R Z5167 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,Z6190,Z2336,Z2336⟩,⟨(R u120 Z3292 120),(R Z7407 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u78 Z695 78),Z4506,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1724,(R Z5334 u90 90),Z1724,Z1724⟩,⟨Z2635,(R Z6494 u30 30),Z2635,Z2635⟩,⟨Z3530,(R Z7577 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,(R Z7842 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R Z4920 u86 86),Z970,Z970⟩,⟨Z1963,(R Z5662 u103 103),Z1963,Z1963⟩,⟨(R u120 Z2891 120),(R Z6900 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z321,(R Z4110 u124 124),Z321,Z321⟩,⟨Z1176,(R (R Z5057 u86 86) u90 90),Z1176,Z1176⟩,⟨(R u106 Z2188 106),Z5868,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7169 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4278 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1471 u30 30),(R (R Z5197 u90 90) u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u78 Z2383 78),(R Z6306 u16 16),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3355,(R Z7437 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R (R Z4544 u103 103) u124 124),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1771,(R (R Z5368 u90 90) u103 103),Z1771,Z1771⟩,⟨Z2674,(R Z6553 u30 30),Z2674,Z2674⟩,⟨Z3595,(R Z7666 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R Z4944 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2001 u47 47),(R Z5706 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2909 120),(R Z6944 u16 16),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4146 u86 86) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R Z5083 u86 86) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,Z5998,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z618,(R Z4311 u90 90),Z618,Z618⟩,⟨(R u32 Z1556 32),Z5250,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6361 u30 30),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3413,(R Z7457 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z747,Z4614,Z747,Z747⟩,⟨Z1818,(R Z5406 u90 90),Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z6630,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,(R Z7702 u47 47),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R Z7755 u30 30),(R u1 Z18 1)⟩,⟨Z875,Z4690,Z875,Z875⟩,⟨(R u68 Z1864 68),(R (R Z5539 u103 103) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),(R Z6712 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1082,Z5001,Z1082,Z1082⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5793 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2937 121),Z7023,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4200,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1373 91),(R (R Z5139 u86 86) u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2295,(R Z6110 u16 16),Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R (R Z7304 u16 16) u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4472 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1611 32),(R Z5300 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2601,Z6450,Z2601,Z2601⟩,⟨Z3491,(R Z7511 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7820 u47 47),Z35⟩,⟨Z940,Z4732,Z940,Z940⟩,⟨Z1935,Z5575,Z1935,Z1935⟩,⟨(R u53 Z2818 53),(R Z6839 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4076,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1155,Z5034,Z1155,Z1155⟩,⟨(R u106 Z2176 106),(R Z5829 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2977 121),(R (R Z7079 u16 16) u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z515,(R Z4242 u124 124),Z515,Z515⟩,⟨Z1394,(R Z5178 u86 86),Z1394,Z1394⟩,⟨Z2346,Z6210,Z2346,Z2346⟩,⟨Z3321,(R Z7416 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z700 78),Z4511,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1737 u42 42),(R Z5339 u90 90),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2649,(R Z6521 u47 47),Z2649,Z2649⟩,⟨Z3547,(R Z7602 u47 47),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R Z7851 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R Z4926 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,Z5678,Z1971,Z1971⟩,⟨(R u120 Z2896 120),(R Z6916 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z332 u103 103),Z4116,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1180,(R Z5064 u86 86),Z1180,Z1180⟩,⟨Z2209,Z5947,Z2209,Z2209⟩,⟨Z3072,(R Z7187 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z574 68),(R Z4289 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1476,(R Z5206 u90 90),Z1476,Z1476⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6314 u16 16),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3373,(R (R Z7441 u16 16) u47 47),Z3373,Z3373⟩⟩,⟨⟨Z734,(R Z4551 u103 103),Z734,Z734⟩,⟨Z1779,(R Z5382 u90 90),Z1779,Z1779⟩,⟨(R Z2689 u56 56),(R Z6562 u30 30),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3615,(R Z7677 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3861,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R Z4950 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u48 Z2032 48),(R Z5720 u103 103),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2916 57),Z6973,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4158 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),(R Z5103 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,Z6014,Z2235,Z2235⟩,⟨(R Z3179 u64 64),(R (R Z7256 u30 30) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4378 u103 103),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1563 32),(R Z5259 u103 103),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2507,Z6378,Z2507,Z2507⟩,⟨Z3420,(R Z7464 u16 16),Z3420,Z3420⟩⟩,⟨⟨Z753,Z4628,Z753,Z753⟩,⟨(R u4 Z1828 4),(R Z5411 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z6650 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3675,(R Z7715 u47 47),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R Z7763 u30 30) u47 47),(R u65 Z23 65)⟩,⟨Z887,(R Z4700 u124 124),Z887,Z887⟩,⟨(R u53 Z1885 53),Z5553,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R Z6782 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3930 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1101 u30 30),(R Z5007 u103 103),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2125 121),(R Z5804 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R Z7031 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,(R Z4212 u103 103),Z440,Z440⟩,⟨(R u91 Z1378 91),(R (R Z5146 u86 86) u103 103),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2318 u47 47),Z6142,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3243,(R Z7342 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z687 78),Z4482,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5306,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2608,Z6466,Z2608,Z2608⟩,⟨Z3498,(R Z7522 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R Z7829 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z948 91),(R Z4909 u86 86),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1944,Z5580,Z1944,Z1944⟩,⟨(R u53 Z2822 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z295,Z4090,Z295,Z295⟩,⟨Z1160,Z5045,Z1160,Z1160⟩,⟨(R u106 Z2180 106),(R Z5836 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3000 57),(R Z7127 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4248,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1410,(R (R Z5184 u86 86) u124 124),Z1410,Z1410⟩,⟨(R u48 Z2351 48),(R Z6253 u30 30),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R Z7425 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z704 78),(R Z4522 u103 103),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1744,(R Z5357 u90 90),Z1744,Z1744⟩,⟨Z2661,(R Z6537 u30 30),Z2661,Z2661⟩,⟨Z3566,Z7634,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),Z4932,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,Z5685,Z1975,Z1975⟩,⟨(R u120 Z2901 120),(R Z6935 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4124 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1184 32),(R Z5071 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2216,(R Z5970 u16 16),Z2216,Z2216⟩,⟨(R Z3077 u64 64),(R Z7193 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4296 u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1496,Z5226,Z1496,Z1496⟩,⟨Z2443,(R Z6330 u16 16),Z2443,Z2443⟩,⟨Z3380,(R (R Z7446 u16 16) u30 30),Z3380,Z3380⟩⟩,⟨⟨Z738,Z4592,Z738,Z738⟩,⟨Z1789,(R Z5388 u90 90),Z1789,Z1789⟩,⟨(R u120 Z2698 120),Z6578,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3620,(R (R Z7686 u47 47) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),Z4970,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u48 Z2041 48),(R Z5726 u103 103),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2921 57),(R Z6982 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4172 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5109 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨(R Z3183 u30 30),(R Z7275 u47 47),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z631 78),Z4388,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1573,(R (R Z5265 u103 103) u124 124),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6394,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,(R (R Z7473 u16 16) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z785 78),(R Z4640 u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1836 4),(R Z5521 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R Z6662 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3683,Z7725,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R Z7736 u30 30),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z4674,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z5529 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R Z6686 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3876,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1043 53),Z4977,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5742 u103 103),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2929 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4185 u86 86),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1311 u30 30),(R Z5129 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u48 Z2248 48),Z6070,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3205,(R Z7287 u47 47),Z3205,Z3205⟩⟩,⟨⟨Z637,(R Z4410 u124 124),Z637,Z637⟩,⟨Z1594,(R Z5282 u124 124),Z1594,Z1594⟩,⟨Z2560,Z6418,Z2560,Z2560⟩,⟨Z3445,(R (R Z7482 u16 16) u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7793 u64 64),(R u65 Z28 65)⟩,⟨(R Z914 u90 90),(R Z4721 u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u117 Z1907 117),Z5560,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6800,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z228,Z4056,Z228,Z228⟩,⟨Z1137,Z5024,Z1137,Z1137⟩,⟨(R u106 Z2166 106),Z5810,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2946,(R Z7052 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z470 106),Z4224,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1387 91),(R Z5163 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2323,Z6178,Z2323,Z2323⟩,⟨Z3260,(R Z7400 u16 16),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z692 78),Z4496,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1700 65),(R (R Z5329 u90 90) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6486,Z2623,Z2623⟩,⟨Z3506,(R Z7556 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3784,(R Z7839 u64 64),Z88⟩,⟨(R u91 Z958 91),(R Z4916 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1950,(R Z5655 u103 103),Z1950,Z1950⟩,⟨(R u117 Z2845 117),(R (R Z6882 u47 47) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z306,Z4100,Z306,Z306⟩,⟨Z1169,(R Z5054 u124 124),Z1169,Z1169⟩,⟨(R u106 Z2185 106),Z5862,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3013 57),(R Z7155 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z546,(R Z4268 u90 90),Z546,Z546⟩,⟨Z1461,(R Z5192 u86 86),Z1461,Z1461⟩,⟨(R u106 Z2380 106),(R Z6294 u16 16),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3351,(R (R Z7434 u16 16) u30 30),Z3351,Z3351⟩⟩,⟨⟨Z722,(R Z4536 u103 103),Z722,Z722⟩,⟨(R u106 Z1755 106),(R (R Z5364 u90 90) u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,(R Z6546 u30 30),Z2668,Z2668⟩,⟨Z3591,Z7655,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3839,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),(R Z4940 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1998 u47 47),Z5700,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2906 120),(R Z6941 u16 16),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4134 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1218 120),(R (R Z5079 u86 86) u90 90),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2222,(R Z5989 u30 30),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7199 u16 16) u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4308 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5233,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6350,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3388,(R Z7454 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z743,(R Z4610 u124 124),Z743,Z743⟩,⟨Z1815,(R Z5395 u90 90),Z1815,Z1815⟩,⟨(R u53 Z2721 53),(R Z6618 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3639,(R Z7693 u30 30),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R Z7744 u30 30),(R u1 Z15 1)⟩,⟨Z859,Z4686,Z859,Z859⟩,⟨(R u68 Z1860 68),(R Z5534 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z4994,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2102 57),(R (R Z5751 u103 103) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),Z7012,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4190 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1368 91),(R (R Z5135 u86 86) u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2270 106),Z6094,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3209,(R Z7298 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z679 78),Z4416,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1598 91),(R Z5289 u124 124),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,Z6442,Z2585,Z2585⟩,⟨Z3465,Z7501,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7807 u64 64),(R u65 Z32 65)⟩,⟨Z924,(R Z4727 u124 124),Z924,Z924⟩,⟨Z1924,Z5565,Z1924,Z1924⟩,⟨(R u117 Z2787 117),Z6831,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4060 u90 90),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1151,Z5030,Z1151,Z1151⟩,⟨(R u106 Z2173 106),(R Z5825 u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2951 57),(R Z7075 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z500,Z4232,Z500,Z500⟩,⟨(R u91 Z1391 91),(R (R Z5169 u86 86) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R Z6193 u30 30),Z2342,Z2342⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7408 u16 16) u47 47),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4508,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1734 u42 42),(R Z5335 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2637,Z6502,Z2637,Z2637⟩,⟨Z3531,Z7583,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,(R Z7845 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z4921 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1967,Z5672,Z1967,Z1967⟩,⟨(R u120 Z2892 120),(R Z6902 u16 16),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z328,(R Z4111 u124 124),Z328,Z328⟩,⟨Z1177,(R Z5059 u86 86),Z1177,Z1177⟩,⟨Z2189,(R Z5872 u124 124),Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R (R Z7171 u47 47) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4280 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1472 u30 30),(R Z5199 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u78 Z2384 78),(R (R Z6309 u16 16) u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3357,(R Z7438 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4546 u103 103),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1773,(R (R (R Z5370 u90 90) u103 103) u124 124),Z1773,Z1773⟩,⟨Z2675,(R Z6554 u30 30),Z2675,Z2675⟩,⟨Z3596,(R Z7670 u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3858,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),(R Z4946 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2003 u47 47),Z5707,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2910 120),(R (R Z6945 u16 16) u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4148 u86 86) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1244 57),(R (R (R Z5085 u86 86) u90 90) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7247 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z619,(R Z4312 u90 90),Z619,Z619⟩,⟨(R u32 Z1557 32),(R Z5255 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R Z6362 u30 30),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64)⟩,⟨Z3415,(R (R Z7458 u16 16) u47 47),Z3415,Z3415⟩⟩,⟨⟨Z749,Z4616,Z749,Z749⟩,⟨(R u4 Z1822 4),(R Z5407 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6638,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3647,Z7706,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R (R Z7756 u30 30) u47 47),(R u65 Z20 65)⟩,⟨Z879,Z4691,Z879,Z879⟩,⟨Z1871,(R Z5540 u103 103),Z1871,Z1871⟩,⟨Z2753,(R Z6730 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R Z5003 u103 103),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5794,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2938 121),(R Z7024 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4206,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1374 91),(R (R Z5140 u86 86) u103 103),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2302,(R Z6129 u30 30),Z2302,Z2302⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7305 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4478,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5301,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2602,(R Z6453 u30 30),Z2602,Z2602⟩,⟨Z3493,Z7517,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R Z7824 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z941 u27 27),(R Z4904 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1937,Z5576,Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z6840 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4078 u103 103),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1156,Z5035,Z1156,Z1156⟩,⟨(R u106 Z2177 106),Z5830,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7081 u16 16) u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4243 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1405 32),(R (R Z5180 u86 86) u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2347,(R Z6222 u47 47),Z2347,Z2347⟩,⟨Z3323,(R (R Z7420 u16 16) u47 47),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z701 78),Z4512,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1738 u42 42),(R (R Z5352 u90 90) u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2658,Z6526,Z2658,Z2658⟩,⟨Z3550,(R Z7620 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3805,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),Z4928,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1972,Z5679,Z1972,Z1972⟩,⟨(R u120 Z2898 120),(R Z6917 u16 16),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z333 u103 103),Z4118,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1181,(R Z5065 u86 86),Z1181,Z1181⟩,⟨(R Z2210 u47 47),Z5958,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3073 u64 64),(R Z7189 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4290 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1481,(R Z5207 u90 90),Z1481,Z1481⟩,⟨(R u78 Z2394 78),(R Z6318 u16 16),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3375,(R Z7442 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z735,(R Z4552 u103 103),Z735,Z735⟩,⟨Z1782,(R Z5384 u90 90),Z1782,Z1782⟩,⟨Z2690,(R (R Z6566 u30 30) u64 64),Z2690,Z2690⟩,⟨Z3616,(R Z7679 u47 47),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3862,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1023,(R Z4951 u90 90),Z1023,Z1023⟩,⟨Z2034,(R (R Z5722 u103 103) u124 124),Z2034,Z2034⟩,⟨(R u57 Z2917 57),Z6977,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4166 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5104 u86 86) u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2236,(R Z6018 u47 47),Z2236,Z2236⟩,⟨(R (R Z3180 u30 30) u64 64),Z7261,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4379 u103 103),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1567,(R Z5260 u103 103),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6382,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R Z7469 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z755,Z4632,Z755,Z755⟩,⟨(R u4 Z1831 4),(R (R Z5415 u90 90) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R Z6652 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3677,(R Z7717 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7765 u30 30) u64 64),(R u65 Z24 65)⟩,⟨Z888,Z4702,Z888,Z888⟩,⟨(R u53 Z1888 53),Z5554,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),(R (R Z6783 u16 16) u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4050 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,(R (R Z5009 u103 103) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z5805,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),(R Z7033 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4219,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1379 91),(R (R Z5147 u86 86) u103 103),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2319 u47 47),Z6146,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3245,(R Z7353 u30 30),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z688 78),Z4484,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1659,(R Z5310 u124 124),Z1659,Z1659⟩,⟨Z2609,Z6470,Z2609,Z2609⟩,⟨Z3500,(R Z7527 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R Z7830 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,(R (R Z4910 u86 86) u103 103),Z950,Z950⟩,⟨Z1945,(R Z5584 u124 124),Z1945,Z1945⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6857,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z301,Z4092,Z301,Z301⟩,⟨Z1161,Z5046,Z1161,Z1161⟩,⟨(R u106 Z2181 106),Z5837,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3001 57),(R Z7128 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z532,Z4250,Z532,Z532⟩,⟨(R u32 Z1412 32),(R Z5185 u86 86),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2356,(R Z6254 u30 30),Z2356,Z2356⟩,⟨Z3335,(R Z7428 u16 16),Z3335,Z3335⟩⟩,⟨⟨Z705,(R Z4524 u103 103),Z705,Z705⟩,⟨(R u106 Z1746 106),(R Z5358 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2662,(R Z6538 u30 30),Z2662,Z2662⟩,⟨Z3568,(R Z7642 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R Z4934 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z5686,Z1976,Z1976⟩,⟨(R u120 Z2902 120),(R (R Z6936 u16 16) u30 30),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4125 u86 86) u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1193 32),(R Z5072 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2217,Z5974,Z2217,Z2217⟩,⟨(R Z3078 u64 64),(R Z7195 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4302 u90 90) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,Z5227,Z1497,Z1497⟩,⟨Z2446,(R Z6334 u16 16),Z2446,Z2446⟩,⟨Z3382,(R (R Z7449 u16 16) u30 30),Z3382,Z3382⟩⟩,⟨⟨Z739,Z4598,Z739,Z739⟩,⟨Z1794,(R Z5389 u90 90),Z1794,Z1794⟩,⟨(R u120 Z2699 120),Z6602,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3632,(R Z7687 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3868,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1033 53),Z4971,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u48 Z2045 48),(R (R Z5729 u103 103) u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2922 57),Z6983,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4178 u86 86) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5110 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨Z3197,(R Z7277 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z632 78),Z4392,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1590 91),(R Z5266 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7475 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z786 78),Z4642,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1837 4),Z5523,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),Z6666,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3684,(R Z7727 u47 47),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34350 ok34350)
