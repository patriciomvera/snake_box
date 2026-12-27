import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s33996 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3277145) (lf 1153029267752779812) (lf 90119)) (node (lf 12550774955) (lf 927836087681400876) (lf 12550774955) (lf 12550774955)) (node (lf 6107553867) (lf 1026938369496318038) (lf 6107553867) (lf 6107553867)) (node (lf 7584210991) (lf 6936651389728249266190) (lf 7584210991) (lf 7584210991))) (node (node (lf 7379454317793767374980) (lf 11543085063) (lf 1153040264614051902) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 927840484519936052) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698586323) (lf 1022408384944848918) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 7969669061156398088212) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 131953878499386) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438467608) (lf 1022425978875985968) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544902529086) (lf 6936714444521079078934) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228046863) (lf 981901276059746388) (lf 4228046863) (lf 4228046863)) (node (lf 12819316910) (lf 138552827412566) (lf 12819316910) (lf 12819316910)) (node (lf 15503777959) (lf 5903624713299868942348) (lf 15503777959) (lf 15503777959)) (node (lf 3440941) (lf 140750239547418) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1153040263003439142) (lf 1335443)) (node (lf 97318390292645) (lf 102266258800686) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 1022395190134030348) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 140747018027022) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 1035922479140667399) (lf 9731940491) (lf 9731940491)) (node (lf 132503030833321) (lf 1080962874132398132) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486509076) (lf 103360737280026) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800663) (lf 7674584206371291693076) (lf 8523800663) (lf 8523800663))) (node (node (lf 83573018345606) (lf 14228185172) (lf 83573018345606) (lf 83573018345606)) (node (lf 1531963) (lf 8855392020763685584954) (lf 1531963) (lf 1531963)) (node (lf 14698569931) (lf 855787289937690684) (lf 14698569931) (lf 14698569931)) (node (lf 17249067249) (lf 999900282412793878) (lf 17249067249) (lf 17249067249))) (node (node (lf 88253503491431971867082756) (lf 1144031962157006934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 139653278580836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893027) (lf 122055186137100) (lf 893027) (lf 893027)) (node (lf 3522871) (lf 6494001599448057430048) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3441009) (lf 7305757431078695960632) (lf 581639)) (node (lf 8707655931444491223180) (lf 927837187193028654) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439662223) (lf 1022435872064864268) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248952497) (lf 7674638246268285353998) (lf 17248952497) (lf 17248952497))) (node (node (lf 1140973581) (lf 12080021509) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 15301640246) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 1022424878290599968) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105589) (lf 1153024868632461332) (lf 2105589) (lf 2105589))) (node (node (lf 10268893333) (lf 16107044869) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 13825065036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139652943757518) (lf 138003609010238) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326217) (lf 999917874599100438) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 1080989263820882020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 1135026961187029068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958115) (lf 7674638245168773726220) (lf 1958115) (lf 1958115)) (node (lf 3227973) (lf 1153024869437767712) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 999906882032795708) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 1135006070465806388) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298454544) (lf 1022405086275698708) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056437) (lf 1153030365788028942) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 1089590) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447603) (lf 1135024762163740726) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653068439) (lf 140752723410980) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 855766396733440022) (lf 2089211) (lf 2089211))) (node (node (lf 12684894349) (lf 9060483148) (lf 12684894349) (lf 12684894349)) (node (lf 139100905971885) (lf 131955220676686) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426148) (lf 140752723771472) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277079) (lf 882802288551657498) (lf 3277079) (lf 3277079))) (node (node (lf 12416524455) (lf 102266124582956) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 1026933971449806926) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 7969930265536739541004) (lf 7315693645) (lf 7315693645)) (node (lf 3457359) (lf 6789149506826970382372) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 999895885439959078) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 981879283209945132) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 1026940568519573594) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 7674521152677973508110) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 94567060308012) (lf 999913479639531588) (lf 9597722763)) (node (lf 62125695688745) (lf 1080962874132234292) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 1022424877619511318) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 792714901499101204) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981059645083369476) (lf 981886982274367546) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 981886979388571706) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 124809469362224) (lf 14564384921) (lf 14564384921)) (node (lf 141304358953183) (lf 7010510428015306260502) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1297089471455625232) (lf 1035944471454072916) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17047216302) (lf 126458467762266) (lf 17047216302) (lf 17047216302)) (node (lf 1892581) (lf 7231790286609372577804) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 122059749982234) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3457383) (lf 1153024870511509552) (lf 106501)) (node (lf 95119232770189) (lf 117659421818926) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920480632667160590) (lf 1022405085738827788) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510795824) (lf 7010483402019495477262) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171471) (lf 1144008871808172039) (lf 1171471) (lf 1171471)) (node (lf 8855234388183685070992) (lf 927843783054671926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564368581) (lf 124809065988122) (lf 14564368581) (lf 14564368581)) (node (lf 7986667575) (lf 7305703368091958116372) (lf 7986667575) (lf 7986667575))) (node (node (lf 117657878806662) (lf 14630469637) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 8412697184591615311930) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794261) (lf 891816086956720188) (lf 1794261) (lf 1794261)) (node (lf 3195139) (lf 7674701301061115166742) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 1080983766262743130) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111478853827) (lf 138554572243056) (lf 117111478853827) (lf 117111478853827)) (node (lf 1007727) (lf 7674566187574735667212) (lf 1007727) (lf 1007727)) (node (lf 3359035) (lf 1153012774809681952) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3391859) (lf 7674701319752812838968) (lf 1630343)) (node (lf 1433647) (lf 9371900848231422787630) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 140754333827084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974965) (lf 7010591488410552565774) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 98964972601396) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 17046683702) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 138003608764448) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007225) (lf 1153029266679037972) (lf 2007225) (lf 2007225))) (node (node (lf 10805780629) (lf 16912449541) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 786508) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556703776) (lf 1022431477776384068) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260685) (lf 828750296124751898) (lf 3260685) (lf 3260685))) (node (node (lf 1035920284480454790) (lf 1135033558861054054) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 139646433230924) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 7305739392490930634764) (lf 1859787) (lf 1859787)) (node (lf 3162439) (lf 7674728328156437577760) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384583) (lf 3359103) (lf 1153035866433257532) (lf 1384583)) (node (lf 131404458762415) (lf 9297996781644673400884) (lf 131404458762415) (lf 131404458762415)) (node (lf 131955422773448) (lf 1022418280415428628) (lf 131955422773448) (lf 131955422773448)) (node (lf 2056439) (lf 1153040261392826382) (lf 2056439) (lf 2056439))) (node (node (lf 7674638256168252850316) (lf 117656670355510) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 139646433230902) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 846767996055027750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065756268) (lf 122055857225750) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1548437) (lf 131950455947340) (lf 1548437) (lf 1548437)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 140752723837016) (lf 15906676901) (lf 15906676901)) (node (lf 3211553) (lf 140749299908634) (lf 3211553) (lf 3211553))) (node (node (lf 1384613) (lf 116559775957036) (lf 1384613) (lf 1384613)) (node (lf 14027399367) (lf 8412679184486756958292) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 140752387670028) (lf 7315497005) (lf 7315497005)) (node (lf 3244369) (lf 7010555471708161441828) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 7674674288259443916838) (lf 1597573)) (node (lf 1417261) (lf 1144008871808598060) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9372081016405773746266) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 792711602964217870) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 963864887317676076) (lf 1153035867104346182) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 8412670159695316156468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8043744303020015894674) (lf 1022435872735952918) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007253) (lf 140747420680212) (lf 2007253) (lf 2007253))) (node (node (lf 12147957909) (lf 622597) (lf 12147957909) (lf 12147957909)) (node (lf 31339772813353) (lf 1080966172667117626) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 846777891659677752) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 6789194535126662774806) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11208532131) (lf 1144030862511161428) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 15301640288) (lf 13624713411) (lf 13624713411)) (node (lf 1892521) (lf 5903633720499123699724) (lf 1892521) (lf 1892521)) (node (lf 3244337) (lf 6125057710773940551712) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3391851) (lf 7969885249331675054128) (lf 1155205)) (node (lf 130304812916909) (lf 126455514972206) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945543) (lf 1022418279878557708) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419363505) (lf 999887087736193038) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113811198713999) (lf 11678048302) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 1026922976333217846) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1022407286104293408) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 1153018271562596372) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 1089632) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 1026922976333529146) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245099727) (lf 1022435875286089788) (lf 122610245099727) (lf 122610245099727)) (node (lf 3514795) (lf 7969876227838769135638) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 125353251864672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 1080977167783411788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811051) (lf 7969732107153134878732) (lf 811051) (lf 811051)) (node (lf 3506491) (lf 7969786161343779700768) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335879) (lf 3539315) (lf 7969930289725995352120) (lf 335879)) (node (lf 34637904994319) (lf 9371972905825460846638) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 1022408384407977998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974947) (lf 999902480899211278) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 981883683739484212) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 954876376337989686) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 1022413883442593828) (lf 135804653084887) (lf 135804653084887)) (node (lf 1777849) (lf 1153035863748902932) (lf 1777849) (lf 1777849))) (node (node (lf 14563942553) (lf 17046683653) (lf 14563942553) (lf 14563942553)) (node (lf 1423205656064065580) (lf 16912449612) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 811075) (lf 1022435875957178438) (lf 811075) (lf 811075)) (node (lf 3424531) (lf 936836688792256538) (lf 3424531) (lf 3424531))) (node (node (lf 2751782949) (lf 1144052852743716988) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 1144040757645852748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 999902480764993548) (lf 1663147) (lf 1663147)) (node (lf 3342663) (lf 7969885240535582031904) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384581) (lf 3473791) (lf 7674728344649111994430) (lf 1384581)) (node (lf 105015105904783) (lf 117659824472116) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080978823360086160) (lf 1130511268542185492) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056419) (lf 6051207677487115059220) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 9060483126) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 12482871354) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1022425978204897318) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 6936696430122569564182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214813711) (lf 139647037456460) (lf 2214813711) (lf 2214813711)) (node (lf 4228341807) (lf 131955623329876) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 5460875833932270125068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 122058139172890) (lf 3195173) (lf 3195173))) (node (node (lf 1400875) (lf 125355869110316) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1080980466318442580) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 6493920524759159963662) (lf 16980484325) (lf 16980484325)) (node (lf 3490133) (lf 7674674287159932289060) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 999903582021468198) (lf 1597575)) (node (lf 33538393350157) (lf 8412526041208705155118) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386380) (lf 1144052852273938528) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 882783596853805070) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 94566926254124) (lf 999917878491414608) (lf 9887652990688889487364)) (node (lf 97318524526737) (lf 8855401024664405458996) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135043605) (lf 140754333909014) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 999887088138846228) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 13825515598) (lf 1237015) (lf 1237015)) (node (lf 1405154423310975000) (lf 8855364999165921312826) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12765696388194831515674) (lf 1022435875017654328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099733975230) (lf 999895884366217238) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013854883) (lf 1026938371845161046) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 17046683744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974473) (lf 999881590043754508) (lf 1974473) (lf 1974473)) (node (lf 3473717) (lf 7674584212968361459744) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3539307) (lf 1153035865627951152) (lf 1105927)) (node (lf 130303739076749) (lf 927837185985052718) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 1022424876948422668) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177905) (lf 7305658328797149446158) (lf 16175177905) (lf 16175177905))) (node (node (lf 7600842263877932630150) (lf 95666572099630) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3557187603) (lf 14227767350) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 846764697520144416) (lf 1761367) (lf 1761367)) (node (lf 17249001689) (lf 7969822183543728963604) (lf 17249001689) (lf 17249001689))) (node (node (lf 5972893717) (lf 15301927012) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 9298185936127558189114) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144036915530088654) (lf 936853182742134846) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3211529) (lf 999907978994302998) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 138546787385351) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1080981565829988428) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 6789194529629104635916) (lf 1941731) (lf 1941731)) (node (lf 3350935) (lf 7969822190140798730272) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598033) (lf 3219847) (lf 140752388030520) (lf 598033)) (node (lf 91277957943850287122137102) (lf 963869282075590708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192783) (lf 1022425976594284558) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 1153025967741452302) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 1026919680013271092) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 1144030862041055286) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 1022424878559035428) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040507) (lf 720658405899059222) (lf 1040507) (lf 1040507))) (node (node (lf 6107389979) (lf 116557292929100) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 119860592590926) (lf 12685107373) (lf 12685107373)) (node (lf 1859779) (lf 972891875365814352) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 122056796831770) (lf 3277077) (lf 3277077))) (node (node (lf 3825541157) (lf 810742496027377708) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 981897974907617358) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 1153025967607234572) (lf 8389533805) (lf 8389533805)) (node (lf 3490125) (lf 999913477223612448) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646737) (lf 810742499852582956) (lf 7969930293024530235454) (lf 1646737)) (node (lf 7010555477762724118670) (lf 126455917625396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 140752723279892) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 6936651393026784149524) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 138547525812278) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 119859250413626) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 1022418282294476848) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980484285) (lf 7674566193072293806102) (lf 16980484285) (lf 16980484285))) (node (node (lf 4228128783) (lf 1135020364855738446) (lf 4228128783) (lf 4228128783)) (node (lf 69823216672815) (lf 14362083414) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563297027211302) (lf 999877191997177868) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 882809985133166618) (lf 3162407) (lf 3162407))) (node (node (lf 3959775267) (lf 139649520484396) (lf 3959775267) (lf 3959775267)) (node (lf 1777865) (lf 981902372954128470) (lf 1777865) (lf 1777865)) (node (lf 1957999) (lf 675618011176157198) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 999902482375606308) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286727) (lf 3342681) (lf 1153035864822644772) (lf 286727)) (node (lf 11611234443) (lf 9298086849239174463532) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 1144031961552781398) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 7010438366023221690382) (lf 8523735143) (lf 8523735143))) (node (node (lf 1138699) (lf 11543830572) (lf 140752388079678) (lf 1138699)) (node (lf 8781505959233624260750) (lf 963869282075770932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916739) (lf 1022413882503069718) (lf 14295916739) (lf 14295916739)) (node (lf 8389566549) (lf 999881590580625428) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801122323) (lf 102263507484730) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424767508519) (lf 138550948364346) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691792317210304249880) (lf 1022431476434206768) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1720444884832141374) (lf 999889287296352278) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1288063580033433614) (lf 116554675683335) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 139650796044462) (lf 139652339056726) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 140750642249754) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3506533) (lf 140752387883046) (lf 1597587)) (node (lf 103915728511147) (lf 11677564974) (lf 103915728511147) (lf 103915728511147)) (node (lf 12322920481182758551622) (lf 1022398488668962828) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1657386792662171728) (lf 6493974567954688507918) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11610988683) (lf 1135001673023848492) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833297) (lf 1144013269855109172) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564368595) (lf 124807186710554) (lf 14564368595) (lf 14564368595)) (node (lf 8523800631) (lf 7010510426915794632724) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 14362001413) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 9298113878533520130106) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066955) (lf 1022421581634715708) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249050865) (lf 1153022669743390742) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274414891845003001860) (lf 119855827910746) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 131956831289446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 140746883809292) (lf 893003) (lf 893003)) (node (lf 3227961) (lf 6789149504627947126816) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1171591) (lf 3457393) (lf 7674692312553558081592) (lf 1171591)) (node (lf 8707709976289488486540) (lf 8486430111093989425198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 124809469067276) (lf 131405532684431) (lf 131405532684431)) (node (lf 16174948529) (lf 999895883829346318) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731791) (lf 12080685108) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 15435874358) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788950) (lf 1022425977802244128) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17248985305) (lf 7674701299961603538964) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805780631) (lf 16107217008) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 14227767372) (lf 1548349) (lf 1548349)) (node (lf 1144036915530088654) (lf 140752723623998) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178765) (lf 1153040261929697302) (lf 3178765) (lf 3178765))) (node (node (lf 127005338427555) (lf 1135032459483644004) (lf 127005338427555) (lf 127005338427555)) (node (lf 113812943986883) (lf 1144034160575987788) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056431) (lf 7969786150348663422988) (lf 2056431) (lf 2056431)) (node (lf 3260741) (lf 7674701306558673305632) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1106053) (lf 3473789) (lf 1153029269363392572) (lf 1106053)) (node (lf 97318524477583) (lf 102266661453876) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 1022407285298987028) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007267) (lf 999913476015652878) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 1105974) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 1026940568519524406) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 140754334023716) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056411) (lf 882787994900316182) (lf 2056411) (lf 2056411))) (node (node (lf 1319053) (lf 125353251864652) (lf 1319053) (lf 1319053)) (node (lf 16980091061) (lf 138552290541646) (lf 16980091061) (lf 16980091061)) (node (lf 13134568224772871192612) (lf 140754334384208) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162395) (lf 936845484885409818) (lf 3162395) (lf 3162395))) (node (node (lf 1384615) (lf 9297996777246626889772) (lf 1384615) (lf 1384615)) (node (lf 5973286981) (lf 1144027563506270286) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 999913475881435148) (lf 7315693613) (lf 7315693613)) (node (lf 3490127) (lf 7010510435711887654948) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1153018272770555942) (lf 1138821)) (node (lf 12550758563) (lf 8855419034664868462636) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 1144034160576036954) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 999881590177972238) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476770955) (lf 954857687928700972) (lf 1153035866970128452) (lf 11476770955)) (node (lf 62125695688721) (lf 927840485727911988) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 1022425977131155478) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 828743699054936084) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981059645284720644) (lf 1026922978548154426) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407757334) (lf 102261024456762) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 138003608895536) (lf 14564368585) (lf 14564368585)) (node (lf 141304358953151) (lf 7305658333195195957270) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805772432) (lf 1035944471588290644) (lf 10805772432) (lf 10805772432)) (node (lf 1597507) (lf 131956025983066) (lf 1597507) (lf 1597507)) (node (lf 1974503) (lf 7674512144379207122956) (lf 1974503) (lf 1974503)) (node (lf 3506479) (lf 140751447654426) (lf 3506479) (lf 3506479)))) (node (node (node (lf 172037) (lf 3506535) (lf 7674701315354766327856) (lf 172037)) (node (lf 103915728511141) (lf 119858445107246) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300615) (lf 1022407284762116108) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657386792527724592) (lf 7231844330904412749838) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 5301985295) (lf 95666571755566) (lf 5301985295) (lf 5301985295)) (node (lf 1080961229026328720) (lf 954865381221548086) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16443449557) (lf 16846143514) (lf 16443449557) (lf 16443449557)) (node (lf 2089207) (lf 7674638249566820237332) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 14630821978) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 8855419042361449857082) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2072795) (lf 936852083230507068) (lf 2072795) (lf 2072795)) (node (lf 3227907) (lf 999903580947726358) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 1135026961791287386) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182403) (lf 139654083887216) (lf 125908377182403) (lf 125908377182403)) (node (lf 909387) (lf 999887087601975308) (lf 909387) (lf 909387)) (node (lf 3391803) (lf 7010555469509138186272) (lf 3391803) (lf 3391803)))) (node (node (node (lf 57349) (lf 3424627) (lf 1153025970560024632) (lf 57349)) (node (lf 26941189349391) (lf 1035923578652721198) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 1022399588314824718) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958563) (lf 7674674275065304383502) (lf 958563) (lf 958563))) (node (node (lf 3288473613) (lf 98965106819124) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 117653516156982) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 140752723378208) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105561) (lf 999907978860085268) (lf 2105561) (lf 2105561))) (node (node (lf 12416393365) (lf 16912523388) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810925) (lf 15301640268) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 1022435875822960708) (lf 1859683) (lf 1859683)) (node (lf 3293453) (lf 846764694902669338) (lf 3293453) (lf 3293453))) (node (node (lf 1035923583082487942) (lf 1135033558995271782) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 1035953265466703948) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 7674674273965792755724) (lf 1859755) (lf 1859755)) (node (lf 3211591) (lf 7969876233336327274528) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646727) (lf 3383707) (lf 999917877149237308) (lf 1646727)) (node (lf 131403519221903) (lf 12080218164) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912791167120) (lf 846758100450377748) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023651) (lf 140752387686414) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 119855693643830) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1144039658134208566) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1022420480646676518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 140747554897942) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1548429) (lf 138547391594572) (lf 1548429) (lf 1548429)) (node (lf 34638576148527) (lf 14227865684) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443547845) (lf 140754334449752) (lf 16443547845) (lf 16443547845)) (node (lf 3244321) (lf 846777889042399258) (lf 3244321) (lf 3244321))) (node (node (lf 12416589993) (lf 117659287601196) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 9371909876321398472788) (lf 14564270279) (lf 14564270279)) (node (lf 16175177957) (lf 5534689832924518449166) (lf 16175177957) (lf 16175177957)) (node (lf 3375445) (lf 7674638258362913259556) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1153022670817132582) (lf 1138823)) (node (lf 26941055131661) (lf 9298194935630231552044) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 1080989262411497568) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 828740400520052750) (lf 16175194287) (lf 16175194287))) (node (node (lf 909820592747806859) (lf 981879285692973100) (lf 999917877820325958) (lf 909820592747806859)) (node (lf 11216124826914795094032) (lf 8855392017465150701620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1744981) (lf 124809469149206) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 6493974571253223391252) (lf 2007221) (lf 2007221))) (node (node (lf 14295441557) (lf 1089612) (lf 14295441557) (lf 14295441557)) (node (lf 31339772813337) (lf 1135009369000869946) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558312547387064394) (lf 1022420481854636088) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 140204310257855) (lf 7010555464011580047382) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11476967587) (lf 1144030862645379156) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 15435874400) (lf 14161584323) (lf 14161584323)) (node (lf 1974501) (lf 6493929530858903093260) (lf 1974501) (lf 1974501)) (node (lf 3260721) (lf 6493992592248802672672) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1220741) (lf 3441003) (lf 999907980739133488) (lf 1220741)) (node (lf 130304007577741) (lf 131953073193006) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 846753702403866636) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 1153009475066789902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113811198697611) (lf 95666437718062) (lf 113811198697611) (lf 113811198697611)) (node (lf 3691421747) (lf 1135009369000722486) (lf 3691421747) (lf 3691421747)) (node (lf 16443416773) (lf 1022408385615937568) (lf 16443416773) (lf 16443416773)) (node (lf 17114783959) (lf 6936804515414115024916) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 1106016) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559979) (lf 1080966172667281466) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699612375) (lf 122058407960636) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 999906879482658838) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 125351037239303) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 1144027563506122828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 614443) (lf 999889286625263628) (lf 614443) (lf 614443)) (node (lf 3522875) (lf 999895885037305888) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598023) (lf 3252619) (lf 999913478834225208) (lf 598023)) (node (lf 34637770711055) (lf 12080037940) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 1022413881966198798) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1153024868229808142) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 981883683873701940) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 1144027563506122806) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 1022418281489170468) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153056760913395896) (lf 999917874464882708) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14564139161) (lf 17046741118) (lf 14564139161) (lf 14564139161)) (node (lf 103916399665325) (lf 17046683724) (lf 103916399665325) (lf 103916399665325)) (node (lf 811043) (lf 124809469542470) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 122056528363546) (lf 3178773) (lf 3178773))) (node (node (lf 3288670247) (lf 1144052852877934716) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 1135039055815114828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 1153024868095590412) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375437) (lf 999907979665391648) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646725) (lf 3506559) (lf 999906882167013438) (lf 1646725)) (node (lf 105015105872015) (lf 119858847760436) (lf 105015105872015) (lf 105015105872015)) (node (lf 131955422724240) (lf 1022431474555158548) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056403) (lf 6124994653782087483412) (lf 2056403) (lf 2056403))) (node (node (lf 82814444134824463330082835) (lf 125353251864630) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 6936804533563976614036) (lf 113262180548666) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1022431475763118118) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585663037500) (lf 7010483406417541988374) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 4228128795) (lf 963883579015348302) (lf 4228128795) (lf 4228128795)) (node (lf 69823216705583) (lf 138552693194836) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 5903597691702104670220) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 140749836845082) (lf 3227941) (lf 3227941))) (node (node (lf 3154485291) (lf 126455380754476) (lf 3154485291) (lf 3154485291)) (node (lf 1646789) (lf 1144030862041153620) (lf 1646789) (lf 1646789)) (node (lf 15906676909) (lf 7010429358823966933006) (lf 15906676909) (lf 15906676909)) (node (lf 3408215) (lf 7969822192339821985828) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3375461) (lf 1153025969352065062) (lf 1204363)) (node (lf 33538124849165) (lf 8855247898978539700270) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 9298194966416557129828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 936826793187557390) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797105876965343236) (lf 94564442800135) (lf 1153040265822011472) (lf 9887797105876965343236)) (node (lf 132503030849709) (lf 981883681256456244) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486623812) (lf 124805307432986) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443547829) (lf 1153009475469443092) (lf 16443547829) (lf 16443547829))) (node (node (lf 3691175955) (lf 13825531982) (lf 3691175955) (lf 3691175955)) (node (lf 12416622761) (lf 9298086856935755857978) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388194831515674) (lf 138003608961080) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9408965512754617893054) (lf 1153018271696814102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8338730055520019054755) (lf 1080981567239487574) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 126459138850916) (lf 1613893) (lf 1613893)) (node (lf 1974441) (lf 1153003977374351372) (lf 1974441) (lf 1974441)) (node (lf 3408183) (lf 7969732118148251156512) (lf 3408183) (lf 3408183)))) (node (node (node (lf 122887) (lf 3285391) (lf 999917876343930928) (lf 122887)) (node (lf 130304812884109) (lf 95663954690094) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439695047) (lf 1130511268005314572) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303419347121) (lf 7674593210272011567118) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 927837190414786694) (lf 1026916381612605486) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3959873587) (lf 14362001462) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 1022420480244023328) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249001657) (lf 1153022669609173012) (lf 17249001657) (lf 17249001657))) (node (node (lf 3825475609) (lf 15435874309) (lf 3825475609) (lf 3825475609)) (node (lf 1126004373065261234) (lf 9371972912422530613306) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610177982670) (lf 1022431477373730878) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227913) (lf 1153030366324899862) (lf 3227913) (lf 3227913))) (node (node (lf 56628540203047) (lf 138547525812320) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1144031961552699468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 7010555458514021908492) (lf 2056429) (lf 2056429)) (node (lf 3547567) (lf 999900283083882528) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335897) (lf 3375485) (lf 7231979464182001549372) (lf 335897)) (node (lf 91277957943849737030778894) (lf 98962489393204) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843418185) (lf 1022431474152505358) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 999906878945787918) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 1026919680147488820) (lf 14026940559) (lf 14026940559)) (node (lf 93089501971846011145191444) (lf 981902372551442486) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 1130511269615927332) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 792716001010728982) (lf 1007707) (lf 1007707))) (node (node (lf 10404369013426299748362) (lf 117656670355532) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139100906021037) (lf 13825212494) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 1022435876628267088) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 140748494503962) (lf 3293461) (lf 3293461))) (node (node (lf 3825606697) (lf 7822230229749414133804) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 8855419053356566134862) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 1153029266142167052) (lf 7584194637) (lf 7584194637)) (node (lf 3359055) (lf 1153035864554209312) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384601) (lf 810742494416699399) (lf 999913479236878398) (lf 1384601)) (node (lf 8781505959783715651750) (lf 131953475846196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933395) (lf 140754333892628) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 7010438369321756573716) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 139646903238710) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 12483035194) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 846773493613166640) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345131196) (lf 7969714098252183502870) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1812127759) (lf 1144027564110495822) (lf 1812127759) (lf 1812127759)) (node (lf 8523341879) (lf 125358687682646) (lf 8523341879) (lf 8523341879)) (node (lf 16040911047) (lf 1152999579327774732) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 936853181466918938) (lf 3211559) (lf 3211559))) (node (node (lf 3959775243) (lf 94564443062316) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 8412697199984778100822) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 5903633721598635327502) (lf 7584211047) (lf 7584211047)) (node (lf 3539287) (lf 1153024869706203172) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 1153040262869221412) (lf 548871)) (node (lf 11745452195) (lf 7896161321232462676012) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 9298185951520720978006) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 7231799294908138962958) (lf 7449927759) (lf 7449927759))) (node (node (lf 1006739467) (lf 94566926090284) (lf 999907982081310788) (lf 1006739467)) (node (lf 1450033) (lf 98962489573428) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 846759199962005526) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 1153003977911222292) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 954865384510095418) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 139650460008506) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 936845487771353136) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884832075838) (lf 1153011674626949142) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1318945) (lf 116557293027412) (lf 1318945) (lf 1318945)) (node (lf 17047216314) (lf 14630518874) (lf 17047216314) (lf 17047216314)) (node (lf 9076870067985174806694) (lf 6493920523659648335884) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359023) (lf 140750776483866) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597603) (lf 3408231) (lf 1153022671488221232) (lf 1597603)) (node (lf 97318390292621) (lf 113261375242286) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551566) (lf 1022399588180606988) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1657386792662171696) (lf 6789122473134578204686) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11611021453) (lf 1135001673158066220) (lf 11611021453) (lf 11611021453)) (node (lf 797232803100295312) (lf 8855464075059188760628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916741) (lf 124807723647002) (lf 14295916741) (lf 14295916741)) (node (lf 7986798679) (lf 7674593213570546450452) (lf 7986798679) (lf 7986798679))) (node (node (lf 963853893275631750) (lf 14362386518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064422427) (lf 9371900854828492554298) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126021967331868874) (lf 882808887701962812) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304291885296) (lf 999902481436082198) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 99517413499043) (lf 1026940570734198874) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115941660810297348) (lf 138553901154406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 6493974566855176880140) (lf 892971) (lf 892971)) (node (lf 3277113) (lf 7674593220167616217120) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3482023) (lf 1153024871048380472) (lf 1237127)) (node (lf 8707709974640019669132) (lf 9298086850338686091310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606491791) (lf 138003608600588) (lf 131406606491791) (lf 131406606491791)) (node (lf 141303419117745) (lf 1153018271159943182) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473615) (lf 12080021511) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 16107044918) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713690646) (lf 1022431475360464928) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17248985273) (lf 999903580813508628) (lf 17248985273) (lf 17248985273))) (node (node (lf 12416393367) (lf 16107044871) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 14362001484) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 140754334236734) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 140752387751958) (lf 3195149) (lf 3195149))) (node (node (lf 783718705347707014) (lf 1080990363332509798) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393167559) (lf 125351037239372) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958091) (lf 999895883695128588) (lf 1958091) (lf 1958091)) (node (lf 3293509) (lf 999903581618815008) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1187975) (lf 3506557) (lf 1153030368875036732) (lf 1187975)) (node (lf 131403519221927) (lf 837768493180338228) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595529) (lf 1022408384810631188) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007251) (lf 1153035863346249742) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 8926101558) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 1080983764853276726) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 1022413883576811558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056379) (lf 936831191234068502) (lf 2056379) (lf 2056379))) (node (node (lf 1548449) (lf 125353386082380) (lf 1548449) (lf 1548449)) (node (lf 16980091053) (lf 139651802185806) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076771388835266596) (lf 124809469689944) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 972874282441244698) (lf 3490079) (lf 3490079))) (node (node (lf 11879653541) (lf 11543347244) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 9371972923417646891086) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 1153035863212032012) (lf 8389501005) (lf 8389501005)) (node (lf 3539279) (lf 1153012775078117412) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 7010591501604692099110) (lf 1204357)) (node (lf 12550758539) (lf 9298140892434703007788) (lf 12550758539) (lf 12550758539)) (node (lf 981897982089117834) (lf 9298185953719744233562) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 1153003977508569102) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 954857688062918700) (lf 999917877686108228) (lf 13624254603)) (node (lf 62125695672361) (lf 8855364995867386429492) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 1022431474689376278) (lf 14698569923) (lf 14698569923)) (node (lf 2072821) (lf 936830091722440724) (lf 2072821) (lf 2072821))) (node (node (lf 12147925139) (lf 1026922978682372154) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 1026922976333365306) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368537) (lf 140752723509296) (lf 14564368537) (lf 14564368537)) (node (lf 141304358887647) (lf 999890386807996438) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1335331) (lf 1080980467727859796) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 138553095848026) (lf 4765294659) (lf 4765294659)) (node (lf 16175128745) (lf 7969660049559096819724) (lf 16175128745) (lf 16175128745)) (node (lf 3522863) (lf 140751984590874) (lf 3522863) (lf 3522863)))) (node (node (node (lf 303109) (lf 3539303) (lf 1153025970023153712) (lf 303109)) (node (lf 97318390243469) (lf 11677728814) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945547) (lf 1022408384273760268) (lf 122609573945547) (lf 122609573945547)) (node (lf 17248952559) (lf 7674566188674247294990) (lf 17248952559) (lf 17248952559))) (node (node (lf 81605370723237347941498886) (lf 837765197128482862) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961229026295952) (lf 981886979388424246) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564368533) (lf 17181728794) (lf 14564368533) (lf 14564368533)) (node (lf 2023655) (lf 7969786154746709934100) (lf 2023655) (lf 2023655))) (node (node (lf 1677910037) (lf 14630838362) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 9298140900131284402234) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2072789) (lf 1022431477239513148) (lf 2072789) (lf 2072789)) (node (lf 3293443) (lf 1153025968278323222) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 1135026961925505114) (lf 125906229502117) (lf 125906229502117)) (node (lf 954873085387358340) (lf 139654889193596) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909355) (lf 1153009474932572172) (lf 909355) (lf 909355)) (node (lf 3440955) (lf 7231916398394055458848) (lf 3440955) (lf 3440955)))) (node (node (node (lf 139271) (lf 3473779) (lf 7674737348549831868472) (lf 139271)) (node (lf 34637904994343) (lf 1080959575597514798) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 124804099424270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958547) (lf 999900281875922958) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 954862085975212084) (lf 5435957261) (lf 5435957261)) (node (lf 33538661834789) (lf 125351037075510) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748119) (lf 140754333990944) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105529) (lf 1153030366190682132) (lf 2105529) (lf 2105529))) (node (node (lf 14563877013) (lf 16912449543) (lf 14563877013) (lf 14563877013)) (node (lf 1423171021246464044) (lf 15435874380) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 827491) (lf 140752723673156) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 855771894291628058) (lf 3326221) (lf 3326221))) (node (node (lf 1035923583015338118) (lf 1135039056419192944) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 1135032458745249868) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056395) (lf 1153022669072302092) (lf 2056395) (lf 2056395)) (node (lf 3227975) (lf 1153029267484344352) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187973) (lf 3408255) (lf 1153040264479834172) (lf 1187973)) (node (lf 105015105904807) (lf 113261777895476) (lf 105015105904807) (lf 105015105904807)) (node (lf 1080978823360086160) (lf 1022420479438716948) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023635) (lf 675621309711040532) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 119855827861558) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1135033558256894006) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1022421580158320678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065756220) (lf 6493974572352735019030) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 103364831641740) (lf 138547525812300) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228341815) (lf 125358553464916) (lf 4228341815) (lf 4228341815)) (node (lf 16443547813) (lf 17181728990) (lf 16443547813) (lf 16443547813)) (node (lf 3277089) (lf 891813885987192858) (lf 3277089) (lf 3277089))) (node (node (lf 1450153) (lf 119858310889516) (lf 1450153) (lf 1450153)) (node (lf 1646791) (lf 8855419056655101018196) (lf 1646791) (lf 1646791)) (node (lf 16980517101) (lf 666610811921399822) (lf 16980517101) (lf 16980517101)) (node (lf 3424597) (lf 999895885305741348) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1153024869840420902) (lf 1204359)) (node (lf 33538393350181) (lf 98967723868206) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 1144039658134208608) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718439) (lf 846754799297970190) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 981879282806915079) (lf 1153040265150922822) (lf 1155085)) (node (lf 11216124826914660876304) (lf 8043744285419708792884) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 46734814781461) (lf 138003608682518) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 6789122476433113088020) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295670933) (lf 1105996) (lf 14295670933) (lf 14295670933)) (node (lf 11511025036863824265240) (lf 1144016568389828666) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1558312547387064346) (lf 1022424879901212728) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 9445881521099734106334) (lf 7674638250666331865110) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013838499) (lf 981902375571374166) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 16107044960) (lf 13624729795) (lf 13624729795)) (node (lf 1876169) (lf 7674521151578461880332) (lf 1876169) (lf 1876169)) (node (lf 3309873) (lf 6936714450018637217824) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3457387) (lf 1153030368069730352) (lf 1351813)) (node (lf 103915460010125) (lf 138550143057966) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 1022420478901846028) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248952557) (lf 1153011674090078222) (lf 17248952557) (lf 17248952557))) (node (node (lf 783705509597364358) (lf 954858787440328750) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 622646) (lf 3959857203) (lf 3959857203)) (node (lf 14295802005) (lf 1022413883174158368) (lf 14295802005) (lf 14295802005)) (node (lf 16577781975) (lf 7010591491709087449108) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 15301640197) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648939) (lf 1135009369001033786) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699612367) (lf 140750105632828) (lf 140202699612367) (lf 140202699612367)) (node (lf 3383707) (lf 1153029266813255702) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 125353386082400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276696404100) (lf 1026938369496236108) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 109412288176133264657432618) (lf 1153011673955860492) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244349) (lf 1153018272367902752) (lf 3244349) (lf 3244349)))) (node (node (node (lf 204817) (lf 3449251) (lf 1153035866164822072) (lf 204817)) (node (lf 91277957943850287122169894) (lf 98961147215924) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 846754801915494414) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 7674701296663068655630) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 98962489376775) (lf 9731956877) (lf 9731956877)) (node (lf 64325524332597) (lf 963886874261880886) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441649815) (lf 846766896543399972) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 1153040261795479572) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576596) (lf 17046757502) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 116562057658446) (lf 12685107381) (lf 12685107381)) (node (lf 1876195) (lf 138003609075782) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 140748226035738) (lf 3195157) (lf 3195157))) (node (node (lf 3825541159) (lf 95669054717996) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 1144046255204073548) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 7674701295563557027852) (lf 1941613) (lf 1941613)) (node (lf 3440973) (lf 1153030366995988512) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253521) (lf 3539327) (lf 1153029269497610302) (lf 1253521)) (node (lf 131403384938639) (lf 12080382004) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1022435872601735188) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 6493929535256949604372) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 131950321729590) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 116560715481146) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 140752723427366) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050813) (lf 7231844335302459260950) (lf 17249050813) (lf 17249050813))) (node (node (lf 2214780943) (lf 113258758144078) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 139652204838996) (lf 8523341883) (lf 8523341883)) (node (lf 13208400242012121219142) (lf 6493893502061884063756) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260709) (lf 122058407641114) (lf 3260709) (lf 3260709))) (node (node (lf 3959791659) (lf 131952938975276) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 9371972926716181774420) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 999880490666328078) (lf 16980484269) (lf 16980484269)) (node (lf 3424599) (lf 7010609514903689986084) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3391845) (lf 1153030367398641702) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 11677384750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531337228) (lf 9371981942711529554020) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718383) (lf 972855590743392270) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017446539126980612) (lf 1026915281966759980) (lf 140752388227152) (lf 81000834017446539126980612)) (node (lf 132503030849705) (lf 1026919677798645812) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544182333624451366932) (lf 124805710135322) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443416757) (lf 6789140490831622602772) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838921751) (lf 14227767301) (lf 5838921751) (lf 5838921751)) (node (lf 12416622745) (lf 7896161328929044070458) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 140752723574840) (lf 14967070931) (lf 14967070931)) (node (lf 17249067261) (lf 6936804516513626652694) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351717) (lf 1135024762768031830) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 131956697071716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080990369708572840) (lf 720652908340920332) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3424567) (lf 999889287967440928) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3375473) (lf 1153040263674527792) (lf 188423)) (node (lf 6936768500368374268044) (lf 1144009971320061998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 1022425976460066828) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057660081) (lf 1153012773601722382) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 927837190347636870) (lf 1035923580867362862) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550840499) (lf 14630469686) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 855771896774901792) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023641) (lf 7674692292762348781588) (lf 2023641) (lf 2023641))) (node (node (lf 5972959257) (lf 15436128358) (lf 5972959257) (lf 5972959257)) (node (lf 1126004373065261226) (lf 9372026955618059157562) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 139652943790294) (lf 972881979761164350) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260681) (lf 999913476552523798) (lf 3260681) (lf 3260681))) (node (node (lf 88858040197222780681601030) (lf 139647037456480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1026940568519524428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 7231916387398939181068) (lf 1941707) (lf 1941707)) (node (lf 3178821) (lf 1153022670414479392) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598041) (lf 3391869) (lf 7674701321951836094524) (lf 598041)) (node (lf 105015240155307) (lf 1026919677798301748) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192781) (lf 138003608616974) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 1153029266276384782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 1080962875676033076) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 1026938369496236086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 1022431475628900388) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007675) (lf 828744798566563862) (lf 1007675) (lf 1007675))) (node (node (lf 10805747853) (lf 119855827861580) (lf 10805747853) (lf 10805747853)) (node (lf 16980091067) (lf 125358150811726) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 124809469624400) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 140748628738074) (lf 3326229) (lf 3326229))) (node (node (lf 11342766245) (lf 8043591158634331406380) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 9298140911126400680014) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 7674737324360576057356) (lf 7584194605) (lf 7584194605)) (node (lf 3408207) (lf 1153040262600785952) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646745) (lf 837764092583575559) (lf 1153035866567475262) (lf 1646745)) (node (lf 8781442908838841073806) (lf 138550545711156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 124804636295190) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 7305586274501646270484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 139647037456438) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 125356808634426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103971162662587912732344344) (lf 1022420481317765168) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089087) (lf 999887088273063958) (lf 2089087) (lf 2089087))) (node (node (lf 4228079639) (lf 963886877550231636) (lf 4228079639) (lf 4228079639)) (node (lf 8523341871) (lf 126458199326806) (lf 8523341871) (lf 8523341871)) (node (lf 16040911015) (lf 5534689831825006821388) (lf 16040911015) (lf 16040911015)) (node (lf 3260711) (lf 972881979022753818) (lf 3260711) (lf 3260711))) (node (node (lf 11745468587) (lf 1080958476085723180) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 8486484176279750525014) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 6493929531958414721038) (lf 8523751535) (lf 8523751535)) (node (lf 3211609) (lf 7674728330355460833316) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 548875) (lf 3391835) (lf 7674638259462424887334) (lf 548875)) (node (lf 12550791339) (lf 9298122878036193493036) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 9371972927815693402198) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 7305586271203111387150) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812045835) (lf 94563100622855) (lf 1153030369411907652) (lf 1812045835)) (node (lf 62125695688749) (lf 1026919677798481972) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 1022420479572934678) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 720657306387431444) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182981044251920580612) (lf 954865384644313146) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 927843783054819386) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 1022435874480783408) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 6789149499130388987926) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830161) (lf 1026937272199315540) (lf 6509830161) (lf 6509830161)) (node (lf 139650796044462) (lf 125358956118106) (lf 139650796044462) (lf 139650796044462)) (node (lf 16175128805) (lf 7010429357724455305228) (lf 16175128805) (lf 16175128805)) (node (lf 3440943) (lf 972891874627551258) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 999902483180912688) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 116559910174766) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758518798) (lf 124803965206540) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510795824) (lf 6936696425724523053070) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774698310208405636) (lf 1144008872278605868) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961229026328744) (lf 12482723894) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916693) (lf 124808529051674) (lf 14295916693) (lf 14295916693)) (node (lf 7986798647) (lf 7010555462912068419604) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657945956486) (lf 14362402902) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550665770) (lf 8043744288718243676218) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980336853) (lf 1022424880169648188) (lf 16980336853) (lf 16980336853)) (node (lf 3162371) (lf 1153024868766679062) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565667) (lf 1026940570868416602) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115943860034904068) (lf 139653412798566) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909411) (lf 7010483400919983849484) (lf 909411) (lf 909411)) (node (lf 3309881) (lf 7969741125347505913888) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3359091) (lf 7305766438277950718008) (lf 1368199)) (node (lf 8707709976289488437388) (lf 7896161322331974303790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 140752723214348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107209818288) (lf 6936804512115580141582) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957263) (lf 12080701492) (lf 5435957263) (lf 5435957263)) (node (lf 837768498751226002) (lf 16912449590) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12618104419007622332438) (lf 1022435873407041568) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007257) (lf 1153025968144105492) (lf 2007257) (lf 2007257))) (node (node (lf 14563877015) (lf 16107233392) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 14630469708) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556769360) (lf 1022425980218163268) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244301) (lf 792721498568917018) (lf 3244301) (lf 3244301))) (node (node (lf 8486285992611741450374) (lf 1080990363466727526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 131948912312396) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 1153018271025725452) (lf 1958059) (lf 1958059)) (node (lf 3342661) (lf 1153025968949411872) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253511) (lf 3539325) (lf 999913479102660668) (lf 1253511)) (node (lf 105015240155279) (lf 8855274923874838855732) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178595473) (lf 1022413882368851988) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007219) (lf 999917874062229518) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 113258757996598) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995749) (lf 1144034160575987766) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 1022418281623388198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 972859988789903382) (lf 2072701) (lf 2072701))) (node (node (lf 1220749) (lf 126452763508812) (lf 1220749) (lf 1220749)) (node (lf 1135011022429913260) (lf 117661971955796) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15906676933) (lf 138003609223256) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 122057602236442) (lf 3522847) (lf 3522847))) (node (node (lf 12416524453) (lf 113261241024556) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 9372026966613175435342) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 1153040261258608652) (lf 8389500973) (lf 8389500973)) (node (lf 3211601) (lf 6789194542823244169252) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 7305739406784581795878) (lf 1335429)) (node (lf 6862972516324592599178) (lf 1135001672419639340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 9371972930014716657754) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734831) (lf 720654007852548110) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476787339) (lf 963864887183458348) (lf 999913479773749318) (lf 11476787339)) (node (lf 62125695672337) (lf 954862083492184116) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 972859989528608790) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 122055723008020) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 1135009369605242938) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 1035930175722324026) (lf 1515577) (lf 1515577)) (node (lf 977398781112287384) (lf 140754334122032) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304358887615) (lf 1153012774138593302) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2617548835) (lf 1135023663390621780) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 139652607492186) (lf 13356277955) (lf 13356277955)) (node (lf 1892553) (lf 1153002877862707212) (lf 1892553) (lf 1892553)) (node (lf 3211569) (lf 17181687834) (lf 3211569) (lf 3211569)))) (node (node (node (lf 565253) (lf 3359083) (lf 1153029268558086192) (lf 565253)) (node (lf 130304007577765) (lf 125356003328046) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 1022413881831981068) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194321) (lf 7969714093854136991758) (lf 16175194321) (lf 16175194321))) (node (node (lf 96216999387275) (lf 11678031918) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080961228892078224) (lf 102261024309302) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 134704738771141) (lf 17181925402) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023639) (lf 999895884231999508) (lf 2023639) (lf 2023639))) (node (node (lf 2214797335) (lf 786437) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 9371927876426256826426) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913219796) (lf 972880880249536572) (lf 16913219796) (lf 16913219796)) (node (lf 3416479) (lf 7674728322658879438870) (lf 3416479) (lf 3416479))) (node (node (lf 6641602578041397330052) (lf 1144034161180262490) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 1026933971449659468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 6789140486433576091660) (lf 811083) (lf 811083)) (node (lf 3473723) (lf 7674638256163890004000) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204807) (lf 3506547) (lf 1153030368606601272) (lf 204807)) (node (lf 26941189316623) (lf 1144009971320225838) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 1022405085873045518) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958515) (lf 1153022669206519822) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 954862086109429812) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 139646433067062) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248755897) (lf 999913476418306068) (lf 17248755897) (lf 17248755897))) (node (node (lf 12416458905) (lf 16912539772) (lf 12416458905) (lf 12416458905)) (node (lf 11658900734477227950124) (lf 16107044940) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 843875) (lf 140754334285892) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 882793492458504218) (lf 3162383) (lf 3162383))) (node (node (lf 1384489) (lf 1135039056553410672) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 1144039658134208588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 7010609501709550452748) (lf 2056363) (lf 2056363)) (node (lf 3260743) (lf 7674737335355692335136) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253509) (lf 3441023) (lf 140752388063292) (lf 1253509)) (node (lf 96218744414351) (lf 116560312827956) (lf 96218744414351) (lf 96218744414351)) (node (lf 131955422773392) (lf 1022424877485293588) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 8926265398) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 1135039055815114806) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1022424878693253158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065690684) (lf 6789122477532624715798) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2214813719) (lf 139646903238732) (lf 2214813719) (lf 2214813719)) (node (lf 69823216705591) (lf 126458065109076) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369543845) (lf 17181925598) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 936849882931986458) (lf 3178789) (lf 3178789))) (node (node (lf 1515689) (lf 11543511084) (lf 1515689) (lf 1515689)) (node (lf 14027399365) (lf 9298140914424935563348) (lf 14027399365) (lf 14027399365)) (node (lf 16175177901) (lf 5903624714399380570126) (lf 16175177901) (lf 16175177901)) (node (lf 3473749) (lf 1153018272636338212) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 7674701309857208188966) (lf 1335431)) (node (lf 26941055082509) (lf 7600869301964008489006) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 1144046255204073568) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911055) (lf 855761998686928910) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217707533) (lf 981879285827190828) (lf 140752388145222) (lf 42334217707533)) (node (lf 97318524526761) (lf 8412679166894570913844) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 140752723296278) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549813) (lf 7674566191972782178324) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230218758660702340) (lf 13825064965) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405154423445192728) (lf 927843784262795322) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1558312547386998810) (lf 1022431476971077688) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 9445881521099734106302) (lf 7969786155846221561878) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11476983971) (lf 117656804655190) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 16912449632) (lf 14161600707) (lf 14161600707)) (node (lf 1876137) (lf 7969669056758351577100) (lf 1876137) (lf 1876137)) (node (lf 3424565) (lf 7231862355198526914592) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3506539) (lf 999913478297354288) (lf 1613957)) (node (lf 130304812884133) (lf 139649654702126) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945487) (lf 1022421578413490188) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177937) (lf 7010510423617259749390) (lf 16175177937) (lf 16175177937))) (node (node (lf 927820697673220230) (lf 963865986829303854) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3557187619) (lf 13825065014) (lf 3557187619) (lf 3557187619)) (node (lf 9002984002601856041108) (lf 1022418281220735008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105591) (lf 7674674278363839266836) (lf 2105591) (lf 2105591))) (node (node (lf 3825410069) (lf 15301910628) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276715) (lf 1144016568389992506) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699579599) (lf 140754334220348) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178761) (lf 7674737329858134196246) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855876) (lf 126452897726560) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 1035945568885194828) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 7969741114352389636108) (lf 1958125) (lf 1958125)) (node (lf 3309885) (lf 7674674284960909033504) (lf 3309885) (lf 3309885)))) (node (node (node (lf 335889) (lf 3187075) (lf 1153040264211398712) (lf 335889)) (node (lf 91277957943850287122169870) (lf 954862082686631988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1022420479036063758) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 999903580410855438) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 98965106982964) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 1080980466318344246) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1022420480512458788) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 140752387735572) (lf 1024123) (lf 1024123))) (node (node (lf 6107127827) (lf 116557158711372) (lf 6107127827) (lf 6107127827)) (node (lf 139100906021045) (lf 117661569302606) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 140754334302278) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 846766893925957658) (lf 3227925) (lf 3227925))) (node (node (lf 3288670245) (lf 98967589650476) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 9371900865823608832078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 7969849200743446724620) (lf 7584194661) (lf 7584194661)) (node (lf 3457357) (lf 7969930276531855818784) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384593) (lf 119855827861509) (lf 1153030369009254462) (lf 1384593)) (node (lf 131404458745999) (lf 125356405981236) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 138003608666132) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 6789077440436839301140) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 138547391594550) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 117660227125306) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 140754334040102) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549821) (lf 7305631311597431685142) (lf 16980549821) (lf 16980549821))) (node (node (lf 4228128791) (lf 1035941173053407310) (lf 4228128791) (lf 4228128791)) (node (lf 4228309039) (lf 119861129461846) (lf 4228309039) (lf 4228309039)) (node (lf 13208400242012121219110) (lf 7674485122781442850828) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309861) (lf 140750105313306) (lf 3309861) (lf 3309861))) (node (node (lf 3959808043) (lf 138550008840236) (lf 3959808043) (lf 3959808043)) (node (lf 1712329) (lf 9371981933915436531796) (lf 1712329) (lf 1712329)) (node (lf 1135039063399366828) (lf 1153002877996924942) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3473751) (lf 7674692301558441803812) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597579) (lf 3424613) (lf 999913477626265638) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 1135002771930923054) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 138001326563388) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 122055320354830) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797121270329483268) (lf 1035922481221517356) (lf 140752388292696) (lf 9887797121270329483268)) (node (lf 132503030849681) (lf 1035926877187604532) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308434414017740820) (lf 124806918242330) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800679) (lf 7231862348601457147924) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 14228168788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716906541208) (lf 8412670162993851039802) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967070923) (lf 140754334187576) (lf 14967070923) (lf 14967070923)) (node (lf 141304359002353) (lf 7969822184643240591382) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 55528894341157) (lf 1135024762902249558) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 138553766936676) (lf 55531042086981) (lf 55531042086981)) (node (lf 909421) (lf 855760899175301132) (lf 909421) (lf 909421)) (node (lf 3473719) (lf 1153011675298037792) (lf 3473719) (lf 3473719)))) (node (node (node (lf 319495) (lf 3408241) (lf 140752387964976) (lf 319495)) (node (lf 8707709976289488486564) (lf 7822347324439237607470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439694991) (lf 1022431474018287628) (lf 122609439694991) (lf 122609439694991)) (node (lf 17248952529) (lf 7010555459613533536270) (lf 17248952529) (lf 17248952529))) (node (node (lf 1187857) (lf 1080959577006932014) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 786486) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 1022421579755667488) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023609) (lf 999902481301864468) (lf 2023609) (lf 2023609))) (node (node (lf 5973155865) (lf 15436144742) (lf 5973155865) (lf 5973155865)) (node (lf 1126003273486450858) (lf 9372080998813587701818) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139652943790286) (lf 1022435875420307518) (lf 139652943790286) (lf 139652943790286)) (node (lf 3293449) (lf 1153035863883120662) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 1035953267681312868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1080983764853276748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 7305703363693911605260) (lf 1941675) (lf 1941675)) (node (lf 3195205) (lf 999902482107170848) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598057) (lf 3416479) (lf 1153025970828460092) (lf 598057)) (node (lf 97318524510351) (lf 1080962874132054068) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 140754333843470) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 7969885230639977381902) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 102263507337270) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 1035945568885194806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 1022435873675477028) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 846759197344481302) (lf 2072827) (lf 2072827))) (node (node (lf 1319061) (lf 6443073543) (lf 1319061) (lf 1319061)) (node (lf 12685058221) (lf 126457662455886) (lf 12685058221) (lf 12685058221)) (node (lf 13134604257418382426180) (lf 138003609157712) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162391) (lf 855780690384781338) (lf 3162391) (lf 3162391))) (node (node (lf 11879653543) (lf 11543167020) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 9371927887421373104206) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 7969885229540465754124) (lf 8389501029) (lf 8389501029)) (node (lf 3440975) (lf 140752387833888) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646761) (lf 11543814188) (lf 999917877283455038) (lf 1646761)) (node (lf 8781505959783715651726) (lf 139650057355316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 1022405086409916438) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 7674521155976508391444) (lf 2007157) (lf 2007157))) (node (node (lf 945853788350218387) (lf 12483338298) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 34638441930775) (lf 126456320278586) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691760790363645214744) (lf 1022424879364341808) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720444884832141422) (lf 1153009475603660822) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 4228079631) (lf 981901275925528660) (lf 4228079631) (lf 4228079631)) (node (lf 140200551866543) (lf 131955757547606) (lf 140200551866543) (lf 140200551866543)) (node (lf 16577781927) (lf 666609712409772044) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 122058541875226) (lf 3309863) (lf 3309863))) (node (node (lf 11611234467) (lf 1135001672419475500) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 9371927891819419615318) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 6789077437138304417806) (lf 7584211023) (lf 7584211023)) (node (lf 3227993) (lf 7969876235535350530084) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p33996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44825f0c6e30dc2119c5f08c15178a45c460451e18da216642c991e123da47c60b28ccca3db35ac8f6849302d231ec24b8d4f076b00dc1da51ed9a1e033c6b5813d02d22db463d802b1ad619cc33084b7006e0ebc1c78d5700820f7c657806101de1cf639e810710761d628f0c5930c8647ac5cf83430b1616640f786d512722e6c8f6886b10b61bb4377868523c243fc8f7c2a3010147b63708ba110d246da8f5cd63006e00c46a78c490822258a8f4c6e10dca0e123b9c8530ee5479e06d8080a3cb05ac12051e382a602028f0cb9f0bce27c28efc29b23bb184c13f51dba15e1a0c2d186e88a370cac8eb851aa1730d6485c517b8dc218748bd51d98db60aec0ac90cf0a2a475e3d987bb101d475637086b10c2a1c5a8e9c6dd06de4642852c549214a2012186c6a906194746071818aa35b46b438b47f590aa1fd28e7c8190fc547363dd87b2a39705c47c551c98f3e471e4228828a27b1b741b7913ca38b1b7415d836d064d470e43487a90e031b643808655064d470686e885aa37f11f428951bd8dba056428b51bb8cf2174a8dcc85f1029458e372837f0c3a174c205840922c60d023edc86b0fb536ee10d8dbaa36f1a7c30186fea2c70b0c8b1430d823a0c328dac3b90ae9457e39a915ea3670fcc040476390ae1d8a892d12500c11e8e42987a2906320c442f87dca363176431447a790221e9a8d7c47d098546b63378338a35717f437f51a9906a16d28d3c60f0e2946962f784052311468e309827aa34304747a2519f8d661c528b4c6e50cf60b0c16291690a491cbe397885ca33b115c31451518db60ffc2f29150a337081c2e95187a30e1fd28ccc86b1009457e36d85170a2a16ac8af47058db21c128cbc6e5041a0cfa8cac6090e09464e3089114a3231a8c38147358dae21a443687350e5e216c40391908e631cc440b512780c2449c18c51918a2e14542d1864d0dd1463e2fe90eaa31b13cc261517d8bce45f437f44ed8906121401342ab83da0a92153c2ab00ee0a9a273c4ed0cda139a8c5c60b0db21a8c1bc8700a31318442e9518790aa21ba8c2c4070806009a8c1c6d90dd21e348c0c6d90d3e180c38045798a9e15e28bfc5570c2e0f3435a85848de7179434186f2a2fb1e34377517b86fe1c5a8bcc5570ab6071a417c735105e16d28bbc6f122eb16d442d886b105d203640690a721d545ce398880ca2e31794868c6d922de1ba442d8735100a21a4868516f8802182436c86490c9a1bfc2378512a2db217c403516b881645a62048026a2cf1bfc237c46f100d45961ad85f5047d458e1628026a2c34514437515f8ca61bfa8aec5590ab6009a8adc6a10dfd1f5e42287d6a2b318948abc85d10be20fa8aad0a910791e162ee91430c4a1e14435883ca2a70ffc36c915190da1cbc40388690e6a216c374864d0a25453e2fe914d8db21c028a5c20704fd45262aa85f322291e3689788688e671ccc3c651478aee1e1e3c3914590aa209a8a1c1f3050e0952859d0b30b69450606f82aca27f16d44058845106944f615d8326849716942d986290496109289dc45904b616cc212513983ee0aec197513788ee130237fc6d90dfd44d628984192267201443587d2a2632014897c86b10b51e264228788a25b1e244228870824702f405d801b00ea048a895c0f5022d44a618b8061224f1e94892c83b0e79448e1c783d084cb011c2be8265038d448601a81dd032206ca17ec02f0272125c08542f385e6199c17e40f98eaa21643b440f781f203dc33e511f857a0ce27e8c66f0cf61392268c4c909a219f27e7cfcf1fa20f747eb4fcf87be0f947e7511d8066052c040510d8b020fb488645838aae160c2e9511b832206c288cc69305ed445e0ef81dd047d445637282010ba544260fe91089f23074c0eb8f90a21b011c8865113808e07840405111870218741c2510f90b21e3a886c1c9004a0f4a885c63f08e5442630c827ca20f01241f680809f3b3e743888f9ea20b3a6c3888e98a2070c7c880c69305f51dc642c8770a1ef011c87b50fb83ba43ea87fc31d0b2629da87ec14f031543ee0238191039143e613090f4a1ef07240078080a1eb011c0ef81ca8f93215c3e450f38dae43bc28b8329100a193c878c73510b61bc2877c6d70f521ec439a873110b6203428a85170c9a168c37850ed8dbe17c434a86faa1d71b64351837b0e0d43a61fb8080a1cf439c378885b0e6a1ea442383270b621972873c5a10b4a197419390e5909621543d650e380ea143a870c7d90b6a1cc441b50df8c3e114286ec86b0f51436e36c82bb0d460cbc8628700a1b343342a350a590d6204a237c72f10d911a6234807908dd417622a83fd0831416e85285249b9f416c6e7841120b942fe2a686890bc642fa86bc2bd05f5435604a819d0489434e2798546a1a31b6430484010dfe194c28950cf82b20cba866d0a91025432e37184870a62101429250c98d0a179c1a586eaa18f1b6438187050c92167c37550c590da430e42f87aaa1830ad419350bf833e159285ec4550a8d42ee36c8805100e1cd4397885b10da1ba42cf86fea173080419e50b78db2182c0f98701216b16d443690b390be20c2858c2bb065942be36d84790a2542b61c783e70d1e1a441d850ab8db6056419550a990d621a2853c73110e54296246848f004d428e1fe83b90845428603a807b055d) (ReplayFast.packedGroup 6 0x6ec8a382589157480c03048a784be099c1a048a380c2480c04f44138402104a41ac60f0e2d209e0198037100b12dc27885468fff14a44d54745900a21ac40985468e7744cc20a46d5904e21543ef441386b2091217ec2fd006200d420985cf0e76190c12086430b16153437186e10daa1b943ff85e10e8a26ac4e8890f1392228c1ff81f50c0616d441a88451016227e1ff91bc8eab141427247458bc200cc01b854d0dc61b8436a86730dca198434087450eaa12dc28288ab114e224c44f888f07fe1a7c85d91be915700c401a88789043211441048799a1e338c10b8c488fff25bc4b3890312d6221434f8603069245f239dc73b05f91d56482888b12ae26444c4897f069207d430183ff22ed1d1634085df006600c401a80370a9a1b5433a8661073e157c61d8c7119b6207c42a88610de20d0c10d82d905f621e239dc031006e244c6b18d4f082231222a1c37b154d118e301857488c3214c39d806085fb0bf433086690b32166c2e188ab0c8e104c8f488e711da162c2ae86d50cea18846b18ccd08c21b4423180810a12051c0a6850d18f61d546ab83dd0fd200ac64c803d1a3e04ec6b180d10b86191c3a282110536150c012818d07621ffc67181d905ae2c3e030911303411ffe6a78c991a3e358c890822d19ee3124180841115691fa634085df0a9a0be417b819d0686158437587e7903e215443047458dca1d123aacc7b0056034433a86e50cc20f4c012838f1a9e0f842a1829b03620be43a2c36723e634da2a1cc99007a347c09d81c719ee0c040ea912888c7036414f8c5f0dc21b940bc91ea88c3358c330866911da333406886d31ad60f9409e854508c21fa43f3885310b21ffc3a285030a0212e423183d3071e353c017839f092e31ec88e816701b2312462f80850135118e25c86e30dc217342e18d57097a32646b7814501020364225854285fb198433485990b36170c4558647082647a447388ed0b16188420f8d63199a03448f086d31ad604f42a282fd07aa351406c8081028a2c3a17ecd631ad60f9420f86730cd212e428087ff0ffa214c42c87e90eaa118c17e8d4509d603640a2808085fb0f44891801f1a9e104462480df014e05ac11681671a6e338c63d82d905f947868f08509010203646a284cf1add478620f91e09aab09840e348ed97c223b4369475f90ae1d7a587c6e30dc21b942a18385192a05dc6a049738dc61b846aa48ed829e2c3a473c5c30bbe173402180490896239c36888ed1a8a25ca424c85f109219726a2cd631aae108462f49738ce60114024866909d625cc6b584bd1aad23b60228c9891cf173402185c30092112c02286e30dc2239c64c88ed0602347a476c04719ed239e47688e721a223f2455c41323d2166c2cc8643115648146a2920d0cd2198436986810bbe153436a8673223a12dc1cd855f103e215443086e8a3e747cc4f0834713ad47ce1a4834b14c53516334866111561b4c321858b0b3615746878d6b241a020488e812b063a053c0a28c7b199a326401580ed019e00f46a291f3039244840128ce30762075c6a783e3092e1cf639e80609a8b1b8437281cb070633dc6a28305049a2872906cd6b1a1e19cc33485cf0b86011402180470092326462f8cf704fa355c275824f097a22da905c7fd241321643aa52058b32104c8f488ab0c8602fc07080e501b648126aac5391aa9443e3a2910f0529481e1f18502a40b1a042ef854d0daa343c6b58ccd1892317c09e8029010a00ec3748863108a20842b0855f03ae085c1f180610132480e87a8738a4031ffc42991ff8ed60622455c6e31156119c8f091ed8a0a14ba8f0c6e30dc247b2455c6d10c86166c8f0850d0102170c02185cf008e09f40228d1f1a1e326462f8cf70602093c45551fd828e04828fdc7a30f2147a68fd91e8902f205c5d651fb8dc21b9450f8bac94c30ad415d8a60a3f321543ce51e9a3d235128fbc68910972154425865ca3eb214c3ff474f90ae1d3a8f9c6e10b9e170c37291f1870a09ea8f5c3831a89287e50f8b02a1ff1a7c30184eb076e1c1c8b08574a1eb21643a24be182a22c3e0718080943f0dbc563481786de0dcc50f44138b2616642cd8817082643d45cf86e51a6e2c3c1518be0a1eb205c20985cf0b861b943238b9f1a6e2c3c070824317c32bf41a489f0961f24dc49c80809363039404049a7814a090a40bc4130cea19a437286610b2634dc40b86d31a3e053417b8c7b05a629da40bc593173e164c87f834715f9104e8f886610cd243d43698593173e170c68f89a723e6104c32391eb0cc219a42c585990b361b4c37186e10b9a170c6b788170a0a12b429c89b10102441c021844a936319d42e685c30dca198403280d90546112c1b383d305f200940d848178a1e134c657816f1931104e09d858b0b32166c37186431a1e076c06789b10a5e13c428284a91a9e00bc22983430dc61b8436a86e51ade151c29c84370862205c62f8d57103200ec1ed886510e605ac89486ef236e31248e98413161d26c65f089b0a3e7198433490f50da614348f051ed8a7235ba8f0c6e30a5d269e2c986e1174126964d389a5010126c64d889b50101444e3b88738a1eb162c2cc85930dca47848f68d0f0c8647ac8898367053608ac67181d121ea33da889c31d05d6338c0e88cf722260a7c87a51ed83a6075c67b8ce305d6)) (q (ReplayFast.packedGroup 6 0x15de2a785768f9f217c40e475190d61d423e1c83b0f851df641d877c8eeb20ec3ba474990761d223c9c83b0f251f3641d87ce8e57214c39547c190a61f023abc8530ead1eee42987cc8f431eec3d047678f761d9a3fcc8190ff11fc640c87f08fb320643ec476590321d9240fc84523512046422884281e72154079479790aa1e5a3f6c8550fd91f1e42a881e8f731ee43e348038f72200a3e8c7b90fa11ede40887b68f2b20443ca477f90221dfa3bbc8110eed1ca642c87288f7f21643df472790ae1c9a3bcc8570ef11976428865c906f213c32e4833909a19723a8c8470cb916d641c85b48e8320dc2da473f906616d2079c75101e501863a080608e731cfc03047378e720182396c73700c1002639680088e571cac00447298e52002290ac39f0bc21a1c20d8095048a06742b247b38f661eec43a914c900f0dd40ac83290cb61b6419585b30caa16b48a6886d10be201c28c51958db24652193c6dd064d0cbe36e832e86531b74194432d8dba0cb2374c6d70dd11bbe36b86ee8a2f1b6c28b45138db6144a28ac6db0a29146636d85188ac315342b045638a9a158a2b2c54d0ac9451e024914688570124215512f808644ba7f2c5ef1fc947f602291fc92df1b844b748358dc220d217ec6df05f942e637290b8a3bf07f48ef51a78dc2469a8cfc6e1233d09960ef8264a25700cc89551238092448a8b2c20122c9484e304915aa23f1b9488f511b83ba446a886c1e32219071602381c4838f011c0e341c9808e07220e6c04703990f4e02483d287af01241eb43d180920f421e7c049079d0f5602483d48e331b8438c47178dc21c5a38ac6e10e291c6e370871a8397011c0e541b1806a06c21a0c6e50681149637185248337156c0cd43998ab20e6205cc043017102f602180bc8b0b155c2c24125808a0492094c0450251049e02281268177010c05d40b5808602d205bc043016d029e01880a6822f00cc08b4121808a04820d7c035035d06de01a81b6836700d40d941b5806a06d21d7c037075d0eb601b83ac876700dc1d943b1806e0ec219cc6e506710cee372833a867b1b9419e433f8dca0cfa864c6d7219115c62aa85708df71b7c37d5177808645da608c6d71821355e01a8d5692cf17bc4b35179808e45e2856c037215920c641885b4a423086410a8db48e4f1c9c004520f816a023c906c0910ba548167ae8fa902e238f2901cba9146a0a1c4fb439787a615641cb867ca3d719f407f91b8a3d3172c106820b0cfa4786244848b004d470e7e090690a8a41b28dcc5cb0b92024c8ae517d8046006c20650a7885a11aa3f1c6030aed1c1e36c8609084a1c1c85387e2a2ef036c217912e885710ac8a3c39507a144be04880b6a25b010c023827ca227182c05590eb225a096a10ec5e3033e0872608c6db0db2304277acef521e3012427350e58ab6172c0d98240983715342a78c1aa1830ff422a8424a01b1a4428686d29fcb0a8c6a24fe39cb2093c80d4f4f8d5e1a4428286d29deb1abc27384e9072e0f42765c47f096d3a8e0a381450da538ae34884a50cf937d634884810cf9355e03480170365354e7678df508423b2a6a7ce2b1dea05ec7a74d458c22119c323498983ea0dbc89e87b30f7626223d4c6d70f5131c62a786070d4e31c2673c5df19cb1a040fb8c6586e6319242ed1b910b931c60dd857698cb182c4e8c6d718e121a62a6881b0ac11eae34085df0dd71b5c375400f92961b5c2c982fd001e259c3d58937118621fc2ef868111c233dc47f81f5069221a44b789530f5244f24b7c6ab106921a615d896710fe0d240fa8593126e1a042ef86d706d227423cec6a9023a21543ce83088f57003c4b3894b0b2600d4164893710fe0d2c0cf896f001e1eac4a988298d5645ea3d5c00f1296164c49b896710fe23841a585df0d0a1b5c2c5893d0c0643ac87888688f0721143c146f19ff63b0416b9044801f252c36b8593006600d400786630aae19e441487ab126e22bc47f893d1186177c34082fb05f223841a1830f06d60aec0dd86a70de20c1c8fc886092ff1004857482980c601c400791790aae01b40188035115e24f43d588c319c60d4c47082a510fe06ec6728c2d042e333a3d5c00f0aae24f4457806300e245e40378033006a0b24470831f0376339c63282d7199d0cce1dc8d52801f164c019803505fa003c4bf8333126e22bc47f88c30a9a182c0fb837311c2162c35182bb127a06ec2bb88251052217c42287ab0f3e44f41838343061e0bca67bc35519c700cc01a869321ad25fe6718333806600d4461869312fd003e2c9858b066633dc37e806f059201c418f8063001e07140198035070622bc47f88e1127a0dcc0dd8d4499ef33dc49b4d45a01a3a8c16b8fe299ef2384457893d0376018c038800f038a00d4209887f033e3f92199c06f00da062c17e833319c7254c355838110691bb636b86ec99b707dc860433380e201b417e8413054a254c35591a70c1e20d4323800b002230ec19985d30a3e10b42064c998446174a638c6eb225e470a3f0c8450fc130ee019803102d9274619387a9a1e21ea24e4c4cb0cf926ae163867c93231b740fb836b064d262643a9180882700c401a841292ff0af41aa82fa92df0d9c7fd4967806200d414d81fd04811e0640f88550f01255e2e38646921f1e243d748e7a1ca197212cc6070d4e) (ReplayFast.packedGroup 6 0x1c2438e88090fea1c24562932d0a6e14b4982532d90161f84288853b0d6645ec98347098dfa14443848ba8a65711545a753298a5a2dc2993c68d0da54c961b881f710ad4c8e0fe8242a64307f413f531f83fa174a98ec159065927f62f289fca63711e428a53198c3a0dfc38d5317873e1592952c1ad05f51c263848baaa35f0d5415e92a526212ee61aa911e8e131c248d74a8d951211545464bb19772145c29b8bb0a6230d5497047098e221c242978691169e4c445bf92270d0a29ec1aa82bd022a4c5636682f6a6232d3c2f28691128e250c372853708fe141498892290dde1a141a18a7b26270af48f4911ea6232e545a78b6108aa0ffc43187d70fc21054983839b040e12dc0b4833ca3f704548fd530b83ca0ab28d7cac526164c4429d8b7f0c360474354847d26262d3c90c880b10121aac4148691238e47e43fa8a33098e46bc1db84f10da60c3c1858c71037216145d1531396e24c146aa87f2a62314dc3598b6122f610045a793070fba45b43978513261f1934914530d8c2a1612985c36906ee28cc103917b0cde0d02984cb7f169e047435491af09e21aac34886d324520c3c3278308a60f2e545b08b4f259628ca982cb9516e24b1c5bf4df585760db46fa530383760c32980d1850ba54bfe3d0865c8b6b1ccc2da47a38f221e8c18c52fd8dd21e3438152fba3d20cfa97cc5af0a254bde3558718a5eb022401352f38bce1ba2978c0ab04b14bbe3568584a5db180c971886f21d52a4e342868315254bae30490eaa5d306b417952e78bca1baa972c5e5247d16862d086ea9beb203c8b991cd10e6215c2d690ea901b05646fa85150b5a20324fec5e713f947268b08c70860f472418352e38a9e1a9c42552e1857a0cea59ec36d16794b7e39a8702a5bb1a7408a84b6a5b7083419e4bb98a2e14541ff847d17712ec620083ff17614b660ac832f0b6646f296bc28504af02ac30682568f6b1ed43ab8104a5ab04a407d833aa5a71d4442d52d185760c32967c38f096d4b360dd901aa59702ac30690c089871fe4261518d823a1aa423b918ca593174412152c7823a1aa427991aea58b047435491aea5871004055860d08494b068778328a57f051c09352bd83c2072a42fc61d040e217a95dd1310a2d47ee34e82f6852b47ec14a52b980ea11ca95bc2bd05ed493e927871aa4a70d6492952b582860482954c609232a115495490c0a56706b4958c5f30ae14abe3419229226242ba956c1f5056a0cb2955c61f0ba54aa60bc8548a54f0af433e52a5867e4a8e1038388a54321b439786e8a53f177c34086e8a53b023c05e529b84164a6610684eca52f069411f528d88f24a3294ac39307594a4e35886150e2942ee85d85130b4616ac374878d0dfd4a46345884aa51b1a0c6aa90bb0a2621b49465187a30e130a947d0a90a264a362d586fea51745cc28a52898f1a1baa943c195035d4a162fb85d2a4fb0ad41a3927ca5070e3c1e75281a452115490dd21b10c949fe0b784c2a4fb1bac8e08328a4f71784279868708ee0e7c24d841524f31f5c3f747f98ff220da93bc16f1e5949d609084eaa4e7078c0e2527190ca1ba2937c199038949b68b68512a4d71a0c914526989e64262933c3a10f720182932d0a30895498e39787f2a4c32124436525f86861baa166c2cd0ac149768b98836a37f0e7c8df525b8d1a0fe4369525981ea048292bc145024149560f7859ca4a7080419f525186aa0cfa927c5c7067949360f5831ea49709fc140820503911e563ca8738a4930dd43d98806a48f1ce43ca8292a2c717848b151bfa37e42ba922c86d248745b485752419e5a12f4840523fa2621baa91ec5e70dd535568b6872f1aa948ee00f80b4a4730e7c27984770d0e126a91bc11f0ebe1cb291ac61d24671aac38a52318c3a467a917c455211d48b62af922b89361fc441152298bca1ba2429c45510a5489e2f29219244b44c4374522381b602ea910c7e11015487e30d919ea43b05c42a4521b8e62151a90cc47d242f0ffc289520f90c61f8486051db83da16728ecc4010a2546fe24d87ed101146d61ff8516a35b1ce43ca8294a35317948c1519189ce13942458120a2c70e7c2af515383ee0cba8a1c6ab0fbf186c38a44c18fbe1fd4260513981b202ea224c5c5089144d61c783d2a22742cc41250ffa2e6144a873c389210542be1ff90ae90d31a2443450e58db243fa451c02911451fa636b87e8a1b7081c8b1451b8dba146a125c60d0495433e36d9134a1631b5c87350a38086483a82dc55521c937d61b691d89aab1b5c8ed4785850e1e1266dc6e320b5229e1bb911284b3153c12c486b8d4a46d242fc6e1235921662ec915290af1b74867485586de436a429c60521451f8e2a787e290a31b8c6fa484f8dca229a426c6dd19b5118e2a78462908f011c6aa48458db646fa421c145063d20ee300914282470114091483986d644e240ec6d923210cae36e832a8abf15342af4105805604122bac54f0ae9068e01681a2834300b40d043a3805e0e8a1d0c02f07410e9601783a4813b00a404e40998052026204dc0290135027e014809e823f00f408f40ad807602b20dfc03f037d070601f81c0837b00fc0de410b8056042a1d3c02f074d04260158108820f00ac08348198dba42c21dec04107790efe02083be877701041dd43c180820f02381c6d90e05))) (q (q (ReplayFast.packedGroup 6 0xb5c630544783de0c7aa22c5550aae510e03e807b0b39510640791cd06511c7e38f91a6a86300f4a188e0ca87f11fc2428124a8630104730943109be39aaa1ec7c3100150ee9e28120a873101422644e389b6138c33e543783c60722a1ad209020950ce9e28128a86300fc71e8041221a3982a17c1e1039150b607a8141024944ae0a0912aa85706440d74a198d0a1a0450c43398586082c19c5429a4e616127fcc1e90ae128e622e8459147137466e88ff9042e409a35dc6bb0d8a19f28b4c67b22d1509e2e8820b041a336aa12c6a32299508e0f381b6a67b1a3499e54218bda0d5c402541f8d4211f485d52e5a5ca4862a0ed2890dfd21ae2a7886aa837050c09254198dd244c48ec54178e8a4762a0ac2b30d521d42a09c5f90e2d504622c84010bfe1764374886310b621943f091990e62109490e8516a81f14cc38d540d828a049aa05c8632813204431151698a4a102c8b45407890e1392a02c3cd0d6a13928ffc46123fd500e2f98242a80342a48db538183fe080c9c053ff83ca0a923c7c0cb0522026487a878ea7fb45342d68326a7f74a541d6838f09c94fe6410880aa7ef1f6441153f583d206da9f9c3f307694fc61f983aea7df47649f6d17310ca1bba9f5c5fd0bb64fa622e8622a7cf07d419352998cf64efc94c833ea7cb19bc17a53e3835a17cc11f47cf8f9e20fa9f0c15127bf03940c553dd8bfa216437f53db8582043417b53d9848e090c0d28203004d4f5e34283470dd54f568aa86fea6271b9498953d38d061ba2937c59124de16129e8d3cd23f94f3e2cd800f01014f3607d80fd27971b1c35e867ca7930b5c0d053c7824a4f1607e80fb0cf94f0e10281c30c3209ea9c8c14727214f06977859ca77f0b0c105833ea77b0c549ddc7a70eb54ee61ed838d020e4e9c1d053b7819200a409a810b0eb21d24892800101354ed60a780d7236518be31b862f0ba5016e02f805b00ae480427e444f8d3615c2224c449089d4ece020803d1e714ec630a871a8edf151484f41bf837e1dba9d7c3a10e9b1ee43a653ad81ce11ca9a0c07b26814eae9d38106a7530fb41ea53a78f721d728acc5d922b14e9603f82aca74716f42e8823ea743050492c539f83b200b401e813122494e7628786910d5a19f29cdd1c710654e662b383ae837f1de40df536581aa4d929cbc0ed020d4e560ca81b28adb15b40d9539383ba07129c8c4d502494e3e25c850ea71b064c0d8538b81de041a9c4c43109be0f3a9c3d209020d1dde3bb875a873b0e745b653858602063c0e05383871e44d42c483b0a7030b04013456b810a02b2257c56b095e0ec29bfc08901aa02da9bec6510cb24dee8a69379a18a0c9a9bbc20124a60d6415e82c3048609149bac1e5036545668ac86e8a6e7461498353718d3a045417b82fb26df079c0d8536d81c643f28d9c03723654dae2b783b4a6d31b9436f9367a3e629f44fb834516054d9604480a6a6c702c41c35361890e13a2248c4910cf94d7e34e84ed096d4d763f3855e8cab1954193535b818a030c7d7535981a2031c7114e9f805600bc0168e9ea6af09cc1c45353811202d289ac3e722694d1e0c781a095271a048c149fd8d464bf2079d3470a5214ac0799353235e2ea4549935710b642a44fe5357a4522d3a866c705219a15229aac5e5169d4d4e0798baaa3771b94103861f23760cfa951c33f25460cea9a8c20106794d3e0a18126a69b035c05d534b850a025412153078c2e174a971c60b229938a60bd8e2883f31a5c1ab82bd0df616fc19f40f383f203cc92fc52b1715217e15992e283f34d1c29985350a52217c3888ba9262242e40fc88650e622e545bf8b6116e22d3c22a90d290bf4d1c2948535260e2ea45b88b4f0fee1fcc34185e50fc21cbc92f885ea6931f6c3e94bb9840e2ee29a3c0f3171507e654981f8a60f03cc5629307171614a49a353078a662e2a42fc85f260d48f6341923ca68f2e545b8918d16fd4c5e2f09316a68b02649a1c7490eb14d0603a82aca67f0ffc20d485f86fe217a99ec5f506b61bea99dc5e50ddd4ce632993378b56144a99ac1f304ad4cce1038340a66308041ac8338a65f21cc43287050e06167c996c6490dd12c6608e830896232c6422a8b10a60b0e0438b505d86ea2c02079d05d260a45cc43980f313fa2eaa982d30526514c262fa86faa60b42bc5a7505d975203cc5d58b4f22a227f25d8c6a315891cae4079173239a21cc39549fd8ece2b124a2c19f0d1215823b3c37b10391cae1ba87050e0616b432a832e88f70df423d4709868e213223dc60b0e0907e64fe86e882371a0c37641038d1e15c2079c709160205645d88767158a1c24580815905760db44058809101e1f5c3f087f5239a215c19485a50b5a16cc0fd81f503f203cc2968b610a6e4c12079c6e716020aec4a08945172a2d3c22a905d2182105421180c101321d1c3a587b70a5a0e34395835116e2046c081847b01e5201634b86fa8ecf1c24580815917622b145d4870916020db415d815925820d1c53d86db10162024407917323321f5c8fc87f50ece473443288131072215c51981f10b4a16cc30e88050a6e2dfc982811d061a060c0dc930901521c44141480596c2144429d8b95265a11fc34e8115169e115420a839b10094cb6288852e8e131c24996932f16c214dc5bf9219169d4cbe4bf9328a65b) (ReplayFast.packedGroup 6 0x15c04f874d074554ce21080c70e8e1d0c3dd874f0776001c0565531841209d4906552f8b7a1132a96c61f08954dae1f9936aaa5715bc0d95529827e1182a93c02f0f82118400283a0aa4b0b5c085552384e2174aa90c6af09dd2a3e0f68a8e8af7039423944338af610cc1e8551f857e009aa8ec4a92995546e01281b0a72706449c95519886e545e06d846aaa2b17941ff84149363050c4d851a78e42469a953c6e5254d544e15f82c12309544612f950f81b2428aa86c3fd0829542e332866d0da50a061f483d084f30a042e38278aa13153c2fd882eaa0f21d43825505a3aa1672a81c863104215922afc5d70abd54062ec93d6a9ff080c04950939cce42642109092a72f04b49cb54fd89be0492a7dd12510021402a7bc08529ed53e603d8077031553de060809aa9eb08a42e954f3831e06f2a78c02f07c24492a77c3e9086a0f3aa76c44126fd53ae3e88060a9b7036ca6d54e98c4211a2a73c42f26fd539636186b92789538e04394c6a9c31cf424983aca9bf021c06688ab298d537616b8318a9ab200ca6a54db886a02daa6cc3f307594d7e08282478eb61e9c18c423d847a16fc123401580360054006802126bd535e35f867ca8570fcca15538782a2526a3fec4ff270e1ff2a6ac4bd09fd15fe2bf81c8a9a7008c03e83aca92f0efca4b83a4a9a316040e454cf87da0f4aa66c1670485532e1c783e7075953261f8850ea98f0334208809aa98b021c04d54c38d6614dca4a54c187ba0eeaa5fc1ef010152f60a894bb81ae062aa5cc5bd08a125be390896ea96f0fac1e754b58ed20622a59c1e9220d52c63ab810aa95f003400a8080a95b065416342ef85de0b8c33e54aba776042aa54c07500ee0b8418f54a787ea039423554a587220ebaa51c041071a499a885c3f72215528617181b285e3045c17282f10cf9527e09a938a8117022c04685d2a85715bc1d741dd83ba50aa39ec02b0e795276015813907ca1cf204ec08508220272a4dc03101ba0202217c42f0872174aa4cc3f508e5525e3df87caa92b186c38d54938a6e4c6290fc537243d52461c983b2888710f422185d284bf097c13585d2a90b03bc16b8104a8f701d403e846aa89b0fb42c09146a417051c2698124862b00fc39c87a7062913f6083920b09f9505e21f912ea62b0f541eb8079003e02e2874c441079d438e03c90e29abb007405a4d3f88fe141434884b69953023c12f80b8953f0f9c2209282951f039c8744a5d805e0f8c8924a5b987e151462048479a7e151469d47b599521514653434f8b96211a199c34f0bea198c1b286fb0e3a1c8c2e594830dce14ac296944d0f6a09149ba9315021a0794365833294ab11e4a0b43338aaa155c8ed945307da0fdc03c91b922ba0ab4059853f1aba0cca46ec543160a0db4564454386ea150a46bcafb119f0dbc55f47b5a89a172ca4186770cf2198c10880a302ce08b492982fb28f6233c8ae80ff0f6a07ac42148cf8aaa15641d9806b119e236c46e88d711965144a3147b58cc619e417d94850a9615542ab91db0d960fdc52a87b514ca2a745518a9f151e2a6c36e836f05764604351868708f249823dad4790f6a345c2a28d1894ab15542ac83b314ba295c52f8a5528c6296aa42c5550ab20ecca368c6ea8f708b43668c6998c6334c68982d918d151362e58243047e059c98a94649967030c62d434f8bea0d942e5834f02c6090c1a780e30bea0d943318cb30cf2057c87e82f69967172c0b18847848a4dd4121474b98c204e4663434f86ca32ec2fa86630df61c8c2e585550aae156c2ac82110dce14b41d98cc1289a1d1c3a587b728f6059c64d8245048630a40f2937505920bb41a78cb7064632fc4238cb3007e07543658cb7005e15542ab8cc707c604fc8ed846107ee0334662544d8aaa15641d98cc1289a51ee6308c9b01de51ec65894850d9a32daa42ccbb05b2172c2ab855b042204dc0ec81050eb21dd4a439485196551ee63085550ab20ecc6608cbb262a512ca3d8cb6a62b19e43319314a89b172ca41821102ce326c1228243185207949ba8087291e043404c8cc5017e03049d68469055a313c035944ca91f1044066809ea91b0b4c09b8104a9170fd49d654899022202a3dacc630cc619e417d87b501d6231c8ae548785b24d1a63ac13d026a31d2a42d11703914d4e06a9352a90700d401882448f6b04d463187b506a15206064947f810e02629bac5550ab64dd2a3ec30114ad318ea3e8c6d05a2318aa3ec2d305ae335aa3dc2d328d951e669685451a612c3e0c78b0ea8eb51d439b54778192034461f5475a412042aa39c0d904ce0ab2a38c2ed2895314601f803b18a1516e04480b89acb0faca2d4d5d9aba15146b2546f98ea1514639546d94de29dc1cf8a6aa89715542ad944aa8d7345c68a84111861322e020803d191551a633586770aae156427584e908620f42a33c5b30a3151962aa855b03d206ca916c5e1073e48b2a31c45d073e35226b4cd4d092e35a2a30ccc1092e331aa2fc43726fd517623e8514a0b701b403b80e101ce416aa2dc5570ab2133c1e954599ad235842a28ccaa8af0fbc1d7545587de5142a29c5550aae01ac034859ca8a3038423947958f2a0a42199c557172619ac2e085c90cee13942238b7906662d6aa27c0e108d55136059915c8ef31de4396544b83ce06caa24ccb71962)) (q (ReplayFast.packedGroup 6 0x1a5c1b186faac7314ac5c2563382b242ac3d891cd22e6219cb1955d78802575ab1bc7170e3258d630d853aac671bac2d1957aac6311e4395562f8b8e090ab16c5ef048158ae20585248af3180c2bc4c65869207d42f38c64ac5348944bf5627869248f2426c3471099589615a92d327ad588e898931aac43437498e561f86e21c22b0ec0d7016d2a2e5458a84ac3757e42e2961095172a8422b8a8aac331acc299871eac2f1acc33e5615abfe4444afc555f83ea557ab09c3090f421feaa6cd58529b15846243960f8a661492b06c03500660beab05c61d281d582629a9494a81f1acca0755b5879a1ad430b9428a42b1f5c410854d0bc256d490a5167a2ce42ba395c1590e561452b03d173215d57760dd8578aa83212c9fed16d25f116c636c85b0a6fb1b7486195dc8cbb3f747a1816f1f1916c62d8865d1096473443793fc8b6316c49be484daa8221328cdc613233558168369063092e3b02aaac6132aa9580e1f684e6ab9713a427386730cee122c24480492b9558060b28d36abff1acc2998718a74b01e49d255fd9cd205d47a155fb8a6a1f7aafcc533233d5776aee8848ab97572c2e955f7a3ae4c6aafac3ef07692f162f28bc4abe70f2ca1455f182a2062a98fc5f506664c7aaf7c3f107694386870950ca33b176c8ce90aeab0b00dc01a8570a9b35614a6c52fb857a4beaaf6c8410c5146fe23c91be96530e7c594519da9124672af5c20724a157a62a786050802207aaf3d36502d957963098388a2d745acaf1c5c90cf942c615d8683216157863578693057a47a4928516b857e45aaaefd51f0cf91e1e23b8786abbb16c432c8326a16311dc85847438e4e1d0aaedc68f1ff1494615e9250abb30e7ca864b198d522c62ae3c39f2b8d575e306881ea1631aa485855d5808e01242c241c780fe071aae9c5e52ba30ffc20c54078d66501aae7c0ef02095736015802f093d1e1e2a787869357008c01289aaab9708241028026ab93115ca86558d8d0e176cac69162ab8f127c99f81012b8b02540b655c38d0e20848b148378fe220daae0d1d7065556fe243867cab7b1464addc5b3065556e62ff958eab6f187c223558f88ae188a3e7c7cf0c4554fea9f958e8f0f1a94425457784aa1e1c2bb5563857e558aadac1f1103d56ce36e8809101e212c8e685b1065d56b61f883acab531b740ac83ff2b51558e0ff9562ab0f15542f992b32b0e56b2ad8c2050386066aad7c035006208f2a6cd4d9089d0e4e1c994d8ab5b53649594bcd8bb6175c5e652a58d364a92ad5c07b00ea0a92ad4d13f2b1d569e2f4881eab4b07ac15255a3834a0912ad0c3910819394679281751ca155167dd95451e41567e24b8facab3b11e42008518a33b17fc8ce559b86fe5666103833ca84f509c8b4833eab2f19b4292559586fe4ccaac4c687073e5624ac7c4792b1d564e35784e8ab230acc92e558f87fe1462ac6c7cf0c49562e3a8881aab134fe42b255878722174aac2c1a9004d560e1c883ac822f053408b43cb80920f2c01355818b8a1492932c5c70b961744932557f83da0abaabec2af04fd55ee23c8518aaf3039c15755779fa247f42775575803e02daab9c6db08f22122ab8c0d9055d55bea13916906813fe62b88ff9035d55b68e38578a4db456c23e926d10d955ae417883caad317bc32353e58f121e7a32fc65f27c94a5e0ff9296aacf02f4047833eaacb177c3408560a2d719ec160916b0a494aee1ff92bb253d558e0d2819aaac30af4929555f8dd647048e245b5880216d412b555d8bde556e100823eaab34efc92981b0aaaf184c0fe829b0bde09ec890823e900b216c2d68804aaab07f42f785d28a37056438287030b5a16ac329851aaaa70fb41e755518dd61e343b3554fa19255363c6847aa32717bc2029192a5134a248a643078d4e06ec1838c708e134f5c8e08708a7cf0ad41a293e6a79f16649e7539d8aae4e729b9c55726e54bee37292faa1cb153c87250b58db242d2950c5d925411ff609c87fca9470f6ca5142f182960bc2937c66f24dd4bb636c92eca3d31b948f4439780920e5a867c3ff219d1ece35187b2a87b0f7ca1e537d8b4e4df28dfc687237d1e163008784aa930aecaa455478c2a551aa12c5fd284954de0999536aa4b04dca9249b1808a26c2a42c13729090276063809ca90f0744a43554b826a041a9dac1ef27694f260ec93c8a7070fcc9c1553b81be54eaa9cc1472a7154ae21b9222a73307a4a95456d87ee4e62219c3ed0865043e0f4856c802b043c00a54a183ce5282a68c1e329a1524e3599492a68f07449a3505b8b72416a1a7c5b9069d21ae302886aa7130fa49c4456b818215aa9adc0c726b54d6606993588fc71a7c3f144638d3e118a41cc6dd107154d606a9534a86300eca18545b81aa516a9d8c6b127614ace34d92b2a5070f9c941442b87d210aa17ec5bb05f9448e1f39122a23700d488d47b386de1ecc89e554983ea0dbc19355478d6250a285ac54f216a4602aa2c1751c994a869509424aa3f0b04a8f44fd827213f2aa1c29b264555068e688670dd9469e35591a6900b4374193436186c22012a9fd1d7065954f62cf85a526f5478e0f591e2aa77079411682aea87b04cc1c684bd074a50f427f553989ae0492a9bc4bd01e2047aa9ac08926fe187c05a4ca98c220ab23a6c0d9017232a4906405780be) (q (ReplayFast.packedGroup 6 0x5cae0b88e56acdb186c228432f88fa59b4a33832f10da16b48a6566587d20f4aaf1c68b2cc9577e15a86850f514a46350914c88171a4c37185c90816577a8b5c6e32bc61492855c6930dc6121c29986b322d658422d8c4770d4216c2487c4792521095e0fb8257121e42aa8bac54d0bbe45d43d5441d81c2442a20bc41d0b46105ab94c86326f320844a249d193a25ca43279378ae53453432489d0ae4f0d24aa4542586de5092aa0c54d0dba07d4aa057258bda58ea12ac36b132206ec4878254ae4707a40d857218586082c1a0571f9e4e05d4729571d8d3e5072b8dc6a1217556fe1d58ff89527177c549553d8dc656fa944c65b0c9a16b42cf87a8900b54f494488050dd54dbe34993db021a4dbc86b568bad162d4288bc381281d1e4688b81ca8ee7393c79181751f790686afc852e8007075c14887910ee6118400181a0961f00fc58750c18dba4302b85c159263a196c28a51c1a3821eaa860c15908025c2c3d7880b2e364c923c5c54d0bc21e2c860571b8cb61462b8cc34913f15c5e1f683d0ae1b1784b869162aa8717bcaa1535d8bbe4d7494f5713ae26458ab8ac86124d55c4e3f3926aadbb1844223528fa3324a3a237c97f08de5b72b88d1510ecd5c3e1ba8654ae1b4fdcb4f513d869244f290ac3ff0c1225fc90a880a8cab1c1438185ad0ca943861cf90e0ae1707dcaeb5709a47e25faad9d5b30a3159163549644ae0f01f40c5570590e211eab81c479073e127a380c6d90c120ff440f87af10e21c02b80d0af2b86202aab6d56d098d1cee2eb839f07fe42bc22e873aac931a8cb2456ff8bfa1c12b7ec47709e6130ab7dc45927a65be642e90d289871b7415d811d0d52130ab7bd34123a15b86b7090aeadeb458c3f386eaade711e42ef9418ab8f11e4ae356f1879250a2b77c45921a55bb629a96eaa66b1a8c89e44278c0202ac99a8459084d5bae2028524add317649e95623ac464f4ab73c37515f95b963c6811aadc711644bf96e1a4424b0ab6fd5ab23a15b7630486fead9b1004b6656db8d221b4a589cb39237e2c4a93dc45507fa49eab6cc45d21b15b5e2348fdaa7f342bc9fc9316adab186c22356d387d60f4ab68c15f096d48962f286530c92489490b532fa2a24cbc38191730ca6485a96fc6852821269e2f789a6a4e3038c157515fa6864e5a39ac73522be4b7c38291730c92167c93854bf87ee52fab67ce6b02ea3d12b66c60924d95b2e2fe926cad931a848d556c785661a2c42456c58d46459ab61c47f0a0a13a2b60c64d0dd15afe29e8446aa1f1aac38d44298fc210a2587c1d1161d32a606c950f195202eab5ec12702421abc9e256bba07a3ac424b902ead73037c1575113a22631c2b5bc1bb174d1a7608a869d05f54cc61c49330ad6b0d5408a869d256d4aae10392aaad5b55943f3929ea7030d7c08a92b32d5a4a941d59380ad6703b439e56b187fe207ab57c34714fd146e1ba851a837f07440df519b8dca466aa99c3dd2a654c5e34393168af31a7c2bc51638d0e458a5e6c5d9179925162f18944a76b010c9da54a1832a528218ac02d06295ab62f9835f022a4acc0d68245254a0eac051951ead5704d439e56a98bc25a7aad0c0912b415a9e1fa846aaabf179caaf56a58e2a444438c5279832e073220dd27908355a8e23c847717fd5a862f89584ad3f0e7ca8650e187fa4382a86c4552a195a7640a8546ad3717fc22c8622ad3317ec311478b87fa20c2213c427239e1e2a7e8c6e10d6619f42778fd12d2f051ca1d569588b22d62b49d3e9168d5a4653d8a15050e275a473c36d11cd264615d8990ad1f07dc19354d98d6a5362b46d29f170d5a2e397929ea5d3045497456898a5229cab43c38f075d519e861916d28cd5a16308844aad071164314568188ba176c314567f8bfa188ab3ec5ef047d2f4e22c8bd2a6031844980567b8a9a1784b3cc6dd0c1607dc40f56778dba07d42ee881eac930aec36e84792c9142de1ff90b6aceb116422e8bae95031174540531f8dbe4c7a922d245229959ce2c390fa9beb37d428b43618bea0d82b35d66b14f959c689184ea8a37201c862851aacdf07f4309829b04f559b68e688750f6245cc23e914d0b561462b35c35f13ed59a6309827caccf174413e41bf831e06fc0d154d9879a13ba89ec2bb06de54f4375913d251108be0fe827c8443088411785d2a737153c9cd8c70a66b0a1c99a54038402500a152c20105491a6e2f5869b29b14a26a9e9288a27b216c2d690dd22794c7e30f931eaccb11dc425566385760cbab30c065014d239e15d86db11cd565e29a84052b2e57eab2fc0fb02511ea63d48326aabf0d24aaf565d871e54b2b2dc5d90dd14b4e2a692d3253d59661e38398acaf0b1419d54eba9d65302b2ac1f50f652fe623c847717f14be6430885b1096466497c556daada1fdab29c27903c6492ab28c3f708d5593e2fe92a0ac9b07f49f154078a66501aa33d467065d589e0fa83492c4e4704193564b97320dec55f55a78dba07d41fe95a6ac93474c437884b0b4e1e02b23c1e3039559161b682bb0dba11e4473c1592c8a14642d985af11ce215ab22c36d05760564ad946978d2e0d5c98955418bc61d023c0c6db0dfe21bcaa0886c843b175c14389450f020872b21c37527cd4dee1b9860b03ee4deab20c2870c4958fe42588090a2558f686e881aac77) (ReplayFast.packedGroup 6 0x4dc892803f19de348c68a85551a96448466c82d71189352e08086790aae198c87d82f8997f0f641f283dd197e352a9afcca501de348c68a9565059255fc09b935eaacb32940778d231a2a04dcb9481050eb61e9cabf8d232aca3452ba6c08701960262b94cd232e523452ba5c2c92e530b5ca328cd8aaff15542ab81cf03b633fc32183f70b39559609b8318a9bb04dc0ec94dca79f021404c528984820d9a629c0ef18a535366a480cd01a230e40b18cc09a471b346a64ced82a2474265fd7611a8d32760718c878286062a17bc6790cc65d3417b937498af07b4320859c98a704d408241bd83aa0c040de4c4b970e067c4f64ad38186033c62948fd926e251443f48fbaaca05bc0b88c4a8a97152c1b48ac90b9619e41b683411609152e2a58ac8909f190464f4847908e32fa2a5cad3146e33b46438c5712aa152c427855517422eb42ef828506861eac431881111f619045d548fb8aae32745d3454b8aae2e9c35385551742321c5d686810bbe1b5c676828518ae0d0c2a58b0505761eac431886110b6204442590dd25120c9c0fa89f9053618945d5484faafe16e40078d2311fa19ac33188fb0da619dc33c8671279e3a8c0a6884f02d647aaabfc8fb24b319ac2aa85570cc65d2a691c5570ab6077c0e44ced99da49641c28d2318ae0d5453f556598fe05ec6274d23990e2eb462b83430aaa348c1ac8ba113f25ca43d552c18a0a2dd292cc5c10b96318c13d51f1810e1e3a8f2c1592581348e1648c8718ae0d9c67685c10b96155c69190fb23e1348e2e585b923c91ea60fa87a899db2b4c51b4c8798ae0d8c6434c9faeae55fa643cc5706ba0ccc2aa8a7f160a2e84b1e89f898c7155c2ad943698af327c69188fb0cf2198c6318c8718ae4e8417b4c5798ae29fa631c8fb1a26155c2ad8301286e33aa62bc8fb0aae156c6318ceb0392073413990fb00f6315c6349259190e05ec6514c6391f6344c16485550ab60c046438ced024201ec0a081b318c533b616488fb1a2603d4a328c62993f327c676833314fe27e41a291e7160933b6bb78bac993f5d4c56988fb0b9619e42aa85b90ab6198c17a82f7033a28dc5d0972306662eb42ef97772aca090caa187c7050a2eac4208c9d8bf6189263ecc9d18fa0c0464f4ad38492155c56985570ab609240e6838919d95e0e03e807f063d5d46ba88baaa8af15542ac9456aa07177c3409503253d5e062ab855b285d5dd62ab855907a614c41e854fb897a53eabadcc391882125c61156f583d655e2a30c52d0e493186a308c60ad6f0e7c5a94ad395a628daa57c6872de9518ebad8d06a3cf172c33c833e95a75adc56448fb91f62e6247ec5c10b9616e414f827d01b6191a47dc8fb0b9617042ab855b03de072447e8ad30c8609f406d85990d9a1b446a194691ada10dc2a04d43828a52bc92b4ad391fa1b34368945926da5dd247ec6cd0da2155c2aa92552eae0fdc87e945891f72e6447d86cd0da2155c2ad81ef0392155447e831f15a628dc8f3945919ea0fdc12692550c863432575cb0506d62b22569c6cd0712350a47ec6770aaa1564331807d02960ebc25b48fb97325e0c18e86cd0da2155c2ad81ef039215542dc8a3723ce516467a83f724aa190cbc08aeb11fa23ec56c80811a8a2b4cb868acea3cf0c7436685c10aaa16e42ab946324aa479c32380e52c765e128f3c5550aae495418e86cd0b72479c07183332f0b25549e754638b321b34a318baa91db1b340f7866b0aaa155c331925511da5dd2bc1c5590aaa0ecc36686d10aae156c0f781c9063e052c67a97832f0235a452457838da21b342ac8555076635a456c57818aae5adab1ec9452c7a4f9abbfccdd1856104466c577d996a085465d577b975a5de6b578b04aeef255401985cb0cf2156c2ac833f160a0d244fc810d0146009abbac5c10b721b343234d2d986a349c2088d2cadeb177cb7a4d699ad231e2626cc7d189a05d464d5773928a5dc63e3886121915dbe53f86792d5e0d2c582925313f15db66588cb705a232eabb5c3dd0e795da667c8cd3042e30c2668c1d903b63342bb3c39b096d5d962008516aec719ac331863f0da547be2aa855b006a07948f781b0aec3155c2ac84d507a55d7e9998366a8f351e465d575d83d252cc1fc93c0aeb7319c24b8cfea8c72e642aa8ba10cee155c33192550da20fdc1f994592da22dd4a318b52988f33846868217188d5d666708d1d05ae31e2babc5550aae5d5603c80770b395d4e2ab8ba6aea328dc14389f8ae9f0d7457f574d8aaa156c11581e503615d2e36983f923b55d261fc859cae8f15542ab807708ce1672ba2c3f508e108760f9821ca6271a4cb069312ae870ffc2008b40a3cf038cad2516187ea479a2bcd1b722c215e2ba0cf9f1b5a085c7da51318a2a44c408d573f94560a1c4f6573d96e22d845ce970d169d5cee81c9003042e3792a97c5b72a5d5ce642986d510d55cde2cc859b010152e62db94b8ae6b1acc24384eeacdb1014b36573388aa5a76b4e930fa2da1cbc98792168d63185435895d4a96700d4a5944ef808a012427755778cde55dab98c25f2145247e48f892101014f9618081c084b70c349f2825aa81f58442e2940ea6f34de443855bbab7643ca8fad1f50a0509563038254ae5f182c4e850b58c0607d42f490b4ae5b500442d52d186da4b4296dd2db0169))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac489896f2d3a117407949039256240c0ac88fe920743bc481917310ca4cec48949038a2e30b41ff8902986314b44a54c2f80de01b40c54c2da37a16ccb8549cd82f63bf248cc41129ed15e633d84b689333d347148ef28207254c34a8103093215e441488fe8af31aac3908579263223fa2bcc61d0af21c4447f806d00e2081c85c957c893301bc0368103031627343908931185a1264299853518760d0c48c4499864201bc039849900de003409086cb114130b638e894a9233046c4328731124a2464b778942939b0c84037861d020601ccafc84998a1e1262081c6ab0c3a01bc036810310521c5c1b4818b18760d0c49588e111fe11e415d81590a2b510428a410392621c844a187210e3a040c48c892b129617646aa96230fe6056447f949311c24b1c4924103806a00dc081892b12961a0ca0841039352273434196f32c5227042ea81028e8b13cc3a24c2b8bb25bea24cc06f001a049447f88e1124a12644984c2788ba3ff2612c5e70dae0ffcae982132a11308634792b091530d5c67148a18d664d8224cc11d006600dc2798c8f1d023cc424c96fc910f0ee489b47d180a624da3d4c8f300a623da34ac07300de01c4036891e8af301b400585788b0743dc13d45798a6a02da236c35319c510d62f387a884771a1c91641cb873e42fa05cc5d92305014e34a96a0809f0d940fe85f52905012e1c6806129461f44249938f0775000e05c93b3000617ac21a80531e7a00fc786804f0172000c2f5911b1e06012c6cc8411110e085c31c8f1880a702e431b80038076382c9d981cb00a6013c0258d99000602e401d8e0b007e3c340f185670ad23ccc7818411110e085c78c80d90551014e01f8f0d009a4eca027c0b9007e3c3402793b2809702e401f8f0d2766012c027c5ef0be601360f183ed0b021672025c03b26ca382a001c03b1c1600fc78682731e56098c78c824900960134027805308da43ec7818579042208ec792823d00060b64741815d1dd205cc77e423b8af202e411d8d99042200ec705803f1e1a098c78c8249000201443c74579807e3c3423690fb1e0600ec70582631e3215e410b82151b3205ac792457988da00ec705803f1e1a09cc05c85b7114215e4a8788a88af300fc020857888db00fc7868581276510d6799827587ce5a1a0e5cf3d038f036c21a40b98076382c01f8f0d2766325464980b9038e09bc13a80b1289a174a0e3c0b900ee00fc78693b30b02072a05cd3b3007e3c342c093b3007e3c342368c950076382c05c8c9324f2110a05cc0b9003e007404780910b06071c1e8446d8076382c01f8f0d27663254649826f2a62110c05b443587d210d42364beda7921ddca424a57946e28161ba8a20918b14dca0242818d4e4e6a04bd0890842421202cc235073635a202ac05502ce015456986770cf203fc02c8097189e031c0628bed1989025e0b1805480b300c42ad8559187101565698055046a0e6c33b85cb0b72198c02c80cb1842295c14088c5184a340465a8c831a0e12f4b68815f02ca319ca31824301da4ee404b8a04984b322452b42818cd619dc14084ea94af308402c80cb0182033456980bf046a0e6c33b86790cc633146468c5b1a06356c65f8cf321fa345c180818b029212dc63982f705f2125c66e82d714ad30866108059019a2b4c6128cc4984302fcaf88c20984b05446204c2180b2032c5698bed991232d2140c3e928d1016602c8c3d1886309461380bf02fa05ec61b8c210502110461f80bb01a6099c617405997da2b4c6148cc11842016461f80d3185e32fc6168d271846309411a839b0cee19e4331814f02a20bdc618975b096e30ac17c82d728f9349e5698c29188302fc0c5405998862b4c6148cc118422fb402c8437184a308c07682350736529cbad8c41097a1ff2660c0c7187e2b4c6148cc1184d2fb6569815f18512b4e5f68ad3191251da5f6cad301a202fc6938bed0112329c68481731a750a0621a8280865f1a8c15d832e8503155c2ac82809a4f32245694d0984ce02d2644c3f719112b4e06780d115a6349c681945f1a1152d60678188a6bf0324a4f935da686531297ac3dd224945e60859209296908d66378234a23b5e046784d4d81de1cf26a4c5550aae35226a5c1ef23653526bb1859c9a8f01041ef91fe9a4f033c0648c2e9a4704f40978c9099e3010401f8cf09a2b056495d4cb3827634625f6c0d119652c86590851b17d9315e2aa855718ad33fe0f7911c99df178c1a48ce499b304b4b594cc181ca05ec6438c24991315542ab8c88994b0f7ca944c898c86476a637c5550ab24fc2631c3490dd5127e23b849e8efb1a049ae4235846a31bc9d08c89046a31bc0af877d198130e602192f48efb05bc65241bd82620c040de83170efa1e92462c5570ab2599211ac2351a46345408081db03b233fc17b8cd8846b4d7c6918d15026e231464480ed19de30e411a81051a9a318a11acd231a2a15542ad82c905ae0b4c66c8d27046a06d2677c8c5191203b49af8d491a46345409b80cd18c65d2c0824c6381da00f46a48d231a2a04dc01585570ab21d4c3ac875f224a0f641ee8d4707a612e408f830118c633ba462c8c50eb2348c68a81371a96336465280ef020a0b24a324d4b918a1d646918d15290a3292462d35f1a9a231265fc1df04c645e2462c02b26be352465f8d231a2a) (ReplayFast.packedGroup 6 0x45cc43385190b461bba029c20704f5013e00581ed010100de0058a8e806b1a0c91f957a806700bc20883e124cd003e2db85c70489002e029800b009e01c44a988af11c21aac15d836b001e0c3c183893d0c2a1b34982400f80e2013c457800f11c201b401b8033006a0bcc1a191c1132101c602988fe806f014c47f800f006e01c4959893680e3003c01a803700e2113c49b407190fe01b41a48053126e17ac2c480731285014e67b800e80631a14b2d400f809e22bc038800f050e0a144618053006200d44a5887f0bb208f4b0f835911fd003e007894280e3003c4a1806d11861a14413860122b1003e00788c280db014c4a5400f80a6252c00589530b26014c390800f0bde21fcbb888fc80a70d5c029804f00da01c434680110df617d415488af10fe250c143835700a600c401a8625a052371c10d8fee86af1c741ab4073809e22bc43f828700e5104e0ac847d0a29095630680ab0f1501ce02788af127a23fc47081f704a9014e1ae83570e3a014c027807100e60e044b7950486af002c4a9421fad5244cc4bf4097812e396a037c401227e25fa005c82711de209c005821f1286013c0368071055a182c37e8031006a01bc43f828706ae22a447f88e1070659546dd8fe886af24c402989371286013c0368071055a00d403988c3033e244c239845d1fd501be413800b043e013c0368071055a182c01880350bea56bc8b28241068623fc0f887b311c1018e7f3821b1b71002e005894b00c60d0c00840638e4601bc413860b0826230c031835711fe5954470441380a624dc0378035033e3fec209835d11fd104e41384130d3e162c49e4413856a4dea207c35d002101be037800b129600462f6868d002101be005806f1295087e005894a80df0d9443f40638bda1a4c008c7230df500361a380108017209c477800d00de01b40388073123e002c2fe868325422382008c37311d10036027800d0022216c85488b323162392008c00d001617642fe965b253e1a1400888711022013c01b88b312c6232495996411109004601b8033001a002c69f96c912b50036498800b0bfa0034b648033006e34fc492400d88ba1764a0488708017013c00588bf0c1618944c68913006600dc69f899b187a14a44d4400b8b26209c209887f0016189400688932192216c854918b11e50036006834b118500360f9860b1226189436c87ab22ea218c1ff8821001a103c85f88d1119900363d588630f06244c0f985e5043e067c461400b809e22bc2098913001633dc2f2860b001a227448581f306922362006c6250826244c0058cf7001a21fc340854d0bca319446f85290d460de485b8908801b013c45a888b130e33bc482400b80c6003400580110d321a6a209c033006a104c349870906a6435a384c4130bde189438488ff006e4acc48985e5009e24dc67288ae8e131a4c373806f00da00cc01a803700e201cc1a1960d05e619ec00786cf096e247a209c9130bca104c413888f0e12230a447c88f11fd104e027841306e622ba209c5ef009e23bc20988ac91df0de447048e983ee5cba46cc37313a122661a489d09127233434c88d88c4b1894470488f8bde104a312c04f0c4a22ba413c04f115d1896312918a8fff0acc61b47e78d06179491f90ae8fa31e34b2d47a98bfa0dec9504695873e1ea224ac11b10b611b686e90a92e1d040e74c8ecf0a8a3b4a05cc871102259fa027c04f0172125423689670d2a040c470894311fe252ca1286258f1a1892027c04f092918969358912892b02e434a810310fe23843e884951296223c351913c892b21fc34a806d006200dc0388053126e18944898495073e086c10a8ddb1b7a1c8c15746258172238445488ff020621fcb2a85fd0c4a162c4a147d18d0e1a0c49b80531295189608186030bfa02e44e285838e465c9216fc5fd0c4902e634a810300de01b401a803700e201cc461868b0fa20b7c49b80530b261a3c2b885891296250c15785b70b7e24f405c83690b050b7e43f819f05be252c24ac69500da00d401b807312260e7c8008723126211cc613894285bf21fc0cf854d0d2a040c1a587ab10c6218442d88210f2e42fc470868b0db21a8c1598751092a0b7a3e8c7e7126e1f4448947e7806a00dc61047d18fa2013c4a547d1ae261a523d4d0c90fce42fa34ac7ff0d2a1ea43e888268f531a4401b80331a7e040c47987a911d2164c47288f5138217f4b6488711022188c22e88ee904f1a543ff8827126e164c4a148279126209c49b489382061a8c4a5889306f6453a449c10310da430c39797272192230c447ccf711fd209e08185fd0d2200dc0198d3f006a15c42f9888f110a30f44498481187e2264439845d0e62209a475c03d19b11ffe47587ff0d2923de8b692168fff1ffc94f852d11ed1ffe61f886d253e14b43ff8037006634fc4ce916d243225aa620c681245123ae34a88eb10b642a461fc767020523ae01b80331a7e216c8cc88e911ca486429488ea987b0ffc93648d18a52234261dc03d246d194e32991aa98731174a054699806a00dc34c85eb0ae130de2a691f68ff311f43fc92c4920708647f641038206240c4a94c31a14a48624e0c5d50bbe1764ac289c0985f11f42ec93ee925717643774903806600c46178903068605b2481c9310a5230c4481837f266619bc98c8033006e19ec33384b709e2)) (q (ReplayFast.packedGroup 6 0x2074439870510e621942cf87eb265a1c0a3f5c87323022bb23eac8730e0621cc35196ff15891e5e1ae852e8ef35704ace45278116029a20dc3f708e50b6e36d96b080e324ec3bc894900e225043918011005200ac0b58d6880e3245c494877912921a3436f8071124624bc3f586f90dea244429387d50f2e0b6c48e963b08361a2c46042db86861abc0178235005a00ac23f8f4f0cfa0c3c17082b105b623023f5c95121da24d43f5891092a31c744a891b710e21f5c2938910922f1de429589488ef324bc3bc8d17122e250268bc9110a4e1f5c43185292dd224723bcc92f1252245c4a089110bb200a43bc845d0fae218cb2d864d219d245e6a48593126901c60388935005a24446a48949122e4c5c296891c922f244440d9199243214ac49447eb9a4e4fdc2934071925e34ec4a4807112a21aac38e85931282244429387d323321f6c90c8853125257ec48b4527805200bc68b407180e224743018527125230f4488407189e61fac017802b00e134ee6de89291a7624426eed50d2692214a69dcd3b0a5224726dec9110ef244cc90c4565805a00bc2ef85649a0f1aac36947eba8021faa20dc029005e0ffc2ed841b1a0d349e2eb8d269b7704748c390ea822f599ca9640f781ee045a6dcc68525c935a60b48d8e9a771a0c69d87ed2e293526016802f2a0534ee017802b093d349e016802f0ac5345e22e84169a134fdc85f4d0788f257323bcc029005e179499f45658d021592384c02d007e1de43844d0195e20d1c5354cf783ce0c1a455c0cb03a622acba64cf3a90e0b643ba8cef8eb2001a005c00b22c123b600588ec99cb002cb9b4ce3801642aa205c00b0815336e005956e99b3002c9c04cc180164c02652c00b2be5324e00594268d2f002c34b4c8f8016572a641c00b25f531ce00595e08797002c1e549b1801626c2633c00b2a253196005951e98c7002c8f14c5b80164f62627c00b2535310e0059168987f002c9b94c2780164782610c00b23d12fb600591ea97c3002c8dc4b1780162f82587c00b21b52a3e005918489db002c2764a05801645724e2c00b19b520ee0059106804f002c0134081801602023fdc1d303b640423d0c21713190c561ee83010629012e1ed804a8f13374c10b8ffa8f0b183caf243618dc2585a1a9c00b0cea0b14161820126010c2e5a8835316a619ec185959514450c2e5a8835316a612045a3847f168a0c2c55a435389022d1c23f8b4508ea245435090bb0d0a4a3c535885b06ae0d0c1a986ef0bce27921abc00b25310c2e18581b906ad0c2e1858b4d0c2a1b6c08e866d08ea1aa42c4858516960edc26387f30e5e1e1453583610e3a4a7c5a847858a9a1a24159884886c327141b08af086af0c2c5a683770972274408e84750d52162c2c48b4f16960d5c4e28af10f0a0c34159836114d51e163cf879b0f1220ec4f2933d2d150d5e1bb8249140a1c74366878527262d444f2868111ea239c1598af106ae29aa185c377049212e44e8811d0d5215cc30381bb0ff64b142788c71105a45143d0886f061645341878b532a16591c502cf0d0e223c223fdc1bb0c0e0ddc35487f30ff61fd439787a110de0c34968914d0c9e0acc5788b5314d60d84390871d169e596c5a843618cda45ec25c89d1023a28145118361284227945a782a7050e3c6a502c00b0a220d5448a92990a5d274633b866d0ce61994a1949c586da0aec08e84750d520564a33879b0fe60c24962830f09e2542a470c04111c1243e36d890e93830ddc98149a9808232920dec1d50379267615e931293370d1caef425786e2095a4c8c67b2aed26360168b0e930f1784aec496b80424dba4b3c6832c51258e341970891eb1a0447a48e58b9e2392227c457089d256e37292aa92a70df4502494b87ee35224a1c5e718c524f63439702926f1784ac44007825a001a498c0ef29190d5e15e83568aff078c2bf427b880e09ea492c0d91a11228629988a0923f01e4ba3491389125962485c5352cd9242634992b6920b1a4c95348ff8d264f6a17ac69305e922fe23f88be800700f400148fd8a665cd2087c693021d16d636d85b4862b075c18a48f58dae4b4a479c6db25f123be350927e91d31a0cb1948e58b7e49923f4c6930fd12136342884c820b1b6caeb409b805e528a019c5db2b91001e076810480031044a93874701360004003803291c3034497a44a18822128246fcfdf210605e473548d98e5e430c15a93d70b4a0c9a468c00b0a3a55ba466c5b70b7a112a464c17903023be2461c049008a121c45a48938316224a45fc049008a141445ac6af09d522ce25e9092915f012402284872a4122b679c84211e7922a6033889d80ca062a449c04900863f6471884211fa5223e90c922110a508de11382371115063e0c78bec9117111421f85d2910b08dc113844285f31a4c17c487f89a64afa413c0d721f91ece0a28121024e13849e247838f0637841ef8ddc8f070f741f28dde8eab0864ba64739801652fa384c1d7049a53ca36ac38d07b60e9234dc029019a1ce234cc3e1005e034409d873689f7010427d84f329d5146623f86af0ea9108e2ba86d50845128606494c4893b17fc408958e889f0ff42ff842286af1a4c1a982f4860f051442182fb8d265af2154c69305820bea13dc2090166024a039c45d08ae2c5a038c4a10c9a1272036c7b1239a) (ReplayFast.packedGroup 6 0x11f44734d558bb6502241ccb0310722b1a197c159065d17ce2aa85f30ba5226644c84791aaa046c436885b0e0a466499b48998dfa0da41bd8375251a046c34f886310422a9c56191af2172162452989df128a2b023cfc1f5113110a68e4918a84b702ac306830d04b61e7c2d984288017010c005426ba272150413582670e2d41ae1f793aca0c304e409e813f1d2940462e485c1089540062b7951b28553fae06b90e9088255d2132c56f294219f423f94908443064413283f30ade446ca528220879f0f3c9418483096d3fa625e80ed0ff93f9e0a8850e939b1b5cb12449182e227320cac5550ae2576c010819509213f4e7088f4702ea3b6a7cfc4f321b25b227bcc4f32db25b22163c01d058d3ce60cc81c8986f0e5c61b83d29e6f04dc09d8e6e9e5f3c5479b8f2f1cfe033c02083db1a993cce29c907a9e63542c25b4adf8d461a7c3508ade9e1b15147c54e5b856a396a6cfcf791ef610446cf4a0188ba2802784c3e50a053c0e2a28ed09de703640404ed39da6362c0658eaa9da703340698d849d7f3c1471a81751f3d3ae674d8e9102de3a12384c1d7060a1c22759c50d279a049274ccfbd20ae151482a4e838d3e4922163c01b058d396e1598aae9c530dbc32a4de185661a8c3c04dd182b257dc98e4dbd808e078c040483785660a0224fc477106e127a6d9c04311993426b54839f1a11363e0fa9662878b0f341e292549ad334fc13a851892073744481821504363712481c9031b652cce05587068edf1dbc84e4a4d949a115c5204a678d0e158252fca6706de297a500c45714012c468308ebf092e41aa585c6af2d852c1e0398b11166501ce0398b0b08b22c1a69dc4a92bdd30de0118025058d304677481751c3d2ff603f807b0a1d2ede13891770ba52ed62d1864d0a252cae928835504164dc2572c685068e4cd239ac37502b21cd2565c2bf03612a96487880895433cfc9a78fda95370aec968815915352a7622b96e09537519c3cd4a9983b647fa205c409081521762a4885d0ddd2a5e03a831e952b181caee462b8bb611743154a89a85209d436884b687530ea428584b6950f18044174a858fb21052541c39f24564c5a2d8c68b056a16c250dc07d2571282e6c784111da1236e0b58165119736b47e684111fb51f460f481ef05f11d0e233829f01622334323456586be47ea253c681244d0ae62ed845d2d310ade15b852d05722eb2167c5e527da486215cc2b9056e11fc2968529171e2d4c90c917310ca2b2408e853d13a20b3a185c16506ad0b3e7a2929f0e4a0b362c98ba0857311fc5c182b788fe14a469d830b056e0ae43508a83244a2a5215cc2b7061614a4539847508fe34ec18582b721761a0416693dd05722a642c98a96859b11d4947885b11962a1c2c98a890bb21bbc1a183571a010ae623a8d3b251e216c85d868106160adc33d85e5187a4f748a886ef0c161c0c1a183690572236c5528a1906ae555c8f942b98b26286c9998a6723a6297a15bcd3b0a5214b4608847f08ea0adc15c869f0d420b349128bb70b122ed2166cbfd0b122fea15cc68521760ae416582cd2452218442d90a90dfe169c42582b315ca164c57142cd977a164c5df42cb8fa25b2215cc68505950ade69d868508fe11d4294929f10b642a415b96c905720b2e85d8b76857314a423f8d691a750ade69d8a850a5214b460884a308fe120c25384751ad21a1485d88f505720ad415b929f10c620842b288610bbe1a14b56877d128a0b3416782cb153605ac0b2874316560d6450547438b16533c54e8ecd1b1e3a6c7488041071a0324a3f80870e852a76366863f1d2a3ae42a28eb695373b043668eb2950b0c2c69d852908fe11d454242cd859a30da542cb7915962a6c542971b187a1a042fe8a9d0b262a82565c6852e362e12185c30b1a7614a45c2893316922afc8a891d315f60d541ab430b9a7611fc23a85290616192435186a1159648a442d9199242e2b6a6b4c6a116ee48945a2430b8cf634ec294830b1ad22e2c5a385930bca2e1c340929f25fa216c1b490a90dfe182c5159333157a474c57c4d6988ea42ec340867b094e35a46a4835f254a4544560956123a636f26b4c47521761a04947885b0cda35242f291510dde1bfc8db83430bf235a46de83572baa24fa6decb010b262bf26b4d1d30692277a6a4cb4f0b262d2a185cd3b094e19ec23a852d0bb2352494793dd2176216c34086ef068635a418589e506922bc26b4d2a51695352669d85291a9211fc29496c916ed35262fe85d910e22044b494d3b8a5a2d44294852d08ea34ec8b99217171934ee23f852d10e62e0435087030dfe46dc2fc852d174a0da4336867b0a5a575450f8c4f0681349e10a82d113ad345e17581ae95df085ca404aed81da52324a8c0c128fd252601480cb2249250606694c492770cfc9df8679058a330246cc34711b124d65148537144924be38e921e8b5716ac2d3963e9253530c0924923a98e10449d7491d969e0a1c51149178aaa1a3c33e4911a516167a460d6070b3d1f562cf87030e0a45cc99c47b186e64b8a32ac6a30b3e45cc36c84790a2616ac2d7914d2d8e21b22cfc7d50b3e23041a1887323021ec432a858b2e9d23062cf88732dfe004440e8ac48fd7196c194459f90e65bfc43287eb11821c0c38286490b3e1ba42c58aee918321cc40e47eb90e6))) (q (q (ReplayFast.packedGroup 6 0x442c6de952d0256225c4f8877d13c627fc5068a0f140642dcb4d4897851a225c4528d7182161d643ad87490f4e0c647db8dcb1ede2bbc7f848a59d2e3a340b98ec2912f0a3c1468d7d239200b410b889702161d643ad91250f4e010418c8dc8912f361c6bf817f1ae1224633c82850b12159c1d58f391b1631940218065117e44b488585d1009254b46ca48899122222445282cf112d365649f8933122a249cb9c891a9b170824906827c815b0d341b180ac869b1b2c310811505e647ec33d85290a5a07a40ce82bf0cf219bc33a8a4d0592124c96e83f30ade4004a158275294a16741088019071615cc1a680750e4a551c30a93c105f605b427580e501ae54b46be82491b16365409c813720a10d361f986210b3a15cc10894a504ea442c040812b0e4a551c30a8249278205b40a184eb1b2a0d342238d7da3d226a622e845716b50d36388853b083e26a408587530eb21f243c98d7d00be076c1de90411eda0d348234d7d81a60a424d4c0d3135235f4725c1db0f4535f6745817d1d691e8e3d18290935339dc6be8e811cfa39e40ed802913521d1a6cac249209a543c1398d8b02161d643ad87490f4e365472581db0631362e75b8e8d1b16076c8f8504d8e2214ec20f8d5f02161d4c3ac875b0f921e4c3d3904d0522032c18c8dcaa09b017c0ed83bd20993656772974d1b29357e6af8e7e949b1b348f54a398c4228e45268a3aa3ef03147164f2f91d63be477281351e5d28068fb8a0113c947de3108287123a115c51242298d9608a28f5c16b0d961884114c11505e647ec33d852d0cea07a433c92dd0ade0fcc80094a50b3a08a411c85d30c2a1c928f4cb512d5a2d2a8f1c69325ba31bc33e51e18a5a1c9437086ab0d9e053c8b2812087cf01241f38080a3a7034c8e488eb051a43dc4f751c988b6117c5a451c19b2e46e670d918782ea3b928c2c5451e114596349801518de4f12739c04722c939c6085800702723d0a3d0cd7d1ce21e847395179818a032c6b9411f81da047a8bac9f1050e28ba73cce6d1cf21d546be47df8cda1f7c15b5169810a436a8b2cc65004e0644880516182ea36628afce7b02161d648928949018a35ca73dc139025a3bea685ce7b1a1637aa73dc17502f239ea8aed431019e456409a88eb1a9a3baa8acce8502ea37da89fcd971c1d44f6ab180a309d944de4f78287145903e609a810b01f252d2809c13522f137ce06d908498bb039462e4d6784e64e4a62ec473210a31726afce8d02fa3b0a68dd4e50249342e0bb8df2992b09cc1c04699a4121a6263bd45128aa31761fa84b6988b19ec8fe812902424b744c88a1b2246319c22649738286227647f81208cc3039450d818a8b9f021c86d44ef828652ea123c137048e042a1d0c137277a042a002c135293e35343ac80050f860e82001d013000502b631087248007000c6648d5f0a8a359a001c6730cc2173c809800300d601e403e807f23665b42001cd6f0dbe1b8439285c309de404c89b859b0b161b342e784931abe19cc2e686611ace342c68d83e501a6076c09f80ad028605240018c9518ee12dc015913500c2111ca6a8972815b342c68d81db01a61b842e685c30dca2274040949b01ae31142268c5d005202141ea803b0e5a25cc3a78421015a092412883871a8144de37086df220f190439250138d9635ba334c151299113be27796010dbe1b8439290130ce619a433086cb09ca162c89196d10b9f1b8c36f852e89df441c339866909de35bc0af913d226e0d0c37086750b9e16ec36f87250d9a166c88c949b04864da289ed10723a144de339866907f20fb427251338926532a809d013220f19cc334814302a213a2809c5cd0b8652ec2264ff987c2537a7a6c3e1071a248a7a5c69305d219f2778d01303a6409236ad3a70da93b8650d8120869b573c191875b0f6e0d326ddc6a11b75389e1628990922311e44884e178d6a13aa6fdc0251ff1375e7138f4b02f63bc26dbcee11e9a05d470b4db186ee28826cbcd9702fe05cc0be8dfa9b2f12640b8816f1c0512466c6849102de382a3bcc1f70ef136367a984911c611c266cb8dc31b1a36dc6d88dd7025a1c22881d0fd0316054436950f788ba2792783c1d303b63c1a86dd15f0131400e09b873c9c97392c0bd8f6e872719f471583928f13400c3c4814f0e3a1aac346818b26da057c0b1816500f201dc03280d70df643b400885b70b7a16fc38b809324aa1a3437d85f50b7e16f42db90ed288e07e41c0827d22361604881867b209f0e6463250038a5a1c7480147898e3a1aac34686d30f1212a4801c16521da4fca766ce6520fa05fc7c54db583b2076c7f74d2787c200023c4c71d0d1a1aac369815124b61b7c0c591d102ca14b40af816300ee019405f80e501ae1bec87680111fce16dc2dc85bd0b7e17d42ce84b9233e024c26884c9099e0e649e08c6503ba0664a148249200618943c4904f1d9a374c6e68d271b69413e71a8e4f1a4e394a766c08501321d1ca99875720ca413c76689311f091e266e38e45206a3da4a99947e8c4b18949088788a00740e480190551a4e41a286bcdf71d2205ec74250bf8d0e55ca85bc3ff107e45b48de4a8783ee2a1a3c0c5ab0f01096e0dd83b904b542ae2f381f30dae100430690ab103e202c43191d90c9a4bca855c6570c965062852c8412d3542161f7847291cf) (ReplayFast.packedGroup 6 0x31dc04581fd014a44b46a5408b815a4d94045838f0722112a132c0710d7e1b4496e8c6f022a01b434d826d117e09940b682ef80e20c740f786d125ba0fcc040839b022a14b431080a50142400490191010efa31941d5917484cb01c418e81ef0da24b741f9826d117e020403686bf18de1a6c142869305de07f4052823d048616ec13242ef84da01b403886bf0da24b74637869b022a07bc8009101055205b4038831d03de1b4496e83f3117e020435f80a118ca0e3c93a426d80da01c435f86d125ba31bc34d890507e61a4c08a8529063a07bc142862104da1e8440c823d0ade0bbc0d292550b862a2240cd2dd07e614a40f781150d26124c63b80a51a8620ec29e87e9a12e3b5c7a2909f213a0f747f447a1a0020aa40928a0c8d370a1408a82c905d60b840b58e2b18f633346248879195e033c6298087268909b635f86d125ba0fcc08a8529063a07bc142826d2c9a49543d38819010109b608a816d022a400488086750a5a02b4637890507e60a143498c7726ca09b42ce8f39075609e4888808a84db0fcc2c4861904ea529422593c10ba614e413688de89034a4c358848108fe19ecad884ed04f614ea147c3ff1be901c614784a300e103e630e869b04fa1e849c6407180e2059407c47d1acba31923d1c5c3278103e6038835f051e5ad403681150592124c31080f90a1a3d3c35e8a0f0fa20afc93987e90f46280630d93048fd35d441c189532096224476342e7850a2804b9d89e6851b24744f240f980e20a3c1fc96b500da14b408a82c9092618842868f4f0d7a283c3e886791d660a3430e92350e2e14a4254816b0a7609ec3f4836905ce0ac41af82c901f11fa62398431085a0194827428d822a01b47a7849305921fa2138c0b101d103e61428271051a5d0475c973b01f247248e9845d276e366a3e8c6bd07f21f449ce89170b39022e293808b00ca3192507cc7b1122347a038c07100da3d3c47f91fb051e1434092866f2d6a14a4506877387021dca506c3830a7a24a67a28f8f02fa420a3fdc8b1050e220a3f4c5290a7a41644488ed68f4718842348a0120aa3b443fd82468ee71c5cb1a96a480e301b47a788ff23f60a3c28681250c42045417981e90cde0fe434982c909260924494859d25d201c433081632206035c05f87a321ae0a341238f2323a64152038c06d23f61fa47a78621051e0454179861d0d260fe40f489290b3a3ce447f856925d2143409286790cea0b240b68c7726ca149c05f943121ae01c4902858f0ee604dc0ea91c9224d24a68fd866f00da09247a788ff051e1434092811505e607a415f83f90592124c2c487a70362020410880bf014a24a406b87a38f46280e75d8f231b9a45a472747a383b61e8c44489ff82623a12494c11502d9225ea5887469113076c09b87a28fd301b47a788ff23f60a3c28681250c42045417981e9057e19bc1fc96b5050a124c3f4859d25d214a4444861f08d214e484e8f4523a63b5a444c06d051e0454179869307f20a14b5a91fb0cde0afc28687e91112440c1c280d72ca5222608a888902d922460ed824691131884147811505e60fe40f482852d6a47ec33782bf0a1a1fa42ce92e926ca0e1492547e983d204542c486190f4e06c404087e9103302940b647e9870a035c99047a78c325752384cfc71f0205c472c458f9f163f6c0b78f3e869b19bc30c95d50792319cb5f428f80da045434986d31e6219bc17c91fb0fa20d7c8004271868659ac4f091e513d901b636686cb00d902b62b385f680db0d341af83630686188429480ad0dc209c417386b723c611fc0369203051e27944f682cf13d50a3e3108287123a28ac1678a2880db0d3413882e7015a1b8431081150d6e478c23f8485090619dc0f4852906be0d8c1a196b5050a1a4c30e81651c561a6c03688890f4206c44f881930fd209f42c789ff141a283c5098a07037b0ae4a44921880db0a1433b8483090a1a6c30e824908fe1adc0f4819d0dc21a4c2498621051a0a3c03680430e1227442c794cf0f4206c42ce91e9031a0f641fb81bd08ba2e5c3f48b90837b3cbc0de47a18ad206a46c580268b1f163c2c485850bee110c1e747098086023c0c984ec80db187423f847504f209f438881f1032608244e884ed09222404471892d129e01b440c469ba236162487d41bd9d6e39fc0de8ea484e30d341b1852906be0d0c08a82c905f219ec96e839b112e22442cb8a03022a0be433c86210cf60d341af8363068614a496e839b112e22442cb85f7015a1b8430e83f3294a174c13a8077221616440f181cf00f601a40b282c1149a0a141648493051e01c449482710242357c8e4869b20c21c2410b8ff302763e6a34dc69b02161d643ad91250f4e010401f8319201d1a6e3d08bcd007a1a6c10b87a706323a726afcd5f13c635c25e6c7a11afe05bc6c049e3826a39ea494c61d05820454164849304f21c4462295451b1a124409d83192956229244bc621226e480c2ec86ef10c61f5c49489e5112e27b2494c621050e2474515889788ba5452448c621069a045417c867b25ba0fcc1cd8165058219e433780ad0dc214a41af83632d6a293414282c9092618744488275294a16742fb85850ba609b4137889700ea03a4234892913c6280e4f8877d2cd5278e1468d971b6e22941238f4902ee3b72452cded1d0e05d47364897979a)) (q (ReplayFast.packedGroup 6 0x14b43108725069a07b41af8c9f214255c4507830b0f861c4424891b88f873d44716817b1df10d3629686210e4a07b41af8c9f214255c408a87c3141e282c68587110699282e6f78e8702f639ba3e1c1090a5a188439281ed06be0a9c1248c9f214255c408a87b709261f0c5058a0f8dc20bea505c2c90eb6042c3ae8803141646146cb8ee702ee3df2505d13f0ad636446ce817d1b4d1f0e084852d0c421c940f6835f193e4284ab886e10592124c38882fb0eb6042c3ae88031b1a46142488ee702ea38723dbc16b2a760bca185d1c106151d6e09b8135025a3bba34dcd0f1a1a19f2084c62102121a4c08a806d09463174365862107ea11cc06d93ad00e106a63e181a8864705bc6c941098da204240b18165095201b408a83230d960d468149039204a40bc7588dc71ed224c4066841126b90c8e67681098da204220c6cde5279e3992084c4a902124acc1af82110a5a01b408a82c909261884b5a91fb11fe0bcc33781ab07f21b2c2ce8505201a04940c6832306a23ac42dd86bf0eb21d2481c8a0f1b8d0d467d78fad1d263694a4793430d350c8e36583f906be02941718dbd0102442448086b1071240a47b48323205906360ce8211045a237c2508a03031a1edc1a8875b1e7e45a473247b79d92282c8f4475b8276042c3ac874906a20e9ea478099010a39721a8c13b02161d6c3db83a71ba65ab41a8418d9c6636b4042818c941f1b3c04f48df80863bca250c0bf018e010c0404109821201b408a86cb1d62042403684a90d96237c1648493141e04d408587590e921b2c81c8f691b8e12848174a0f8d963ed246fc06d26ca01c246dc56b02e23d8a464ce7502de3a223e1c7110551042631081ed2d720454084816c874f04d408587590f86376c6f283e10d9e0e9a44bcfbd1b5a3f6c71981370e9f15ac08546cf88ba404a34dd39702163cdc777456b8ea61d643a787490d3615aa084c62103da55c4b5c811511b61b3c08a883b0d9e12a41648493112e03bc08487590e92246446448979eaa237c09a889691b71884ab896b909521b2c46d883a941b28340b8816f1bd52836737817b1bdd236e36582c90926236c09a810b0eb21d2448cc8df02e2399472e84a11af5237e7c58da31c4224647c148db8d960b242498dad1f7a3f347ed8f55010e04dc44b94c6919336b446d89411fb521e66cb8db702f205dc6fc483b9d3637dc0b88e90903336146e18d931fd236fa3f4d1112a460e023e8c0c1019a39023d1d397021604e478b47a183ca07ac17946bfa72e042c09b8f108d37115ca7b45bb8b7603240688dc08b7736940668fae89032a3c86f426584ca388c0608da4818f120406385ba86170c2c71640c7819a031c6b945bb9b5203047164481819203440618d76879f0e4c1d5c3ab02ea05bc71043ab9dd605c470643939eaa38cc0bd8efe869b1244452430b91923f0a177ce6502ea3cfa173c13b025e39da171c04301aa0202154c4911fa509c69ad93591c81099606480c31ae906a66cb8fd281f33ac478d8dc721b6021472240a195fe2bcc4358af681173eac0b88e3e80e339147da81711ed101b608a86930c420a14036807103de1afc368808b01420d7c0b1823d2ac20b8c0d681a501f24e4c0d4847f056e28041328079220509962ce83cf2a8d06a696e91e307e609d43d140f982c607f412185b70b7216ec2de912d0cfa13b441380928143022c03886d10a521afc03681150d2602843fd80f9096e34fc15b830b0ee503e6310806d00e2028489b808b02c6059435f81ef050a04543498c6f094a4ed4800890518ba18941c090f71d990286045816500e21b4435f81ef00da0a1408a8693014212dc00a86730cf619dc24182b72202440c413806501f10286045816302ca01c436885290d7e0c740f7806d022a1a4c249862118de12949da900118ba44041548675014222fc18384eb071e09b413d8c6481430afc3498125014248d4881853b00ca09ec54787d081431a4c050858927e209d41a68264814344d4881853d01ca1124132408b822a02841af816d00e2022c33d811501420d7c880806d0a520bbc0d281a9272611fc35f913d2ac21ac45008d94835311fc142861d246a07f429d912d09da028c13d418d9b5a3a6c86d8efe81430bbc03886bf00da14b4310818d240644dc2ec80a106860d54175816b0dde2804431846910225a6c17340a18c4214b4038818d24061fec045867b063a07bc08a9101033a5ab48ba85950352020427680a102d9063604584a505de01c4242831d08fe049424186770cf619cc29481ef00da14b414281150d260b2431092350a760e4c175816b0902120c23f94cf04f63a7c33b86730da207bc1428493031a09c41d592550bee01ac1ec84ed040a222c75f943103ae45748af8e9a875716542b88db30101063624983f708e654642ce80650aba06321c9d10102da4d9407c80132cc10636276818d1d7e075c0d187750eb239c48ac8e9a85df0adc04542658a721fa2045c0710da21afc18e806d0d264b7463782650dc20e4c160808b243e49d4136c3f3071e09d42c483d0811701c435f86930da24b74637811504ca1b841c982bf05c224141f981ef00da0a14310808b14020f3caa3859d1b2a33640b687fb05dd022e35f86930da24b7463781150dc20e4c1708529063a14b430e92350a7605b463781150d26) (q (ReplayFast.packedGroup 6 0x3ed406881ea813f01c400a852d0c4213bc39280150c42027c063806d02163ebc7b190370e2205cc815410b818e042403681150592124c0aa85bb02163a4c744817304f1042e0d483e50272042c3ac875d0e92200c1a691850a06098c6d241a99f623d946e186cf26bd055608480710dc21aac8b280150086035404491eb063a0c6c040812508fe06a2038c015018e042403681150d26124c31080710646055415b92dd207a3ac478d903907ca03b47f487fd206a12e454f903e82ab04243108693022a0054038832302aa035c3559102864711a406d9085086e1f7c25b415580e2005406381090a5201b408a8493207a3ed47588f1b20720f942a280ed09fa12e425e903f206a110429d405b80b647fa056c0ad1ed101c6310801528c201c404fc0db083501c600a80c7021201b408a862102aa05940b180711d5a3aac6c28ed31d120f94043882701ae010c08a91fb05e619ec0f492dd23664004a15856f2886084400f838b071e15cc04c80b71d521d1c20f87bb077901c60aa8015104e124c164806d018e04243d1801501ae058c0b286ab0086045431091fb05e619ec0f492dd23664004a15856f0256510c108801f071e02d430a858500e209cc04f8f631e2a05f4815409f8eba200c3ac8749019a51fc04f8f6508ba3c220aac6ab0dc20054063810900da0454164849302aa16ec1d483e70f461d643ae87491006278c19143e791923a4a1d4cfaf1ec605bc78a4323869a0c8ca62845d1e123ec40b78f1686470c8c6d2434d9eca46147a34155808604540b580d501124d940aa831d063602040d48483090a39cc89e41a9822a1a4c8f183a918c9055608a91fb05e6055433d81ab23664b7200ac1150d26188400a83e7028606a4a1f8c5c835306a400a8163018e042403681150592124c1a6903d20723ac47228f691b8e04e4085856b02fe09241c4902c869b0f9c0d4801502c6031c084806d022a0b2424986e1207a40e47588d0d286239147b48dc707ca04e4066810b0ad60d3412481cf02fe40b418396b507010bee17d8f5f03023b6a1f3c1a9018e01b41e5ce451ed205ec78d41a9802a059431094610352050c8f0889c85f705fc0bd8f1283530054310866100da031c00a81630c4204240b286cd0351098e22e894083530454164849323f60bcc33d82bf03d24b741f9942b200215bc1c782110b3a551c30a93210e2201c43e881a90e8e1d5c35f8eae835351fc04c80851c2101c63c18818802b0054063806d00e102b67da816f1e35005631080ad1436042408a869304c612dc00a847f024a06a213cceaf0e223a9a131c0ad0352188429694571436283c39241a98c4214b40d48724815b042408a806d018e0b2424980ad04c506a603680c7035102b63498109022a02b425b82b7018e01b434984b708fe27440d440ad80da031c08481150592124c056826384e240f47da90391d6207ae2a29012815b07ac08a80ad02d908a62a2903a815b0e6c11a84a50d26188429687250dc21aac33e82bf0582031c0f580e900da042408a82c909260fcc0d480ad03c650dc6de8581038a15cc2c4812b04920ebc1c581290972098c08582291f5e370446d8e4084c73a4c74481711be108a6015810b0ea61d743e48803045215948c2805f077e40c2114cda50ad6388a056c06d018e02b41cd8235094a188429687250d261b84355867d04f224140d482c10252530c1148faf1ec605c472042298c4228e458383710117022c7af40ad873608d425286930c4214b439286e10d5619f408482e107e60afc16080c703d603a408a8711015a50dc6de858102aa264409440ad8c4214b4392870f0e220d7c1cd8235094a1a4c37086ab0cfa02b448280c700da06a402282bf05820e040948c451b160f2c28c41eb873608d4310852d0e4a1b84063806d02d608a418e82fb0351031e063936d018e07ac08481150c420f9c06c9571055a0d7c0b68263008614a408a88e1046644f444b92dc87cf031c08a862107ce1d3c3d096f48e9f0f9c08a86210e9e0a9c3d0c35f02d91d3e48c83e70f42031c0f581090a52045434982c909261884124874f141612dc336847f056e45ecb5296370a76098412e8a0d05d605b2506c1152202066c1af82af04f601942764a0b8d26129463794d68e9f33346248c7b026a317c3a78d6292330f9c063811505c205b21f3c7a1018e07ac08481150d260b2424986212a76037cb5c88e1042219ec96e8c7707e6350c18e83e71b7a246475f91591ce21d643ba9347240924667ea8fcf1dfe3f747f48e9a914b283445248e182d654ec88047a18d9a031a2b2c75d10061d648c288e11cbe15ac6ef40c78c421a4c08a80c702ca47ec33d810925ba19e4337867505e61e84071852d24e20ab497482750aca1b4a44bc6790cea010c12f8c672b41030606680c11cc91596392861d07e608849e0434d805651d2063c109022a1a4c31080c720d64eb425b807f0cf61594abc40c782121a4c1a680c723f61ede33786d2818f04241a68621022a1edc1af80c7107707b4ab840c7818e3e2c7ed845b82e23992063c83b2862031c31082a704920b24249802b112e04d408587590e92246422d9125039e1a4c369866f20020be222dc3e508b639a4a7b8de6869b042429681150c421c9437086ab069a47ec17986790cf64b741f9856f0442476c13a930c869b) (ReplayFast.packedGroup 6 0x4bdc19892350d561dca501c0010d9648cc2e086210b8e16dc94986ab0dc2059434884a30cfa12a4285850d2be2474403b8243250e15c42ce4a01988a3eca48cd71f1f8123ee13a94a50895096e1bb825a91c301dc18f47fd8d5628023e1c12d026e3c8a2e7cb9716b62e144b18b6a81f303e480543d39f9a36b47da8f5507a63fe21a8c6630cf219dc5f642e391f63132131c0cf22f1042e131810a85231f0c1488171230d0a4670d816f1c1108de017802d1ff903fe3469308800303fc87195f100021b2c148868d26120fe4287814d02da4d9411b429181fe0a440a683f90a1d0a4600080ff0a5e14d487195f10d9631bc9bf85ce81ff14a429d861b0d561b2cb1b850b0c4212b4000835102da514428684a90dc21ff4021843f08824d4c04480d505c609cc9b2804f0492073c10892bf01fe01b411c8e9f0b1e4afc05686d101a606a414847fd86a208da2e7d2bf079d12ae4f7834b14e90d4625484ad02c6188425584a318ba143428586ab0a52042400086cb0a5a124c37095f10a7652f48e88077017e186c54092bf0cfa1b441a885cf14061ff411e93950b1224623fec7fd1052238248cca0b0896452461b48e1923223822e7d0691e7e37947c58ed10432173a501ce530f2b3c9c2b4c17b1eed1266034804e887739947c5817b1e7d0c8e1339138862b037c02742ad84d63d5477f817d1f8d09ae1358f8102ee3baa135c17324ed08de95f86cb079d08ae21f9730800305a400042239a9e0c8c0b8816f1c09000600086ab0d96088cacb963717fa08ac29787970df208dc370843f0fd108de36592bf02ca0f3a111c00121c62ff463d86ab0d96188429d851f046e09ac0b586e1055e0ab411882230c3a024c95f80ff0ba508de0b2862108d21b2c11b92bf0b1d0bbe1778fda846f00040b2862108d205ac241853b0d962ff4115851f0a3a438c35586e1257e0f3c05d80b722f6187400f808f0e2e52dcad685d304e601b41fc86d127964f040d482c70ad20b2411b80ad05ce3bac7b98f851eba0c547ad42e7893205bc7838d9b1ff23cd2115c6210aae1554ba440f9807e12646e3902f204a3da40ea8ff880031aac365862101f2042400082a722f6357a0cccfd3033205c40b78dfc8333388c0bd8eec8003042435586cb194e565cb1b80f90a1a142c34884930dc218840cc843708824d94a5e8483094614b41b3917b06624afc33e8917273a322c2ad8235039a167436881cf035210ec1f08897000231f4614875b1845066608486ab0d96329cacb963701f2142c34886e10c4208ac251852d033219f211bcfbd1eaa5d047d48f9d031e3a6a115ca81123e11ca0ccc33106cd03e628586910d561b2c370862106b2329cacb861b2c6e03e411893ad095208ac54092590086036463140f98d561b2c65395972c6e0424108850d0a161b840b284a902d603e402184370882066495f82371ac6092405882730102073ca2384830f2a0b9c79f816f1f151e560368499035202b4148d1c90f2906662dc85cb28ca090207cc16b0946329c0b286ab0d96565cb1b861b06b20424108850d0a161a4424986e10c42359495f867d1ac609240fe912d04fa09ec1d48199004e03ac6858473017e52a40d488a5020e1d643c980f90522280a6b2ca8120b611ca6b1c3590d561b2c65395970ee5329e294853a88773234662816f194d08ae111822b0ba64ac421d8381052e09849e0429183b60a426afc52d06cd26a64d48b4108b22d224a0d3bf128135367e18ef902fa3d4268fcfab02fa3d1a685cdbd04e603a2666d12f0a492b2e88c8acb05e503fe33c867701fd32be0ff89c4993f319488c4c9998d251b263dc06b00ce143a63bd0e32be131beaf8816c98cf14942974c5f87e2560a629c041007a3bda624c4050a5d311678c816f1ecd2f361188c9882ab055433c916a82ab0554ac0950e951307b446f4a819aca4042526c13b224d077e0ef8f38942716e42e58244941f089411985d2941b43ec9d14a0b8b7a4b2235fc5b72c5d06a60d486be940b0fac1ea498d85ae26324f1c1fd253926ae2a6854f18392506acd81c49233117489b48e194d61e0c1a589e491b70db46d848c98c3a09f244eca8f0895225e55a845d157d21e6529834b13bd206648d8459126508e611c94f48ffb47cc3c147df944a0a1c4f347d1804e13b41cc47a382e23e223a7c7a30e9e3af416b8ff68f471d3c16982d11d411e86b3a8b908f072d4422e8b9685cf0b9c74b475b826a35323a7cff11d6e0b64821470b808200fc01d8e388d9f4dd40f2822b250e19f224cc02b005e00a46c441e183c23ce2241c49909051afe3ad8e6f02623a522ddc5bb02e605bc78945bb9ebe05dc76d456b8c422a2c22c8a808acb0e6c11a94a52509126606785ba890716ec06980cb1b510f9e015802d0052360a123c879048d0f461d483d087a7076c0e98fa281ff03fc50243a98ab226aa1a6cf8902de3cf2191ce1902ea3b8a173cfa51f6e3d440c78f9884f31134138c44908060f4a063c02f01a2031a036c03d00d9098e0678270848f12646cb8e0f03023b62085c10b04e107ae0b781771efd06a609a82e682ab1b8438583310cf9042e06991f6818f0f848ff409f83b60b4c123407183b20b5c123406d808200fc785401580e200542778109002a027c3108693022a0c8c063806d0592124c81e8eb12072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca424a850509e236145b586af090e24146648b7316aa29bc5908b429b0b2ca42828b6b092a2ca496084f106861414629caf508da204c8658b55217a2d0a5dac5e508aa2172594c4950a562ca4282834317322e5c3418b49199217945ad86eb10b642a49758abe96532ed424a848716521414357834309e233246298d850236216c8548767236e162c5614d85920a29f45a88b6306b227dc6848d638b262e7a629cc530236218c42d88650fc242a4236873115e64aa45784c5396062d8c5a884550a8e11b44094bb596520b362828343175a1a0c6648b5316ca179422a86eb10c61f5c4c382cc892b2ca42828495176a314c1ae850516d214145b9858b16de358c5a14c53892a0d742828495176a314c1a18b8d0236216c8548d838ece2af2629c505165212545da83431132162c5d28aeb16a12ed65ba834306ba2ed224acb290a0a314c24a8d831afa162c1a18d7595ea35d45b74d838a0a2da42828d8195ea1cd45b94d7f95f62e4c6bac6031d0512565948c53092a35d46bec58b15f22e241ba918110da430c1b1836514e635de9f389ec9aeb2ca462984f10b2658c46b9caf1237e2bf26a2c34311322e5a24ac3431a8a2be424a8b8c9a8b0d0c44c8a1f11822d42629c50516ea2ca428485051ae617b462989551a8a2d92629cb990b26314c5d04d7386862ed65d68b8f0fce2d4a377c6ef176a1bb26b8c6d90d3e49848db4aeb8c062baa6b1d151236d35163658d4519c9317e18d808098a72dd4b868b529763180cb8e4b298a0a012c2788b1306ba2632590c68525012c4e282804b09e22634295850500960d0c5d58b2113932c045c58b4f06ea23024c6ccc916e22ea45ca8b61169e1a0c94048d788f22ec485d48cda436046a367c5df001915c62ef89f089332ca458443a996262cb2130d3792301012e02582610aaa155c310850723b5097e897825e8727235c5cc4261872614b41c986f50c42012c1c983650dbe1abc3468507054e42841b1835d131a0ea454484990c3e24bc4e484c909a6133c36788cd0896317c2b88261048d272630f85070d5e2a2422489c9089a01241e685d1009e0e1403b8f3905051266310804b07260d94357868d0dbe0a9c24c82c789920b1c26844998c42012c1c983650a0e1a341d490a118a50ea685080e3093249c2130c365054e09848ed42c786c60d7436f86f90a5614fc30e871707520974163840c98df33b41e743938a0a3324282839298a7314c6b1439380961884297848707261b0c39286b30a6623f40aa85070a12318c20585c506ce543c14b83808727012c676898d18de134c1c94c6f931a26a484e41df8c3a081c0ef828287cf0f9c6378459176535962848507009d09a633386932ebd098613482610b09318e2438524988f05cc841498d8c42522c025425d84ba09a42e9418f8a1200da025c621009619dc2e4818f0dea1c94282960f0a5d2446bac946c831f1884025944507f25d5c6de85550b825d74368816902d6347467a8ce1195a31e4623818e8097059402543e788ba31ba128cfe3049a094471e43d387a60f9c0be817f1c190f9e71081811dd50f4e72c8f2d02f63e0217dc2fb18c50e4e4d4858e85cf0e341ed83be84d73a147918f351e0a3c3c1f0898c80971b1c02585090a0a09ac29786df2d7909ae37196bc83532d1c5a98b4315e203e60ac89108097012c310949901b61b2c1c9404b809605a436886cb0a120fe42c78109015a0f3c267826b0086020407c835d1352487c9b140f98d961b440b485050212133c056826b0d8e1abc297953d0a663592025c16902d607a41f385050b2e4fcc0f181cf09061b440d486cb0a120fe42c780f90212133c03683d305ce012c7c184111b4535be3e483be87270eac1c94c1182e205bc7034491892230446c640c7a2360d7c890404b80da02b40d482e7018e3e147c1845900953596198838484cb05641324c5389a6135c6b7943a8097010402543938212314c1c94cc9a19614ba62ecc5d1991358eb678fde98a710dc6294d5f84220d9a6a7c6b30dc25a5a1a9c67906a5349e0668d269a7739447df432f86de0cba68bc6db2bd11d0e30987429a171764b4d4ce383a24e124b5c35512d5047e096811e995707a480041e783ce345a489c8fd19c5100e2018912994f1784ae34c8386aa320a652c6d9242916d630685b4884718142114c8b8d6a329263eccd92b0d31be5f184571791318e71f8dfd02fa384262ecd4102e632aa17fc69f251909ae13582fe95d71a7c8b34a5794ae254c57545c38b8617342284335866a174a629c0db2e89272622489c90b92170422642ff83523a6c7de8fdb1dfe3f1c6298fd50056076c06982ff07ba44a2626c0cd26b91f3e2e8819b151d15863e785608533453c8aa82de852f0a6414b8080880f101ca7f4c45a7aa18a2611c5d70bba27c2084cfdf1f1e05bc7a240018212000436592330b821b8435584ad0b8e1b1c07b92512d49042695f81088ee712a43b9410980021b2c8a1810926fe308c1e74c378d1a1bea611c16302112a065db90a28a2b032c066903884cb11e428a426384c609923b9c3f1252a34ecad6868f075104263b986cb0002450c08490e3246a0fe42878147140702ec1e74773821231da063c1a907a60b9c7b98f8303b6031a084c1090dc2000436592330b821aac34884a30cfa17142928a0302da) (ReplayFast.packedGroup 6 0x149e06f8a0f0a4d2f9e6d591611af12f8e1f6844897bb1a8c34092fc97ab1b4c34793f2978b177c5e24bc787ee51425e0c133027e3bba59ec02f005a3e5a594c13b025e3c7a590cf5302fa3bf2589c37322a52a465278a9089331b0435b867c817302e4b7f43e787ce1262548cb3d1589293e1bd8ac4942304c477d49c995be1c0a4c6c6830d021a14548498595be4bf22b8c5e70ae125d65c88b6b073e2d224b1c9e913e20e7c4f248e99ef229ea466ca73243229aa45cd75508351f9e1f38c168f2f27a41a48af48f030c7462f47638ec61cb23bcc1ff004d1c7e37191a48e034d04926463ba2de507a318c4f32125173e90c91730b3d152e5cb8afb068e29d228dc5ef231113462de85c50c8d126eb39912089332f5422a8be6892b0b5c10b89d8875311e43c043358c1e55a2163cedd1c2605d47a442919c1a093c78741a987ea5462027c04f0352010c022816505c506a6148852b03510a865b88b9d073e2d3a0d4c291009e170433b86790ce216e433181690dea05ac16381a90a121abc28391a709a6166c0aa8bec83530a44163804f0aaa0d7428284f10542152c2ab83431afa06a41d442c7809e08d42aa850500960b1c5f88c13073e2f1a163c04f05220d74282804b058e152c49785552e790b1e4e48b7085230a44283804f0b9214248f68c6309a61b2c2e085b902ca166c17181559512002c32340f9808a010c171404f809e14ac02782c7031e05541ac850501f22dac07c804f058e063c357848702aa24142c98b97044727bc53a8b490d2a2e420c7c533234d0556283850902aa03e416385050446063c5b5422386860a6c11188b90b2626ec48089bd19ce26d20c7c0f9009e1abc1b386932a7a0ac40c78afb13de0e4cb13404f809e0d7407c850516d603e449981550a0e142407c82c70a0a0d0c11183350e42487c5cb89ef0bce173a19ac0f9170a13c407c82c71a8a0d0c6058c19142211e4341923d10c21fb424d8593182a0e7c5e4418f81f22e5a027c18f09a60b1c02787230e01013e163818f01f2055428485050d5e141c1a183350e4220d429b8369009e26ec48089a3130a25d447485a512c5013e3908835009e0a7c1c0433581f20b1c2c58343066a2e6212bd1cd2a0d063e07c82c7234e055414285090a0e2a242c581650932013c0c7829f04ae1254224425786860cd459b8c0b17c6095c5274499808a010c24843359afe2e12163c04b172a03e624c80f90a360b1c37281550a3e1c7c36186310c760cd4268471f8932146c269870182aa31bc02180d91ac9146e07c84870dca22bc62193ca893303e42828796892b135424842cd951e1132163c0f906ba0a4214bc71d10510a46282804b09e22632132c0f32631068622a829081f303e435781a10e4220d40aa8509234e4744269921f06460f3a0d0c0f903421a34497871d0dc205543578365054e0b1c91a41a181f2055428486af0a0e099429988fd18c606842e28297222d0996282804b06862ca45b840f981f20d9407c852b04ca2c4c07c850506860d8c2c58593059a0ea66ba8b68859b13c428282a1035227b45c48b8714e609861ba826083530dd446081a885432bd46b98af884cb2c4c07c850509e20d0c1b18b750b2609944fc8a7f171e2d4c0fa82b502b254fa132cb2f162a46fc59d411b87fe42d207ccb1302aa14242838343059a03e414d82a081f32c4c1668505068613c407c8c5316260b341a182650236216c854846d06531d9c55342658b2614141a18a1f160627dc5cf81f50a9a178c6648b510e022d8a07cc50501f236045b440f98a0a03e41a1811b10b611b413240f9868603e45f7851b164503e65818b8d143e03e2166cb13059a4b0214ec29d053e0202150c2230b26253c48088b119ce24e2132cb0315f24a3434f858b15fd088e15082a3010106862438b2106cd055628286af092a1b840d081550c1e1c8441a91a72bf20cc4268868d0a5d068624a850902aa183c39091a709a606843c485ed0c8e166c5ee41a1892a05548d384d30e42183c2848bc1181905560aa804b17290556111835d092a14140aa860f0e4206820aac223092a1414025815504ca2dc20aac6af090e14ccb0d86c302a90996025834317522e2c3f38b4e8447125437085050d5e0d0c1d4871d125e1a341118265106a1c7cb0c836909a20ac457a8b6916aa056419491d72ec90996111850500962dc2111c3a90a5612541d4868d125e1b8428485050d5e1de438f85931a9e1344158822304ca2d645c3970d168d099638e883506d20d0c13242238b361c7430785ed0c8e002c2c9878909e257bc6b9849904451de624a83a90d5e1b84346871d00961de426882b116022e2c1a1826506d20dc438b861d14651de6497871d0d5e0d0c91a871906d22c045c58b61146605643bc43a9892a1424282804b119a0ea45b8860f0e42469c5e084d3181b191c2cd93e117bb002c1e748cd892a14cc63185c50d9657e21d4c4950dc21abc1a184f11b0a183c3908835234e487c1b484c91782191c1d4845311992f068d384cf0b16132430787210b261abc41a86e10a1214142de85bf0bde57bc1b383990d2613441c082c1057e44b4a1b802719ca02bc13e43a98752164c9e582b104ca2f74606970d17810ea62c984f107513616025834316532c045d48b8b02b211e48984b218816318a24ac4950a56)) (q (ReplayFast.packedGroup 6 0x44ac3a3852908c222540ac887c84c7059c0024241807e04cc5948c75000a32cc11a839b0b9619e42aa85b90ab6059c121972305ea31fc668889b12be2354bb4977f05a234b2099c16900090166646854519210016002803f0cf24464a328c691b0e08d42aa946c800b00fc00285570aaa0156bb188b8800b198c335803f0da61bd46c386770cf214bc8b5816b1ab60be40028641220e1c4429a8cd3108e33d466294490ad5001601f867905f232cc11a85cb0b722ca41208c7f00aa296c0028cc518c2349a002c23507360014a3787b503a251ac20894851a061d643a48aee80ab2ca463a8d870aaa20044c1889b137226cc4af869511a9001663f8c75046a51bc3da81d1000a125c68c94852776537201fc6cd00b201540b3947102d2284c2e58679067e052c2dc86630df63224bc0803f01f204cc086936683cf2bec4f78349172d04ce39c80db17c100fe11a802f1a62328c65d8c3519ae33f467583e3042e00fc45540558d9a04cca2c805928e201520e8ccdf0a8a3372099c16700b307442dc866300b21b3437d405983a21bd46b681d10aae155469186f5117232241fb83330ab6079c1b1816b2a322b4c691866b1912343413181ef18f20fdc3a58671123e10c46a1813306a2011c11a802f199e314439b920900b24e5c64b4ad3952e37b20e8cd8703a205b42978d2301c219e433186770cd645ac69183f703de54646a182e283a3348c64486cd03a1098e5698cb5019630a20e8c66b0cc6348c1fb8d5b03de343463c816b0e96361c33b86790a5e45acbba9519223a04cc1318df1046a00bc022978119f22f8466781d101d61cdc16494349be30fdc33c86630cee19ac8b5951905c5348e66986cd28b133e61aa884294b7296c6144cf582e61ed2669cd87190308d42aa897496532b4c66280d3196907462e585b928964a22099cb29046901562ab855b285e4e840998c8103a2015463a8cd1846a00bc39b91ff21ea331464d94e31851074667081d119e932ee65d813d1a6120063a58235005e44948ff8801198e31849034c7f98fe33440eb8cd28267348c0994cb399f232cc6634c59808200ec62c4d5b8aaa156ca32835f2e4531d611a83e107c6356a3a5cc750e95318611a839b18c133e609f813d196d31fe6688cf88267331c0998c7e990300fc01e8c80999f075c0e98cce822f187c08b447380d601942394def845a4ffa6f6c5c10b7259443234deb89a25a1221fc43f0c2210dca888646967b41f42a29080846f2adc22c8ac4805b00bc0168237167a15147ff4d8d886e11a22c6c1970b191e963d287930525347e6c68ef098a7314c0bc81731c4116ee2dd8d1f1dd937a630885d3085a191a163c2c71bd238940bd8eee9bd305c40b78dfe9aeb35d47c64d51803a004c00d820319812f0676f81751c292ca61ed83e31aa128465e08b2914223ee2505c5570dc61014983404b80960002225c6bf1416112a6f3cd3f04da14624ffc58b0d5e11fc69f85052ce11f0e3e189fe9bcb1abc3468c37009e1b4a128c251205a402c1298e448b1b16340e249578b7e255a6efc6112a5e191a2c6c58d0399376e1ef83e3210d0f4626e84d907a1373623f84ea9b97075c0ed81d31fc137267c88fa103a23e4a6c4cd891fae0f8c7e44d8987ca0f847e54bc1827a2f02552c6a308dd2a363538aa48fcf0ccc54643e787ce1f9a545cd8913522e521e8c3ed07a115ae2b58a8a97b734fc8918518951b08042fa86bf1416174a2b5c56b15192a5e03b8a9682a7054c2874bbf977e11545ed4c3188ba30c26e1d1b71745221e35288869b8345142d190a4954b2a944bf4dbf86e6095cb474bd388aa2f4a6dbc47d11e536ceb9f8b8a90b3216491291aa8ac3175c2b04db1850e289a6d6c54f0c0e0b6a3ffc6a90ffd065634781949b5317944f24da7850e28a26b8c54f1ae136962a690e09b471a4c53447818d261e043694d9d8d421a945d34d979b2e50726cdc6830d0a29ba6cbc6830d022c7a3f5c7eb2b79243e437886d27fa243a24ec5db0939108e1dc8422939b1a144e642a5840e0a926cac6a90576212a6c9c613053655a2589d13717290d6e1ad93508f631ec48628b129b234734433892a8417082c161819a96432a3c3e841eb964207ac7e24d8d83aa076c8054d5f8052449439b875921ea573ca3f82c91abd353e01481db0432353a6c4c9a926562d826c3c6630cee5d9c11a4d858226045418f4d81841a024a6bfc38f28552386bc18a1b11c211ca6a6c07d00ea11c2322c645210930366068d4c9afb2e0457b834714e11e5e3cb8b729af3566496d4d659aca32bc0be8e0a832b37ec0ca4d759e1a3d526a7c0d31a9e11748d6478f83b61e3a3b7c76f1fbd1d5606581db0ea9311e6238fde9ae70fbc94a4be397c63e3a31ed1770c7a18cca884be397c640fa6b2c17f195d2f8e6f48ed720de2f8c82c47558432443c3aa4be392624d0c3aa427197c61844226858b04e1353e06981db1145351607290fc99cf1a44b684b2183d62c82657ce571efe05ec7954c6f87e636f2631d4db003e53ba5f7cbef02e65caa5f7cf7f02f2387a0f5cbef03d63ba220dc0e70c86106a62fc6c929ad314e7aa8e3302fe3f1a60bc145278d304e06d910a981b30340b9816f1e5130367bd81771dc92fc6322872497df05cc0b78f2a97db05c40b78e008a371b8c2028caf0a35) (ReplayFast.packedGroup 6 0x147c9194c698f3e47f2633cd4d024d23260dd9022881b0a6c0fe86e10fb61c844b791a70c1e191c448842d11920724012801d0819318675188a2897f011487844bb897e12ec7a14c5f8f3e04a2504c39b299610541fd84511be6111a4fdc68d26121a345048c352e0227ea62cc3892171315e21287e12e09314e2fa94cc98a30d940084c478d5e21ea322c16905f104ce0998644986b43b498489f098532d146148b4908ee2ad461a8b4f0bfa13cc6dd4c3580220d8c1ae852d0a5629ac5788b431c522d1a614c52d1685305e2958b4697df0dd446cc34708da236442d886d218d024694e809101792f86357869108fe19f21a2c1f5056a0d146e84bcd92b645cc90c4bbf82e239a25dbd695177d2cce480894f0692220a3bcc2030ef12ca657c834913d92c3e2f38da895df5c645824ad392ae09f2541cc471f1d09e6308827895032bcc6528afc94b70d1c5394a1384ba191a34cc5ef0d3119ae23e866a941b0e041a191f30bde0a6c3ed88b9141a08ba507d07f20e6125c76249c19b26217e3ed917723bd1cfe2a7885f0e7d26e6a128abc93670d544844983930642ba01ac1590d060ad41a386eb006a216c2d99620930745cc43996fe92c71ecc369495f9d462142335c6a90cd5024604885d2832b1b7c2f8819492b7153c30387409297196416d493b823a2b1a211c6a508450c5e1be8b32852b076c14a831684ef488c13b88909247153c0fb9112887f05648794005800a10fa48fc0051aa118be002862e922300146f4490f800a305a293c0050a4d146e002851a920b001462f463d800a18f2476c0051e951266002849891ab0014507471f800a1c7a35dc0050d750976002825c9173001454048ab800a2f32115c0050455228e00293c68473001411c489b800a346a3f4c0050fd122560028d8a912300145db4221800a0882445c00519ed03de00280f6860f001418347b3800a1eca442c00511092226002888a90fb00144ad4361800a0d8243dc0052a79214600296bc909f00146544847800a3f42400c00519811fe6002919a8fb70014aaa47c3800a464a3ddc0052a611d36002874c8f6f0014482442f800a10ba221c00508851ed600294e685e3001417844e3800a138a3cfc00527891d2e00293d08e7300149e5472d800a428a364c00510a11a6e0028b0e8d33001488a45d3800a174a33ec0050cf919e635787808cef001437286911e9e2c2c0a296bc8ce30ddc564466b8a9e4bfc4e046638f1a5bfa322c90f21d500ce1fe803308ae1f4c3ed84248b971924b2d42cd8c360b322e4c129024e006c03a80b68b83007c0128409138916e620295b681f3196c07c45ab9c9238dc1808e0282ab17bc10081548b531a143408a768ad72d4c95d8ba084bf44e400280d904bd156e15395610e0115661bd8ac68aaf3b3c24b90888aab0f3c19182ac8a0f369c4f544fba2ae56e224ac49517de3d4c0bf8e30892b2fbc7e242998bb60a62230c6670f6d10d61bd8a1c87db0dd457a4353800a1b243d9435186d2314a1a7c60b1b7d0cce18787c281cf039c32242f78a0e580a171c5ef06a50b463438ca684c70f7427d42438d521fe2120c693190508d6169888883a300ac7fc41558dca24ea099c5a90b5503e6352956c8133179c3cf40598d0e2a0a02bcd6f0e590156295853e807f0d2421a4005807e22a4002403f800a00fc9f08055000a00fc4a5807b27bd01560028d45007f00fc8f3800500aa05448e8800502c6057c2e586790aaa16e42ad82430da244640da805702664d9a02ac03f0cf20154002815f223219dc331823507365b44a32809880af19e488c834f046a0e6c67e8c6d19ae30d469684951a25015600288ed00f243f201fc165000b001436580f900aa00fc00283f924b2015c02c867922320bd40a691ee80b301549ba803f191200142ab855902aa14240a6805882ab015401f81ed000a0fe492c80570b7217040aa831502da12b489582e283533324b534055800a1b2c02a4133866608d433c85550ab644640da8c690a5a51b204cc5551931015602a80570b72198c37d80050da208d42e586790aaa16e42ad84ad067e059c121972305ea4d9c66b8cfd186a085c4b1405580ae001411a86790aaa1b4488c946518d20154a36405782d2015c64480050d9600fc6ad867905f208d42aa80990a5a244204cc03f000a015c0278d5b00aa05ac1fa85c90cee02640d48c6680af00fc00286cb00ae17042aa85b90aae0bdc0f486472e91015e01f80050d96015c2ab8559009e0166b6981d100b1026633586710a1e31ec0a3835080b308d46658d6119c231e46568d1d03b21a64a424057807e001436583f90b8216e43239445009e143c02ac4930cd619dc33c86630d3631e468e9759112100fe3688005807e15542ab80550266001401f86630cd61b4c02c81ed0c82315ca2983ed0132098c42781d114b608d463a8cb304220ccc509819d0482331c6628c9b19860334208948f010e0e34451874700ae248c3dd96ad09e62f4ca604241869e1ed40868be102e651cc42341d198b232fc678409980b200fc331866b0da6213c002813302ce0d3c08a8c8080b331d42e5867902660cfc002803f196615542dc855b16520904a3c82630486296cb9182f518fe01646628cb72eda32c4bbe8cb510f6353a02ccc75046a00bc3da81d102de021c10d80590132))) (q (q (ReplayFast.packedGroup 6 0x340412a834709f62bcc2948af524d6218c43088110fda152c3b590cb0b1235f491c8afc8ed70ae457f44fb8bb2095434284fb24511d6e2ff83fd08ae1092165c255068e0b2c3428af31a021d242a547578c1202ac62b4749a452218c42d88650fc242a439892a88597101412a834726ce1b8c1658b010fb61d5c51042cb84aa1a1416590cb1af9157e0fe829b2a864dfc8ee4255a6ce29f4531807114e61b8c2af8255080a1f6c50a87492d5e1d5e2948d9b1a025534914474984aa01c4539855f0c9314d48d342558a9629ac536864914fe157c0388a730dc629f436b8a6326ce164c53b8749142a07dc12a47498e4225bc30783432a86364c2c580a514191926536855f00e229cc3718a7d26ce0d0c37e86090a96320c50a87db2a8634041fd80950bca115420c87d30fae42a443186ff0c9248a22afc74914de29f4680926b10b642a45318a7d0abe5abc53d83752dfd157e0388a730a52152c53d8a7d0bb229bc9e988631022157c6858a6c8abf29f4537855f00e229cc37188c726ce14d4202861b1a021d5c2f9820313891d5eb898a768abf152c53d807114e61b8c53e936703fe34043a48d9b2452218c41088111a1629b4202861b0be629dca36855e8e935a24038ca6302b229f43ab8a6d0eb6124c3a4873514e229fc37086b30a6e2c2c3488be10f3e495ca5693a11ee23d640388e8e8eaf29f43ab8c7914f91d6e53e8a631b3629bc3ad96af2c92294a3adca7d1b361d6c53d965b10b64664531889f1a011d6e3908a7d1b36487c3ad8a708e9329f43a48a770d021d6e9138a6a8e9329f425c85930e911d5e63f8a6a8e9329ec538852914e634042a592191016489c408868114ee162415c8a788df312b408994472db51bd6b548a768dab29bc2968a7c8ca7202c43886530a2515be0ac889f23ae363a2aecb3d1f8d14568eb889e89ff03740c544ef86da2c02099c68b08f21a8c159813287973c940b78fbe87570f2c0f5852d16d60eac26b84ef06ba1bd46f28393024e04a495f94d3141d13be26b852d07562dac24a852b02da03546bc8b8515f658c45cc44d7a74207aa1e5c49503d617d49b286f907774e840b643ab8e3a4bda1c6d2b5269e1acc3cf430798d2135c95f41b18a0a00020c8c5330001063630e837f2a1d049695983f30d964fea060c0f5024a54e43ad4007800e394c0b28045079d001e1d58e3302c60eac719815f1af637dc003801900d60ebc6fb80451c1a011c71e821b0ade38d2003c0451c1a011c71e8d7b043638d41d58e3300ca005c03480c10592001c1088219036202b42c982ae8183011470680471c7a086c71a81911aad001e0248e611cba0f6c0228e0d025a35ec00387530eb21d743e48749100603040c68e69097a125c27f418d809239841c683db008a38341838e4f294e107c0c683ba8437086c67941919cba0114706812d01da0c1c72780491cc215740c886d5020d0eae02283aa860f011c0228c6d11c5063625e818c83bb07541808c3a8323125c0c6c6d11cd1058617681dc815b02b47da816103220f2c06b8149031505860568fb503220f2c78d8f6902fa40b44139025207e3ac40c68dc702c253b49a99029206a09cc576900b0ea60c043af9537297a40f20c6c0ad1f6a059475880ad1f6a06441e58f1b104e40948148aed0ea61d643af818d023e12e40568fb503223c6c7b4903f0796035ca5e818b207a01f4a9b8feb206906360568fb503220f2c78d8f6902fa40b44139025207e0c0480582732a564e4c81c85151fde06349cf42d98d2231820c8cf69028613bc64393df2072391406e8dc7010a06443a394c712a240bc1088165195618920c8c15f1d62343ca7c8307204a04dc3ab82d903211d6e26682f08afb0fdc6de43a7a3ea1daa16ccd0f2b9e24c416c902511163fba0c8c165205103f62189282815b03f40c280ac831b0f941ee83e1207a40d48178441099e4a0a07ed03f1ed2326464b84df206a138425c80fd02e205cc722902d24ae06440c681711c8a40f41ef804102020e9c0c385450afa1d6a1d3d03d07be03bc08083a709fa32942bed6bb194640e20c8d025039e347c6da8191039209cc2be9428994b03440158d46994710dc64dc3ef2a2d325e09480fd993240f4011801b01d603d47b4817102e639148168c9701fa10dc2209039206a15140208c9b281a049c758903d00fa01d405a82731a3e527424983ad2d75326e81e83e501ea3ac407580231a1e12e427084fd0f3e124cb5d868f076503f67b481711c8a03d475880fd01f603ac00d8023193240f468780b700f201d406d90390a8a0f9409384b909c213f424996bb122e0ec264cc87f207d325e05f80d1016e10dc81c43a7825e04d478d818da7423ac2060c0c1031a03041d348ad915a382a46ac233277e1b9454788d52376186c1c44c919e063b52646cecf05a6414a177c18505de1514afe4c89858a494a641ca7f14a6462c436872f14d648a4640c5291b3531fe53a930f0fba45c453f92cb142a164c390882914ee34545314c7994d629ec2f28a75261e20fcb4d478587121e1413e46fb931a1baa2bbc6a70aed025e04b8d53092e424a06fc0df1bdd132e30e87168993132c24384c9009e141422385bd0df614ba30cc61f0c32448a420c8410f8e299a2bbc607037615da63acf3d20a60c0480f4c6d9c7a0c0470645c58b8a) (ReplayFast.packedGroup 6 0x1cc42a481750522491a04bc06700ca01a40358631094e151c40a916d0e5e18ec90c8097135918ee4b6929f12c9129e4dd89a312c2129c4da4631933e265c4ca969d168916ae2c984bf88e601520eec13103b911be1b280fe80ab01540338065008601140c583ce88970a1c056430b91760dfc486425383e636b20d0c61315a5025e94f89a480ab025c02a86e708961c9418588a904a60da4024858b00860114294859308de147cb428541118613c425f897b034225c225fc9210d0624548d4928112ed11be4de89b716d62f1434191828897025c388830b80ce01940c58043008a091a157c0ab06ee16aa129c53d117e14ba08dc0470086184c1414117932625644c58907111a046c4c0405588de0c2c4a389330e3a12fc4aa805500ca0124023804300d217f422582af022e1fec7209007122a5a0441e90a92d9246dcb7f8253117a45fc45b444b86ca14ac48a85fd125a0ffc32985db0092010c3eb881108325a0404a82850895015602a8096897f117448a430b88de025c4e789bb0e4a1c4425f806700ca010c022818b061512fe22e896c88df025c02480430e4626ec390858b13a6272c8db887110da1f848b6846f131e22fc4cf896d10a648644bc89ad080a5a12237c9d30b16272c4dd846f133e162c4e591b710e21f5c301869f12da459c2c989ad138614c4b54897888df46dc43787f50c06012402184f3110e25e4b4283fb080a49b44d643ad985225b204bc0430092112448d8097075a11bc02184bf1cc611648d38946897f010c0248045115a019c0328175112511be0248043008a268c47e8997115a047447843ad8092010c1d686cb21250eb604b83ad0092011427884e7124d0eb649980430092011445684b9075a116400088b3211d0eb649986b10e42271c4478968812f1b1c3c5809708de0eb431d804300920114456847d137a476440591730fae219494f84bf092625c42f284552a1a5ccca1e908e897f26f425c80670092010c035850f0c62264a1d6c6c7012e11bc3c583ad137a268425f84f12e6625c21d6c6c7012e11bc3c583ad22e22d12237c78b0f62263c4e9846f0d4623e23d8c78b0f6222fc4cf47b1ad9a274a04bc6c70f6226b4294878b012e263a3d8c7b10fca22fc45789808fcb1ec43f28b6b0a52268a3f2c78b0086012402287e50a5226bc4ca895d115a484c22a8873211e1cc425e90bc8fcb019c0248043008a01ac4be850f212622b44ac84bd245d1ec63c580670092010c03584930f62025c1d689950a1e18c21d6c6cb097d025e249801900d60eb4457806b00ce124c28780490086011404b87d382be12423d8c78b137a268c4578997242621b4397926b12c11e9e35687a68d8f14b4363478b80860124224891a8d8f010c024844912361c8c02480450d8e13c42738933124213cc49346c7808601242248933128e20644908a55212624b44578c7a8843108481945cd8bfe5a0a2e1c6a715291636355871d264d133624386e30d5e245a264cfbb1e4205bc7b8400b8c2e45fc0f184c929b2051c36384cd0016170c18344cd888e173442844c9a2fe078c30b90cb099a1b2c368847f0992002ca5c8de50a5d1336266848b0ce645fc35a86172baa01d40a8858d088e11242de8a8f03861cb22c6c67322fe286c31b8491085e09bc2c644c98cca1322210ce43084240da3c3c3ff17991dce15882b31b4619f23b5c52d16d519161cf8ab48c174c3c5a745f384ea34fa2abc69318ca19f228dd23915710b2e0fa83491b220c9a0c7c6a91b6d03de32282f481731a2c3c340918a9603dc865818f01222ea405c977b0f0635f42948f9f16e502e604880b901ee10140c78ba916a2253c9b386e30a5214d430d8b73219600046be84f30b8214942478d730ef217cc5cf839f211902e607b90cb031e03dc05c85290a6a2dcc0488ba90f06146a07bc09108d202e40c78ba90f062d44371852916e61aac165851b0aae1dcc5b98a7d21120e7c5cf868f01ee1b446464557a80e426445094cb2256155a28dc00124d235f2165c18f01220b2c5d4878308d202e42948b7316c62d4429980011afa13cc93d8f87173e0c94048818f16c60b2c5d48b510bb61b74adc83fd0bb620f4a848589174909563059290812302449b385ef06861b8c12a81fd10be184c14d823f1122126c117425584aa063c1658b5116c61b7451a81f70c1a02ac3c58d6284ab063c4a78a7d26ce17bc16586e3080a247c28d87db0a6a28d4bbd8387102e1ec2048c18f26ce0b2c5a8825516c6115405c860f0bde1b8c3b58a35012207dc05592cb06e2398c72a87e50e221ccc96b83348ed71c846c942558c9202e69b3818f05961b8cbbd80b9080a1dac3c18ba904aa1f6c40b8a35070e1ec6305818f05960ad436e90cb1afa14a4350929116e61ec4437868b08ee13cc3fa884b11de32f463b8d3c8ed7063cbbd82cb0dba4d9c3718405143e1dac12a87db056a0e1c51a907b1a72182c2988d7d0d424a4443785292bc62dca3b5c18f0e4a5dec50f838520f902e60c7977b143e2d8c3b58bd316a22ea42ed80b88ed7063cbbd8b6326ce1dac50f845507fa1b8c1c2907b0a3e1f6c3ab8a348ed7063c5a844fb829e0c7a165cb03031f09541a382cb2ef213ec580864904aa0d1c0c7852915e9063e12a834705965de427d8b010a962bcc6808593031e2bf493d8d7c89f7)) (q (ReplayFast.packedGroup 6 0x8d698d851707fe2d0a07fc09519120d949df80ff034f01ac98f40ff812a32241b293bf0fa2188423792a3034e028c013816702c60d6c1b4824901fe14ac10884690a7e4dfcb7f887110da45b412e810b0d9a2a2c8338ecf206e08d4829425d812a17d436f828504ba0fec1ca8e270531069e04a835b06d20d949df80ff191214ac3e885f50dbe1f9c9bb828504ba16241fd806b0a7e5bfc438886d22da069c00f82992e2e264214cc8110fa217f4295852d06ca17d461496811126115c5b590af17b1069e01383951c4e30a456f829881ff02541008365067e03fc0d3862b83d24e520d3c7d10c420254100852b06ca17d4aad824502c60d6c0d381ed2281069e64482670c760f9c234853f1fb21e8c73140ff97322d4c40086db012a1f4429680ff26620ac42c48a7f16ea2b245d384790d16153c2fd86a70ef220ca07fca7f0fa21174310852b0a5a0d9407f84690a7e419c0d3905305a63b3c895815f1f123cf40b78fd8834f0d9436690ec81ff02541008c89263e1d3c03581a701fd025632a87cf10021f3c32a852d16ea1f3c32a8b0514fe2e643e88b5308ba176c15a84790f5e28dc3158095219d1ebe5cc87d10f5e2d4a3e7c3650f9d1ebe30087790f5e4c92441c54d073e2a143a0481988ba0ffc2ff897f1126202a315c3650fa217d499182850c56490c41f474f8fa218841b285f508362f1c99140ff86ca17d407f82450d9a059c3a746558caa14ac40c88830fa214b41b983ff2c622d0a1b9c88f1686288c23c83731119223eb1885fd16d6222e3bc86528cab14ac40c888306ca17d43e885fd0a5a222c4478655156a224c32946558bfa50941b7887111262d0c32a8a6a912720443eb85db083218a404a82852645223e1fd931f2e85223687f859e911714ac40c88830fa214b4445845d2c622daa445c7d10bfa14b45a1847914d61a2c6f08ab491072d1c3e88b85109626e243bcd5510e1212e438881127d520662958af90a5a2bd43e885fd10322bfc34f916715e120662c48af113065c04b7344e9a25613a240bd47b27bd1f4662887d0900314ac5c747fb8a562d623f2cc2916a5006622a86090031105e1cf88210fae4c5c86a84168fa3497c99483650f9e2d3c5d58a4f11811f3e38e80fe8f63050c9ef47a78b8e1c3c88f478b8a3a4c623c0c0db1171048e732934d0246163a32dc72b0cb60dd496c477988ba3552206c96f0bde0e042cd858b081908a60fe82288dcf35144ab46c78c1e1a62358c2a70159002e1e6800a8d37171c2df80db0e591a5e0a3889a8cf30e241ad455785760c9a003c0070aad18ee00388d48c67001c3bc4155800e05522e0c0070b810b3600382cc8c63001c33c461f800e1e022d8c007113916ae0038b20853b001c14e44ed800e1f3a25fc007193d0c560038314894f001c3e84481800e336a239c0071a950b8e00382e288e3001c468440b800e4e1a1d6c00719fd0e0e0038ce486f3001c2054357800e336218fc00710010c2e0038c928523001c34b4241800e0902141c00718e508a60038c7c841f001c6324037800e00da0e1c007133906060038c5a82eb001c627411b800e0d5a08bc007188503160038c3e8137001c6134099800e308204bc007162d0206003869a80d7001c5474069800e13b2033c0071389009e003802680cb001c0404055845240da023c0471e8501266489104808f3bfc2a28f3e808b001c8bf83cd04e6070c36584e509161202021c1811dd100e62fe8c44802f3c3c80e84bd2041004eb648dc2800f004c2968013000e1bf402a852b08e6238c01c832106de010c00b8c51022d010e00380130a56015423988e300720dbc2f686e700ce01a4008872306860d8c18f8de5075a230446985b1132900e6003801311c62484480803906ba0da41bc9599116100e6003852b122a23044964019a1b21bfa009c94f00aa005c00988c7127e1a1448a88e3000e0dec8d4401780ca01ac2c580390c2e11c2009c0190026005c003805500ca011c021806b06d2254c141811b0c3e11c200bc0170bf2004c00c800700aa114c4a7890111c602643518883229a21c443688110e5e011414286332362251a022c35f0091005e0098019000e253c4718039127e005c8c0835f10da1cbc0228049a7c624e46208914808b001c01c893f0dfa0154023804317e201141c28282808b238c0238383259a22c2009c8e3000e004c0fe85c71162462c4388039238e31c449f40398092011c97740138026238c00c8007002f2ccc4418901131224fa009c013002e00643d3820e8033001c15e925324a2081c00c8529129e220c45889210bce4f4c42d90a92316238a00cd31106d2001c4a7892d265e2452003c955000e1c8425f400780aa0194035895508d6019c0248043243e242c25f80070a5e31ec2f6963b288e1632003c5ab097e015429684930092010c485921f0dc2001c229806500d6450c4b790a70c8618bc05681f10032267c4cb8999132a2d1498792bb102a487200cc043000e0314024801900d60ebc90f890b012e376c31084a709ee00e44a786db06d21ac402289bf12ca48641ff85e5244e203c8b9895b0c9e473442b830a808b012402180450d024a7cb56877d244e216c43281d723321cc404d945d1822152201cc043000e03140338065008e00e4022806900d621dc4d689a512ba3104b56886503ae) (q (ReplayFast.packedGroup 6 0x6b403c85db012601642fe809b262e01cc3e395ec813718ec5b54059835a06740fe81010c420f9c04d8b6917e62f5c1ff85ff1126016440586af242e11d4476409ba62e105c41187ef0fb224f44c38bde81270d9429687d1012a14ac2fa87cf034a00ec0868167018a069c99181fd048a06740d68079012630546078bf510322f92049c0950bea06940b38365007607f412281ad021a03140d387d10f4214b429587cf2ac24c8c0ce80790bb60a1436f85fd075218a4357883f107a23b48b690a908ea026ca12809315e9026e90b8ae281271f441b2852d012a14ac2fa87cf034a558401d810d02ce03140d3932303fa09140ce81ad00f250945408af880f32d0c03c8acd177a2f3c5528bae80f32d0c14285d700e62d4c55a86a3007101ce2eb862107ce210416f403b8bea0d9404a81a502ce0314ab0810d022203fc3e787d10c4207140ff819d035a0bb404d8633004e060414282030bfa0c6c01d86af14ae0e249d28079275a237c04983fb169615342eb825d147201ccb3c88710e0909768249017156a0c0c01c403b812a07fc0d6819d04060c6c0d2810d06ca17d40b3809b03020a14062852d07660bb407f81c52ac2057c08887cf0a560b243e886210d5e295c1c493a500f24eb425088df04ba1e846ea8e551f86412480b9071005200ec0ea839d149909762fe863b2b1a2daa101c095034a04341b285f502ce026c0c080c5004e14b40ff81ad0766558408880ff0f9e1f443108a5707124e949d688df080e0f9c8388ba12d6e2dd204dc09503fe06b40ce81a52ac2059c3e7852b0fa2188429683650406026c52b838903e2314c9d293ad076a097458a81f7147909766cf8dcf064a2c9459793f91675026e101801f012a07fc0d685f506ca06940b380c52ac204043e7852b0fa2188429686df04ba295c1c4807911da11a41f3809b1e65097635786ad0501080e0d2809503fe0ba40d6819d0d261b7c18d84890d5e19f20ffc5f506ca02540d28167018a057c3e7852b2c761b7c122823d001e080c0ff80790e9a097404d942d0a72124212ec52d012a069408686df06ca17d4b1d811102ce08f40ff82f102be1f4431080c500f2003c12282032ac21f3c2958a5707124e9412e8c8b05320ed429f812485334acc8ed425d8c4211a429c8f330a1e41fc14c83aa83ff19bc33686bb0cbd03160ff95a280f302542fa81a52ac204340b38111020203fc3e7852b2c761f44310852d06ca1b7c03580c504ba007c1ca81f10b8e145c03c8281063606741ad83c30b390d6e11e835b275a127a18dc37306350d6e9d2823c80f3100c1e383b52bea01e4472428185022dac1ad8c0b08de305228bc1ad2566165411e94cb01ce127e46f85b08503127c5a196a30501127e24f8b25165e1cec59d449f8bb626ac36e8517093e2b642378ae68a2f303c6038c1d0f0e294224fc2bb0dba145c5b48bff0d0e0e7c6ce849e8a2f1b742ed83ff08de2fdc52485fb124511beae187ef12790a065a18acf179e2f0c58a8bd1147a1a1c15d86db05010e5604a85f5034a059c3e7852b0fa214b41b286df18a609142e98285033a06b447685f901360c6c1b987e500b35a0441f916d072a01648578c0e86e702542fa95610f9e14ac3e8852d06ca30a423783a886371f3c29587d10a5a0c6a12ec6df0bea02540d2810d00d6059c07f8365004e060442794fe818b145c31980c4834b1f3c2fa80950a561f44296836504ba26cc179819d035a06941b98c29075211bc18d45178c2e5bc2237c45d08de3e7c98b93f910362b6c59390a9284911be22e85fd16d20ffc9368653163a59ec4498a46875330a42fe831b07522da461e8be8875311742fe8f9f17f65b1456e4373834a0d9404a825d05e606b43e887cf0a5614b43f28373181e2fd460a8c07243211743a243738a5a025429587cf06ca0974179819d034a1f944d9846f00b22dd20d2c09506ca097417981a5035a067447f87d10c421f3c296837316860ea45678bcf0d0e145c3538bd10caa2ecc1f385ff0ac1145e04a852d06e62d0c29587cf07522f0c23c86db06ca097417981ad179e1a1c3e885d70a9a4464158819d0ea2206c53343a9812a14b41b98b430a560d943e8825d1366446417981ad0a2e0ac40ce8ab50d0e175c36c86a307522c24a1288711042299a28bcb43161a2b345de847910190dce04a836504ba0bcc0d689b30fa217d4295852d0a2e17f433c874f08ba1e8c5b48373163d1e8e3e8852d012a14ac2fa836504ba26cc17981ad0a2e17f433c874f08ba1e8c5588ae306e70ffc329889306e51e8e3e880950a560d9412e82f3035a145c2fe86790d46459c5c3474f96d63024b188b308cf31f4428b85fd012a0d9412e82f3033a26cc2fa852b0a5a18ec5b58afb262e233c40d90a90e0919560d395b48c7715342fe85db08ba18ec5b483ff0ca61f5c40882db2ba25a040f8934a8c7711742fe86870ac1145e3e7852d16ea0d9404a852b0f9e097417981ad171e06749fc8ba080b35a8c9fc805909e62ffa237c54d16d62cdc5748c0317f24c5c34386dd0d520aecac5439596d248645f5431b96d60d6c5c283ff27f20c6a14cc45d05310d6e6148bc886373054b658c0085332d0c61484f31775097604a85f50d9a58ea07fc09506ca06ac07f831b05e503fe04a81ab06ca059c0f6823c812b1f3c04a80ff0cf1) (ReplayFast.packedGroup 6 0x1c9c0b080ed18d504be0a887c50efe039c24987bd0f92015c642854f01ca0fd47f384b905ce34a46a28dbd025d04d602b8c850a9e0f8c1f083db1a5e34ac694815101ca15f46a2812fa96633a46888ce319a9039e3dc875d00ae3214073939718d5039e3de802f01c3015c642803d0aa615440ae8c331942021c078872680af0d6c0708ca101de015c692805d0a9e4d3c25c80e70f960b9c69484d51a5e125c9d5813881cf038465080ef00ae349401785530aa21efc09c8d2f09aa34a4020812e81c332e49d08c6b00ae34940d18d2f07c6125c09a87b90eba527c650405781c234ac02b80e7197215140d18d2e81cf32849d08c6b01ce33ec60f934f256a008c010801b01f605040f68d11097e1dd49cc8759037d015e9d080e719f6015c9a792b501f607a43ba81ed803600840118c6b183e050468884bf03b604dc9cc8cd483d3015c95a80fb00360084011934f19424e846358c1f0eb2050468884bf273206fea428cd48283122c482405781ce33ec02e8cb900ae1db4a5a405783461f349d08c6b197200ac0708d2b01ce33ec02e85510a9e34bc1f281411a52015c1df8d11097250320a0c0e11a5634bc1f293a1183e050425c89d12cbe126469a41419a5e31ac65080ef226613f2070cc1f01c234bc1f791fd060e008c25740e187de039c67d805d03d232e40df8141274231ac07081451a22015c69494cb092607b46bf8cd480af076c067804107be015c8928a9909721d64279812901d6552a02bc5510a9e0f7c02b40e1a7420194070816c828300ac0148c6b186605040708064832f0e3c219856d29a216040cb842b0ba506fe03d807701ce33ec0df812083d30fbc0738cfb028626c407292b5037f4e840df84731a2106fe635801b0a9e15340f4857d19aa33a416b81bf0492093c05a8c5483db076409b87772a49039e0f680e71a6907b60f681a306ca12e465c8d2b1a5e15141f280d11a5e32e402e92010a010d960f68cb906ca31540b88ca086cb0d9461981ed197202244928d2102e632821b2d42d2b8a07b6071814307e607b4032435ba74231aa0d1c87f1a6504e61f18134826f154c2a682d7034504d62a8854d092e0e92097c729010e058c61940f5a7320094a1540c183a633b467d405d826e32e40978c85026a31ac07a813b1a2204f4697805d0256307c2a8854f0a9a50b406093910972124c2588d29292e349209bc1391a2204dc0988c6b2742321209cc15f18d604e43688d2e864b0574619431b825a00ac01e83df29f50c2631e8d8c8607008c87442f18dca0e4a176c6910f663d3a174c7b70709096e43188710b9646aa07cc25b023a0ee407c42df891e009a168c3710802056486086570c96194432c95b285330a6c0fe962c80df1b6c03742818396208c3ec87f105a109765a9970116e9095e1ac955c84071214162867c83ff14b408641bd8e22409a086c10d06ba00445b8410d807604345b48b7516d62d0c0d3c5fd07fe222a0c0cdb113d104364f486210e3a0a5c153844b144d0266b21837504ad025619b809880f3025438e8078812b2c0c57d80790e42025457b8b01021a0604579852915ea0696935849d10c50606865810d9602117457c92af15ea005453192df00622bcc43185370fae2c2ca8a93a1073634fa062c4872c56001a04acafb00f21c84580845d012a2bd4b7c926a812b01e43908b010a52005457c8a630d0a489a049c58b286e2b4a03cc093243e2bdc30e9233012614d457c8095018a043403c849308fa1b6c90c880922e62a9c57e88650ffe4a7c00a86d480f3025403c818109e62bd20c0cb312e022daa086c093243e1874355871706d22c04086818108fa162c6838aff061e1a94553811d14c60acc18488f70f350436049921f0c3a06946838599063a04320d2c093243e18740c0c4f100f21434285810d853a04061c1846701621d0c8868ad280f311f404a861d2466024c29a8079258a23dc3f940ff8c3e01f41c140c58cfe1a349138b02812b187491980930a6a487c2c48aff15ee2be42c98b01037a2bea049c61d012a57e40498aff0d5603140c2934f0a52162c5838469154203fc87e818b2be22f540a4909b21163b4424b8b1d023a2aaa07fc0d70875031630e80952bf2024c57f858b160e11a407f858f0252049c00d80751f1602dc22d409581262bfc2c8861d24661aac370853b0b12025406281010d1a1e242c58b0708d2257c2c7410196362cb459a8b39043e2c8a062c58908fe1a447a785050f66385c13a8d3f0137045437c40958a76162404a847f0d223d3c28287b31c2e09d46c28d3e8127187491986ab0dc215cc04d8093018a14ec04a847f1e9e14145f087b309d60f4489182e51a7d031658180c515e503fe58396d6818b024c57c8afb08aa00ec4f085e9018a2c042968af512fe11e48ce880b219e084c68b40c58b2614b457e970115e9024e049861d0189026e049861d01360316afc8af681371a4434686930cca153c35586e1012a2acc58d8b230ee629a45468b2c812b2bd49578af881271a9404980950d261a34348868f14ca2cd45b58b311cb611dc47a4095897215cc35586e118be4ea457983b91e7604745574093ae722bca03ccaad155646fc55840738a5a2bd202cc47d1ae100ee2fa8365012a06940b380c5021a1f3c29587d10a5a1b7c01d81fd034e4c8c1228285033a))))) (q (q (q (ReplayFast.packedGroup 6 0x17601780371e4e030c760812d20c65814208805c80a300dc79380971eee0184832802f20da030c760805100be581401b8f27063605ec06e88271ca5018602880c3005e021402fc02f20da00dc79380c31d8203b40968d3709fa041c1f283e307be01843a9906920c641942b6875f0866047c0cb9015060a0c0482f90450f02351448c4051805e41b401b8f2701863b04076812d007a12e483784bd20ca0144083875900be527452e80cf20d1017e01b8f2701863b04076812d00a2041c3ae8803005e41b402f850280a300bc83680371e4e12f483284b90186124c9c19604805f41bc01b8f271eee00bc0b78fc0805f3ddc017805101ce41a40a880371e4e030c76080ed025a00f40bd8e5326a64d348e888271ba611040569045019a41940ed976a805f01440739069006e3c9c0618ec101da04b401e809d02a23ddc0bd817d1ca6417c8e8882704e602b482290151a3e034c180873d020e0e841ec802f0eb1027602880e720d200dc48c80371e4e030c7608fc101a20924076812d007a041c3ac920902ee1e4c3b4905f0312099c13980ad202a074cb55845f0525014601b8f2700a2025e0608fc080a3054424980e720d200dc79380c31d8203b4096802b007a058c7bb8dd302f605f4066906f1ca6417c04b91d1104e4194056904507ba076c04e912500a23fec3b084b901c2047a017c2c9006e3c9c0618ec1025a00f482286f1005e02b406981db29e203d483140e787ea3ddc01b8f2702f604dc83740c382be030a067c0fd20c5030e7e08f77006e05bc79340c182de3dda01bc03720dd021e7e080c9019e374a01bc87f006d014606681d10e7a418c2498668806f014401b80871ba603343d89068806f00dc6e9808782c6014201bc139208a41b409f8f7700a2050c01b906509be04d4a7e942d004603ac760938920d2021402e841120c6030406e873c810b124ca659604806f3ddc0148139208a41b409f804107be00dc8928759010a124c9d08ec12c0a52149b58ffa810b04e4822906d027e0f7c0148041006e44943ac8f7700a24e2c04240379eee021c09c904500a2050c0ed93a101ba40a402d803720d1016e83196051e99014602d942d1f82014443f91c31eee05c4729945f02d9014602d940d01de419402d8fc10186411409d812f20da04d409e8441153e318c9bf942d20c658148348dd301ce0144693413d81de4194097906d026a3f0402d80c3286250b4073412f81de41947bb83eb00b63f040b8920b0606394a077c87f00b650b483683df1f82010402d80c3281a039e760802b1f8241b409e80e72c0a47fc06ed04503b20372073cfc1027a0e9c0c4405b9f82030c25c84d309be13848369065027a01041ef93a11d8200ac09c80e71ba603bc0a0805a81bb03747fd40efa0da0f7c02091c308363f0483691c3208a3b0409e80ad025e076c4a48ca30eb258149c58f7681cf04e49d084d309be41947e084e101de470ca2f80e71ca503be760906d07be12e4077814189262f54b0240ef89fa03bc7bb41399a6e0d4a061c0d10192030c8348dd328be394a09bd5191ca504d61f28061271241a2097ce531f82039e0b88f76819f34dc06880cf018641a48148e5326ca089411987b481c30c046b3901481bb411469b81d503b64054110902881830104a188a9f20c90276760819d208a1bc49cf8cee812f0fac2678fe6810b057c760406187be0f8c832838f20c50176626938a80af188450d402f83ca025a004c05d005e34941f780c119720394235841f001234bc0738057190a037463580ed00c200f42a985510a9e058c61980851a520f043e58729010e3282042c05d086234ca004c05d025e01740048c55086e34ca004c0e11a5202746198057190a037463580ed00c201740178d25007a154c2a8854f010a0024394877f0f9604d420f83c1077a030408e805f197207040a880e518de33a209ac05d025f0304a538cb881c300bca8e8d24813b00bc69284a9005e349402e83ef076a030465c859708150186015802900c231aa02ecca1013a00bc692812f1a5e0fc46958057190a00f402e85530aa2054465080f102c630cc01480cd010e1ca43938753026a315406b8065039e038439b8c6b07ba4e2c8998d28826b015c0bd8c8481c315442a98057190a32840788163186600a401e80870e521dec0178d25025e34bc1f88077039e0382097c057190a04bc0788ca0825f34ac0608cb901ce32840978057190a05f40bd8d211a6631541f28d35104e344402b8c850e22058c61980cd03ba4d5c674412f805600a41928c6a81cf015c64280e718aa05ec65040e79a6600bc6928057190a12e425e8a9f1a5100be0738d2f005e04e406e8c6a81cf00bc2a8854d01ce34ac1fa80c119720544072812f074a124c2bd850f002206a2097c0e71a560fd40608cb902a2039403281cf01ba31ac1ed81351a521dec6a294b30ee2344409b8cd4813b027465c40e78aa2153401783e10746104461980c102c632e206ec15f01b9038602b8c850aa6153c0a683ad1b7a34449f28ce8805f00bc06eccb90183328404ec05702de3212030c167186500be3de802f01ce0184697849701c231aa030c7c50efe04d43e087470f721ef40178057190a00f402e85530aa204bc69595f1017e038c06b80dd00c233ec62a8c330182076c0eb809d010a33a46888cd50422) (ReplayFast.packedGroup 6 0x5042c5809716da2e745a58afd215e177422e8297101628bc8ba88110c02189a04bc0730e3a026405c813f028247541b4858b0a9a1a242f1813316862bc414b8a23123a2ad40f982b30b6a2d044978b4509e6025a099c0b90a2204ccb80810c82832d345b78221173504fe36d8073027e2d0c578868b08f20a5c5118837156904fe36d8511017201cc3c485e907fe04cc1ae8297021a0a04517868b08f22b040f9840f173a180439f413395fa088457a40b9813201cc38e803b0b261624876852b06ba02e45808af913c22bc457f85dd08ba1b6c1ff827f0bf607cc1439509028102e6039871d21da0d0c295803b0d56026415a80b913da04cc497963713d60da420941338076164c4fa80730e3a43b4025852b13da1e2423481591ae902e629580b916860d145a340b983ea0ad4039871d21da0d0c09f82b50dba01cc38e90ed06ba0d0c295803b0d5616242c9809917122da45c5854f0bf61a2c22e804b0b1a0c3c09983fd16b224bcb1b8b7706d202e43d6831c826717a40fa82b50dba59dc85987410f3220fc3ec82dd0c4e085c20c409980e61c7401d89ef16922dac2f4852b170a02645c885930b1243b45ca8b9306ba153c2fd8afb03ea56a204cc52b170a01cc5a4803b13de1e240cf8281126e0d740ac8afa80e714ac0cb813304c201cc5a48b91033e4fe43b5407384ba098411a85fd032e04cc04c821300e62bf2109c25d0266065c109823484c308d412e8b4704c221c418dd18f157909860998b870076312c4109317063508d60cb813304ba08d45c58b87081e162c57c8261171108d60cb8133046a2e745a7819f27f24ca211ac25d032e04cc20780110a5a0d0c11a8af506ca2bf20cbc133007627c429589ed0a5a0e2a099c1332c7204cc12e859324be17f42958b4708ba16245c48877236d04ce296825d032e2dac0998abe832f1444164859306b62dc40cb8ac486b709740d38b4302662ad212ec52b171e14b45ba825d0b260d6c5d5438b80760dce4f2970113d101ce0398365833e4fe457843618a562e1a0ffc6030d3e459c0ff421386ba14ac2fe86d90076308c1b08b8716960ffc22e86530fae204420c968104260864004881e86c31a240cf93790bfa43ac44b856086b72e645a98b8f215e202c3bc85fb0b122e9a1a8c58917450c961b79549218a207218ecd7715f10c6e2968b68861300ec4f5425d84ba2e8211ac15904690c1e06b83d2846b201c8eb8234860b184c5094303854e36cc0564301a6ca364cab4861128b5047e093812900f6008c01081c5023d0b9e1b88aa6801f1874985800e85c3035c666406587ee039403242d79cc61514733429380f20e0213fc079144109a600a8a728087359465780431c3d099e30e914a82f305e40b98e1081c336cc90182cf01c1098e7b88e4d02e23eea0c0c18116e1090e9a9829b26c908f634982e10cf9015602a8fb284670df4338422b886a28da112c0e50c5e1014b2840cb81960864725413f87fe04fa110c19f27f1080e08b925283db1164097c0ab025d014635991a70e42026c02841d38c5a18d42e940df83a2037c4ab82bd067d037e06f9421235e074c0f4c2bd232e1a4c372833b067e4efc18585d100ce1c4c33e41e583e615da06fc2bd22020cfc10380df02d9078e15b92dc83bf24ec5c041dd8dca45dc06d87f901f907663908d0683a307440ebc31d022224220e8c59b00220af434986e503a22f84623852e83a307448d391ae83a7045429741d1857a1a4c37281d300ca11940e841d3857a1a4c372846703a314ec28e867d0d5615020e7c3510e11071e2f28ddc838311fc1b041bfae5a49aa0d4c47710a60ee427984c08347082444a87bb04fd065e5c58bab026629ea0c4ce891eca125c7b0417782c60586100823d28060cfc15e862a82bb15342a78bca828320f4313413fa37a475c98e413d876e170a09dc1f5069205648778c2d065a45cc3278865128504e6877885b233230b209bc7d510da430c2cf91730cb504d623e8a9a825f1acc370919f0e32427473585b704ed04b61b393670055047eaa9858480cf1474033410786d258f207ec0bb0c221cb207dc48d073103d61fe86dd03ee4b2c306883081df17941ff843e81db1b746ca40c58dc60312073c6dd150d03862838b7e81bb0db42b740338bfe00ca069d6db17a9021e222808681a31b841c640cf8cda1e2a066c6e50405030e644896a8017002ca0240c1a2fe078c1e6800b0c2e114413981c50d6a464403a8d5c813b0dfc0ef40978db6090a047c6f704d1021e06c822a810b1b9442840618b262b2a02fc6670af1017619d82c52569016e0908127091603ec1b040518a6e1b8439082ed13fd00de21c88910d3610ba017c621038d00ae0158087006e3c9c01785691ca500be8378163005634dc6e980cd019641a41849028805700ac72980370f2900ae837802f20da00ac1ec83e52a3241a2015c051005e017c832806120d2470c06b8f7700b6107c0b18dd3010a0174028802f20da030c76080371e4e025c076812d005600f439e808f0716098a02dc0d7005e00dc79380c31d8258749bf801f0106374c02d8085011e025e0e780dd029e0192047c0ed025a00f4a70408581ae5c1a030c3f72a31017e01b8f27012e110406b94ed2c3a505c6e9934d1eee023c02f83e92a31017e69b906900ba18642e9856704e9)) (q (ReplayFast.packedGroup 6 0xf4a06fc35501bd0e2e07c825c85e30e2c1a0429581e6406207cc1bb0c0e03e2001c00305e104c609889eb023a0a521cacb9114ea5dcc4f743939f1e3d140bd8e6a871f21e4137438d863a1ac21c5c20725390dce00a81fe86d70d5418542df87963dd2003c6e305be001a070c52306f1004600880e083bf00440ef436780225dea048c01101210d960088c4880e300440384363802215620f3c01103cd0d860088d5e86bb00442a5435b802215921a8c0110f050d160088838863f0044b35431d8022480a18cc01118350c260088a6085bb004450f429780222e7a148c01113ed0a060088b5084ef00444a6426f80222b1a130c01115c109760088a3484a700445d2424b80223062120c011160508d60088b6284670044522422b80222cfa110c0111759087e0088ba8842f00441b34213802229f20ffc0110a5d07e60088a06838700442fb41a7802230120cac01116e5051654b978308d5043e0088a25145228d45198c2b144d03566d58d9902de3682053c0110e490226008849503d64e840b693532b32051462e88dd01121c94841408981aa02249a98243021e08149e191a3014e43ecb3e410f848603549bf808926a6065413780a70bde08fc18f857f021e1e7a0cad3532cde4d920a2c49503d64e840b695352a1d04fe0088b96825b00445c6410dadd2498c8c64105876e3732026c589009902e6b2d886310221f842ec84592832092c32b810480e700443cb406f80222bbc5d64041802204b201dc011170100e61fe87568027051442840118076010400889f50072004c38e8011007601442c9972513e201cc01d852b13b2276cb8089dc808301cc0208011042d0106020871d0071010601c8013243e1a4c0088363002a30d4020803b0a5604fc4f64041802214ac4fd8b6a80270044009830880730974008803b0a5601cc4f789ed13ae160c4f281a713e90046008852b0a5a2da4086822a8023004401c85ed0e4658ec295807314e500e6008852b171600440209639002600ec29580391b662ddc5a38af908ba07d40ca806f16b202e45c78d5510e226e20cac52b125e2e3c425852b125e26e45c7403980220104b1c80130a5600e460b8b7715f224bc5c785fd2d0220f485489b88073004402096390a5601bc01c8b4680df14ac2ff8b58807311a42958bb70bba00ec0ca82a70ff60ff40398af914e607d41b1806f00720d8438e90ec832b14ac5ac852b032a07d457c419587fa14ac5db85dd017200e62958af9171e1b7401c85cd0ca255aa05cc3fd0bba14ac03c871d00e61b744418a7306c217c4b1d406f8bd2115c6828da480830044009852b00e62ddc1418a7280230884008804100de02e40ff86af1592090406e8b04817302e4020822107fe11e438e963b0be2144cb80880b158207e406e81948173010405c81c303f31c740fc41c38082162c11081c3002107fe0098b828173088400880410172162c0e1c06f0b122eac39d8ba081731c74b1d91d50be25c04560838101ba01e2037c01300de070c23c921722e621cc46080b90b06370a05cc58b0d5a02e20e1c479242e45cc439873b231e2b0205ccb7f06d21bf41488a9080df11e490b917310e617c40d3963b236e1c8c1a8404180e600440208221118214acb808a770b26069c05c81ff14bd01060088221002601040398a7104ba29dc10f892f14d9010611085e9002609740398a7100e617c42c4871d125e29e461b8a6d06ba01bc0fa8a628023084c110801306c62de40208abf06c600445ca83ff173217f435181c315f608ccb3b8871284908ce2a6854f172216245c941c38d5e070c1b49244844308cc5a9822108f21cac5784233844201cc0098b450e3a24bc5358af116825d0c1b1858312fe43b45a79173169617fcaa0422180262d14039828314d506562f48aff04a609fa05cc59306a1004e2958013170a084c5a483ff06c600445ca80b92d962e6205cc01304260d8c0088b95002a2dac5a4852b170a010638e970121da2e42009c52b00e6004c539852d14de13cc25c8a6b119a46fc4058a770fae01cc01d89d714d617a42958a7307fe164c53d80b908ba1aac20a839b0329004e2c1852d008212e4110871d0fca48648b9887300262dc4b648b74802748648cc881322e621cc27991bf0a8e11745d58b9d0b12004a110c52d008200ec2958221021a27a4115cb4315ea037455c422189e60d8c876852d008208845a5921910122b043fa92c484435c043438ab52c8a07e4578404186c614ac5b48b4709e611dc2c18b8b008243b411d8b86808314ac7bc871d171d00f6020803d098d00de01b8276842f00ec4eb421380e629d20cbc52106f10506119822a826713bc56241078f4a0c6205cca7514fe29c44748a6e81332bcc512836b156d025e929851f022d01be2a7860500dd01ce29680730e3a1aac01d80b9012e04cc1b08099125e14acb1b810713d9026604c80b902660d8401d852b13da2d1c5b48d0916b104ce04b80b9007604cc4f8834516d904ce04b86dd013201cc38e86ab007615340999743027e07d42f1819f2c7a21a41b49413105d04fe4f289e9043e279a099c511012e01cc38e86ab007624bcb1b83692c7a0dca04bc0b9007604cc04b837313e104ce039852b0e3a04cc056803b15f20a5c2078db2826700ec2958af9052e103c153409781720264039803b027e) (q (ReplayFast.packedGroup 6 0x26a402f807f156d017e00589a908d2092402f8b57023a2a848e5812280bf002c4d48469049201fa019c2490016017c58980332c3614d45ad89a908d201fa019cabf2ac229d415986ab170a494c0198b4880bf092402f8a752ac21ac202fc2490d622afc15980c304921aac0059253169206445c2803383ca487c5ad80ab153a00cc5b5839b013606c402f41e5802e0da40008b7908c24864187879d1011064655f800b2c3614d40c8812916f211a44d48461023a156c78a40c39912002c4f781e5018629d20f2c1f3157e04fc00b8369069615dc5c98589043a2e42061c017157e0da4061858903ca2e4a10fd6db03fd075e005800102ee0424633876e826f0dd409b41cd81220f0a09ec1e9235d04ce1aa81d6824b0dfc13340fb86fa0952079c40901f50306877832b0b4a56ea038c223027d01163578044801704945b880c11602002c03883552d6a1b34015400b843e29ec34280c1160209445d5813310b6466443191c70fc209345ca8ac500e21a44079818d169e28cc16792cb242e2dfc5b08475108e002c1db85c3174504ce03886ed043d0306126832100e2087c562813305764792038c24d024a087c060832102b20d1c5b883e500e20d5c5ce92bb169d03061328b01024a1aac5b88b95158a0a5451981cd05421f74412832d16fe2d3c9658b61018214dc5d1813d0a310cb615088250fe62b14519824d08fa1aa408e84c7076e0cb46388ba2865b2b1410f812516e20d0c30a85890b0a49bc5ce939311ea1a741598a7a85430934305821e839b28cc1a18339039a2e8c07993b0852b0d0cacd41cd958a0ddc2b981bb039a0a52132cbab04a32b14126821f0ece45445a7424d971614a40928b70848b5b943b3423d88ee5052092c21f049a091410f8683024a2eac82e8ac50d464d5497e4125847a2dfc1228b01043e1a0c09289f52abe2b12092cb95043e1a0c2438533169e48a443187d70bca1acc24990cb16c22a2c234950d2502427424b82a109e23b3c09284e8848b0914519823d16fe087c341825116c2524c5d590cb11ae2e2a128c245146608f45bf821f172a1a0c5a7922910c6216c43287e121521cc495486af04ca2eaa122c21f048a09365c592af169d091611e8b7f048a432c5b04245972a087c341860d01562d3c9079228847b2e5410f8683169e48a443087f5231a2b12119c30f09e2341a0f7d37f07b900d60ac8035068e0ad42d285a3065a475cabd40c18a6e03020bbc35902ed03660c38a4c801f4dfc00780d90d7d05fe355924e81331a841304025aa56163a00bc01707a61aac38b861b16ae005c4b783d316fe005c1e986ab099628a400b83d30d561c5c30d84cb12de2de422c802500ff02ac09140258e2e186c6a684cb24464f7c0e7401783de026435584cb23aa591c00b81bb06ee406a00bc1ef002e0ee435587170c362ada00bc17f0d56132c8ea964700fe07bc1f980990e2e186c1198025203a42540dd84f3002e2b42012c6ab099602641e987170c3625bc012407f82fe1aac26591d52c8e07bc1f9809907a61c5c30d896f004a005c5b083b9212a407427981bb15ad00968ea931507ae0f54012807f274a0724128417f82fe4bdc1e9800112de03ca0bfc96f0d561c5c30d809903de0f4c00091d5140a05fc1f3907683df47544b783d303de00045d141ef87ee005c20341ad878238ca00bc6ab2db61a4404c83d30e2e171c2db84cb12de47543709647121e0fec0d680ad049a005a0d6d6db03de4e948a082a70e02476c95981ad094a08f4122440787e61aac38b861b12de4754200c25317462d7c6158b6e87e747541f98b9287ef0f4c35587170c3647549d443f387a61aac38b861b12de47549d48b5b08d20ee4545909081331aac38b861b099647541fb8099149629041dc886b1056473c2278a3a8133026435584cb07ee4754518823388b2108c6e0886a81331aac26583f314420f4c1fb80010e2e186c2fc91d50dc2290c1198a170d264ea43698099121e0fee920907684670004352854f0466176435586e12a0227344318477238e28fc2ba869118c212ea1f9c3f70d561c5c30d84cb14721aac1e987170c36171c26583412cbe0e649a683f287ef1aac265896f14650f4e1fb86ab09961c5c30d82ad269a0f4a1fbd2f70dc20bb4aff81fe85a304b411a824105a209721f9d22318190b9e46d82e7143902d634289fc8037006c05a43f193a25baa1f7c5710dd10fae1ac816c84bf084c148819f052d021e043825e8007000c6a041e183c219f21f3cb7f07722d821b2c11d0d52584c26240e581ca0d921f2c34913e90d9607180d71bbd030600580c108fe0d921f0c6ab07025822104c37f2666017c0b4959a840b0814104800687bf27cc53c834b04a50f766eb8bed17810e561ca813e87b7219c43a90c6809b1acc02d804d09d50f66850805b1076091a0f4c35503d10f4615189a682ef5bdc0bb43cd8cc65ba21e5d16d0e5e5b048ec43c7852227944f692bb13e10f0e0388a72878339a42a28e64877f01f403a85090c610ef635b8d92876730e491443ab8a2a215a1d4c0ab22750e9e8b6872f0ddd05fe1b88b00801f003c35f4179ab3e3a4a045c08b02f23d1c045817902fe388a1d2c4ab027d0e8e0ca8d9b16e2289c05c8b5487431b143d942ab8556255a1cec165067d0e2e129826f071608d21ccc1cf269e) (ReplayFast.packedGroup 6 0x28a2026ca2d0a6a14cc294810e803700441bf861d00a6020485c972103861624a1b40118dca00441bf861d031a081c092805300120d6499982c3286e006c29d88890b12070a00dc0110c3a0dfc029800906b2023c005804b26660b0ca1b867b03fe082410386e5009a01f42c4835a8023003c0ff801b0022002c056801500b61c4403f808902ca0152044c711140101fe3558691019a1b949d08129024214646b48be1012a34fc50d8de70ace0b0c22182cc80b700240b2805a80370d64005800f03fe01fc00487110112500c00a801b0a6e28ac12e8a2314522864913401b8036002a044cc890dca058c9a983cf05da04a203fc359191208040b081770146059c9a9811b067e4efc24886672cbe264401391fd259d00460058db3051a2c4c18e8a1d13aa1174b4e9225255e13c451380152d2200c4342834b05664b7c431885b11e6004451287d7184a11d44628a3080d70a9c1ec86672b29016e2dd805b011501761ac8008806704a49d08bda8037289412e8a2d142a4b7c51540098672003c005959b25c24d4419e817f067616fc1068667058a009c51689d5142a287412e86d721920d2c431885b0fae006c2ee86850012576cadf839b144e288ca86823d1269006e9a889d525c2285412e834b067206d4517819f1eae3fd40b9817d1f2a0174780400f803609249a082a71912048400796f7274a42e43888a890921006e019824902ee002c00d828700d627b4019800b04922c4c0c2807f102a152422e828c80ff0c74987828c80d7003c019800b00360a1c36694f900d61c440b2830a80d7277c12486ab2e425824a0781c5269a279c9a782ae8067006c00786ab00661c44035807f01121b94185833f03fe1a440ba867c8113002c1a18249063a17645898601051a1174a05933a80ff0d64100833f00d701fc00d8033001e1c3c388824905860cc4162806b015605849a980888157003c38782c3058a01ac388867b2dd60cc415e800b050e092418e89d713da1a14044935302da4e8418e800b051a07fc9138b0b0a0d02262488ee1089901fe005801b0066003c3888287049201fc15e833106160224055831d13ce275c96f89ec81570c2c162816126a612449d081291bce07fa044c00b0036003c3888287049227bc5ad816101564d4c23489a91cc501fe005800f00360a1c0198089049201fcab3871124a6279c055845908d2398a044d25313dd01fe03f86e517c2002c143824924a60c744f389e90bb202ac9e988630fc21d6c146407f8686002c14382490d5601fc929831d13ce030c4f586c9185627a203fc35913dd00ce01984810d5600cc38d94950016006c143800f049201fc589831d13da279c2ec80b90c9a1a149f7969106861e9a03fc03306b20222019c07f0036003c37283a1006603449a8800b050e0924589831d13da4e8496a89092986275c96f89e681a3595c29981288067003c38686ab01a2582429990b900160a1c12486ab13ce27ac08f803281a30d0c005828704921aac372835916260c744f686d712560e9c42d883f2332342c4f3853713d611f442285af2622317c4ef89d70cfe5052061c00b063a27b44f58c2f13cd01fe123824903d654ac005801b050e4c44b9090b9181a2c4c18e89d713be116436b86850566279c29a84410a6e27b4aa389eb0cd627ca00dc00f003601fc36080d080ff006c0b2800f00fe030c00d82490e2205dc02ac1bd29f2057c0b18941277e06bc78c8eaf2012371410d8fec8037003c06187111402003c06182490dca002c9d0805526a6006c0b6833100962f8408284db09310416a0381fe80ab4e8400780c30e221aac37280550d961a440978851019a3b2c0e08e27058609b450d82cc80ab4e8400780c30e221aac372800b02460cc4025812f02ae01540828b6b09c642b40c4818102f23ec20c0c1711c85055e0ab84db08d25bac0ff415794364642097c6c118bd041622481048247003c0618711061607fa082c05508422d6a061c0c30116030c124805b0b7503e6259867c80b7006ca6182f10176199c03a805a8037049c09480750035030e12480c301ae059496d40c385f6059402e407f801600540f481fe806727cc07c89de801f00cc8a19293001e01fc5ad8b93157e03e45bc407f84921aac0199293002e003cb23914306d21b94005807f01862aec56183b903ae109c4ef40c391922df420082d9234101fe55b88c916bd003e00b803322860da40058677001e030c03f8ab7046e04ba061d29303da2d7a03fc1bb18e21804412882b105a1cbc8e78733075208d4b748b5480bf1164212400f802e1aac01987150b8e16dc949914306d209240058b5b17262afc05581bb04b22c4c1ac800f0f2211a44d48e3a806700cc12486ab0dca002c02f807f054e030c000838d060602b4143828b0512141c44089df023a04340c0869118c23bac7a1815709ee13d439e809b1d09030e00b83690016487c06182350522048c21381b105da0412061c249054e002c2ec8303015a1f7c22c83cb0fba4b0a03fc05f00660924005956100fe487c06181230bb2366cb2d886310b620448cc81e503220e8a0f2d69b16b10646a0890af1681048e09682352dc60652061d21f0dca3d3c1768a9721fa280a03fc00b0002092403f846124a501feab08a972f06503487e83cf26a60eb41f5405fac3614d4124800b08d2)))) (q (q (ReplayFast.packedGroup 6 0x519c3cd87f3163208cc96240218bf605642ed845d236a5024405401b868e0732005c05b045d001e08280210d5604bc414817503d20c8400385350a6601842948511023e118408b93a92c8e494c9fa80d30142002c0578d75005a006c9bf83230b9202f424180ad142201b402380831b9603c40b7815b1f9e1d8a057d2532dbe07b41ce40a180e22daa010c10502ae05d4003853500c214a404586e10e26047c36986930042028405c855516d602bc14a83ce817305d42998021014214a45b58535000e018438986d30d26047c04593a1017202bc070d47b024d02e604586e10172038410b85c511550386370816d0b8a149a057c1b500e1028600381750e26018436986930122024a010c175000e018438986d30d2602440058021012705940154021812205d4030808b0dc2006c0438020801705d429a86e1102e0a5400d400782ea14cca068535000e07a454b810521fa20a405d8092800f05d4299853500c214a4370810502ae047c35583810142045c07f80e127e64ea408780f3040a080c00388270342147408340078d5601840ba85330a6a04140ab8381014203843708529023e4fcc08b93a901e60814101817901fe043ca0680eb000e006c0f380e8800f08140058c95015e05b4003820f05d6066a074c3dd02d603a2075c2e50a3a2412050d40d028a2a5c10490fd0302052c0d1409382ea006c0ab810501161b840f4851d0b8a091c1d283dd06622412010d1c3042e22ac0da401b820a0f3c0ba8533024e01f408f85290252008c1d886ab0dc2041403089630042503407586932cbe4e840a385350b8a045c08293a900ea047c0ab808b0dc251ec02480930702091cad5828900360cfc2ea83431d3202b40ed810b1aea1c2c07e838b0df621843fa80a109e6376c80140a181422efc1274093812602e4118414782ea14cc0a3812900fe045c0a6c0210391051e08283ce820f1aac08286e10d26045c0f08d0680c3041403040a1944e28a4518888714490186294808b2bf2438c12c96a7030205341fc815302ea055c08b810710fe08241bf811f06d257c45fe84f10dc2068c03083430a3a1ce415880a101fa051c5a1819516de2d540e38b6a828f11dc0a38af102ba2d2c55a86870985051e23b807904762b04858829681fb2d9c5a28b7b295e00ea050c9750142051c5b340a181422d0c5b7973916a902860f7918d01421fdc34187e101f907be3228ac0814311dc8c686a90fee1fcc8e3937d0141068e048821703de05b20a3cb45073e2dea083c529011657e48718259017657c40c08147079d03f601d8253046a214c14040878b7a021c151404383b6041a001c04303d60b0c06b89292be2062c053807d019e1b0435b811f022e027405180030ce603f40d1961d0556139c21e8c8e855719ec33983970b720a62001c0d70556564c00180fd0346587416282cda26a529422342c599ce07fa161c929014e030a157c27504390aaeb7582e0854f07acb2f8340854745dc0e142a1846a115c14040d981b247fa14fc24d032205fa145d12f03220a2a127ce2f1f4e093c7d8429d853212da14dc20b00d10a6615b81fe852b02ac01b417b9e3a3dac0bd8e46827304e4495422583fa0894104428d8112316404b817c84f3022402d81f284531874114421b8dc6086c0bc827906f100465c78af915ca2af2005c01100150a2eb34800a8013188400440e581ca002a144c2ab00150a1e2af800a84f30ef400540df81be002a138c3d1001509b6363800a844b089400542678dce002a0e8c1d100150146028800a83a7074c00542658f0a002a0ecc1d9001507760ee800a84b3192400540fd81fa002a030c0610015095e12b800a84ab58b400540ff81fe002a128c40d00150406080800a8127024c005424d8532002a123c6990015090e6f5800a847b188450442379382002a118c3050015088e13c800a83430684005421dadba002a10dc85f001505560aa800a8413364c0054005800a002a101c62f001507ce488800a83db255c00541e584e2002a0ebc62111c1071631086608387134400541c18e3e002a0dec29d001506d6ab4800a833f0cd400541918936002a0c6c62107890626171800a83030e0c005417facde002a0bec7f9001505e63ed800a82ef1f0c0054175a34e002a0b0cfe50015055e4b7800a825f20d4005412585fa002a091d1df001504862c3800a823f164c00540a78c42029a08bc58b0015043e14f800a820b1c8400540d18c86002a067c6410015030e31f800a817318e400540ab8c6e002a051c63500150276316800a812b184c005408f8c22002a045c60f001502262f7800a810317ac005407f8b36002a035c59900150176151800a80b70a6c005405588ce002a026c4650015009631081c28037191c005401184860c02007c8fb24760eba004c0090036003c5118a2b04ba013400893a526820a9c00596f7275a28b422e930f2d3a322440a84f1024215241a68711004a0bba026c01100120174153400986fe00241ac801121420dfc8e8806a8037004435586e500360dfc04080cf001208c40e189170b1220ec04e401b801e01340088203054d004600d8011001e28b402a8359012e0c2c29496110a6a043a02ac00f0022006c4ea804d0016003c00d8a2d04ba288c00881e9142a1a14b2d88610fea28742948117144e1a548c68a2f099a) (ReplayFast.packedGroup 6 0x266c53b40e980261bcc01280e901e32184009868316ae11dc0768ab681d3004c3798863102217644898a6d133616b431140e781ba14a401686e301d20ff42ff80130bb21b5c5b58b7500122bd41d98d0b0c961a046cd883d105e039c5b681f5144e08a44f440dd805a004c06e849d04b503a60d2801281bb17f4294802d01ba2dac5aa90cb16ce212c8ad40dd805a004c935885b21520374865918f156d0376016801324d6216c85485fd2d92037437f4013827e004c11080e910e20d8cb7f40e98026088440880e881d706346e640138dfa004a074d3eb0059004e004801281bb1a8c55d40d98bb2036400a80dd21a24b7c53f40dd81922d9206cc0d916aa2d9494686a3156d03662ec90d112ce2dd2069c60110c620442ec93e88193216401640b98282439a05acb0506ce2e843d5885b23324374616408d820a017c036c06d0e6a0ca403cd151005901b65828159023e15aa02fc105171e04b40368af900be045c5c4406d820a2e3c6c1886d0e5e01b4af58a7280db04b43429229005900460088a7280bf0dd48c0886d023e1cbcb46404ba36e094a017c1732559004e0098220805314a40ca4013827e090401485290052004c000802f00ae53a4093853503be00f47a0402f8d5600a4012801300960e04888802f2bf614d4a1c826f0d9a0fc41398c7480970114000803d20f101161b6826e805f00a40128013000209bc02287110076047479e934f0b9200ba022c001213600f601d84f3032900be7c48fd902e20b5a014c12d002600ec137802d005e09fc23e83ff0bb61aa409f845d243230c440588092332433c3eb91f90fea204c01480c9082a00f42a383e309ee0aec354836d11ce04d42098b1903aa0b5406c402f805a486440791cd068a00860ac8240802700bca7482a10026008401685db05a25854366853320a500be00983812985004e02290cb06e600840228537219600bc1a88012805f00bc28c81fe8027432c29b921f0dc2414c3628012805f07140eb802f04c5011601680450a6608d41fe82a100f2176c09691bd10161f5c3f08415089e0e6c1db81ff08fe06c469f93a1116901161508021246253a436690528027004c58581fe804300840128533008a53a413b813f04de14a40ca89130122084c83383110626012c0b5816902ca040c84c8de31fb23e2427c818706c10116865802180be00b4036921f0a6e09040468045027e04b40108252811b04b4016825d06d2176c0fb8601113e0eac4a5880a80db017c01685db05a20a841b4802d0bb6092403c8235025a09bc1fe85ff237a037415d880b07561f5c40881fb2ba21e3c313405f805a176ca6182a129d2090411a813f00be0ff412e960b025a46f424e880a80bf0dc469c80f4805b00b4140403586be034a016c02d15e200d45a3815901d2006c09c80b4806b03a42948ab5005a2bc453580b5011a2d4c5a18035168e2d24a80885b21ba218c3f082b50d0a006c2ec836d238a02e493e85ad0b662d1424396ed168201b40b8805e81d302d400a8b4301d62d1c0748ab481d702d42ec802d15e20564b1140e9816a2d24b74810d10c62d1440890cb1a162d0205ac08d16a600b45788007168e04ec12889e4805b02340168b5300120414414402d969200b40468b53168e0024003402d94461b9404680b516a627940048359040205d41388157020a2ad41b480e9050a045c0168b4d25e22d02074c089033e07ccb2840b5a15608440468b531682002405a929f1a9102d60468b5300122ad436b886110b61fd40ba811f0a6e2d2c5a2854d0d0211f40c79415231a0ac45358b2b1685023637e80b507120234074828113ca288caa7931114d502d604680e90502081c4f28ab50ece21b439790c924a229aa046c0b501d20d6410082710dfa022437280eb02f2016c991808d274646bc0aa90b9016e064413240eb8dfa316407440b5816a0dec55a40b581d62d0c00a82810bb229ac05a8ab481d70f3414040e9956a2bc414080e915ca29aa074cab515e20dbc14080e916861a0cb27811f16962a4c08b8b4c81d300541b78281023e2d2c34085df13f9034e0fe808900b608fc0d59297022e07241c2817e80c7018c10c82151b5d01a603480f90b5502f60e986d280cf05e411381c10179009606996ed08a6034c00385350c3650e407593b100121014371858900ce00943f44067800e002422980d30a6a186ca1c852901d603a40778091080a5b5486580010b02123c33d83c929961b8c3198067033622144e882df02be2c42033c45301a6001c00485350c3650e4202806701660f82077c535080a5b54003858125261b342c4867b0c36002437180f701de558c11c806704f60f82077c0252e46064c50540eb81a65bb406984530a6a1014b6a8487091a533a074cb6b08ba2d0a069c9a9000d030604083ae81731aa436b8477231a1fcc39785a1109102860508386807308d4140803904b902861c28122810750b43e9406d8bb2116442e402d820a016c3fe815704da43e40c4802d0112047c9bb402d845a3224276401780da005c354802d0cfe239a00bc6ab2bf609bc0ac801706d20304190834904a2277a036d21f002e0c841c0914306d21aacafd86e1168a020c036826081070c8400b836901de0d2412889ea80db0aec06e83ab03f207c413c4061820201ac0de402d88fa056400b83690576)) (q (ReplayFast.packedGroup 6 0x41400380251052094402040258002041435580070702007c01294f909f6087a018c00102ea0414003853b005a00cc0248031052501263498001020a001c1bf8009003e009415e83552dbe341c133833e806700040168abf023e00cc36d813f16f22e4453a85a90d5211f490c854d2b2100ce0008007170900c600b8b84804753e4000853b02ea008c01891af09f5008e07180228063000429d817502be53e44d9800902ca058c9df81af120627e44f389eb2d9a27b2011c001004a007c87e94f9054a033c230839c803f07fc007c001001e14ec0ba8049071200c408b8023003e1242011c69100660214011917d00fa03040be401f800201ac00080490d220024012800f0a7605d437280311936047c25a83af003e02dca528389005a081c8d795e7152e0d0c05e80130d6e1dba018c0490d220004007853b02ea00240128031023e12dc9d0808302d2059c19182df2546035450082190cde026c36684c90eaa0f1a024c00f0a7607ac2e48494806305d415b400f804a0024018800f0a7a012402682b70d22135c25b404d809200240128031001e14f400082a70ba2047c157404980120094018800f0a7a0004024838901620792024c009004a00c4007853d00020124b5a8389011e1a4408b811f00d64fd40c08223059a044c0598273053612da024c009004a00c4007853d0d9a00040478691004a037c08f811703025e0c16681130539003e000808f0d22124c37286ab020a055c08f882903b2318406f811728464af454b9783075a569400784b7023605ac24183951aea0124023816f1b12372447540318d22009400486e50002013402a803102ea1aac0828157023e20a40ec8431085a033430f811728464af4101820b041a0cdc034403180020344018853d00ae1244000808f0d221b941c48c5f024e04a4103827d0d5a01ec0a640578a7a1252018c00101560772012c001004a055c95f853d0005009601286e5000200c408286b90d861a5c29e805727c252f40f24057801214f40ff849126ca1b9414c84ad00ad00c60008025011e00c40ba81ff0a1a01841c44031800200c406f8009257e016c9b281ff095a05ac249850d0a1622941ee83150302066454b809f058d016e29e80310d561b940ff84ad09461a4402bc16d066219f2018c3690002009404784f100121b940a886d127c2057c08f89b3006214f463b94f923a213fc0c594bd0d5620a4348850b036e045c12180bf11f64afcb2383b7072e05941588057015a10ec3128333026209aa02bc17b00c6277c1b289ea8063000401280e52be1009600086cb03fe1a44286802523a213fc9f094bd0386045c35e93a91b0203340b284a9277e129a012c6cb0a764afc08440158002047a009c13f16f229d46dc8b8480130024929401185da07fa004c009000205d40c4853b00a207fa004d253057a00040c4820106b209c40448c5900b605f414582568003004c01680110012015c00a8001004a00c400d8a7502b21a14973885b233243743f5836d157d00c6012801100122bea012c02d0026015c00a80110012009413f8a6301a600c2012c013005a000402b80150022002400d892b10b6466444f400180022e1400880130002015c1348685002a002457c8a5b005a009455e402f805e4f9a012d22910b643742ec836d004a155a008c013014e00440628001005a21645b4826913da432442d90a90635029e01680c516ea00444fc8013002a29fc342977301962e82008c01100022e3c0628b75014e00540098b05003629fc34285d90dd6216c8cc90dd185a2c12008c0a70002004c06c80110192004a06cc013018a0004016801510b22da2053c0c5000200b400980a7002a2da442c8b74814f03740748ba10a9a03145ba802d00022e3c0098a7f0b521b9456482b301ce03b45c18505014e2e647a7867705da03ac06c40ed8dae11f4354925d243103a6009800101d10376009800101ba03a601680e90d0a216453940e98026000401687a910b22af206ec0dd0059039e337925281bb004c53f8685019716245d385fb002617641d98b98818b124c02bc1ff0003004c29480dd01ce00040048b9916ca2dd48658b83021a2b22000c0e701ba14a4016801300022e645b28b752dd2218c43088110fda015c15c8ba680af2dd45cc90cb170648e42c48ba08003039c294805716aa432c073852900ae2d5430d85352a1e0da457a8b6b005a004c2ec80011b3629bc4cd80258b5a0eca000c52901ce015c5b58b5516ce000430d85352a1e0da48a186cd15ea009400982c907c22ae41f88249057604741658f3d1e823c84609841d13d2071420d84f717ce0d7c69d80cb0551015e073802d0a52015c04880c515e6039c5ad94e9002617649e9802512262d5c00080f109e63562062c0130bb24f4c432873110c620443eb882110c2009430d8535047a1aac0748403018903a600986830bb2458c31185a70bf6180413f80e908ee03b48698abe81d32dec2c48b7c80af00b400986f310c6204401285d900ae09fc300862280af1aac37180e929d2015cafd8535038a5bb486586651146304c24840e9805a004c2ec80250de6218c40880e90b4e188a074c0e70d5600b400986f301d20da4b04940f01e103a6073802d00261bcc4318811104200942ec80e90c3614d420284472dda432c2e094cf22c6188c2c480ef0b5a) (q (ReplayFast.packedGroup 6 0x53e401083690b3e45cc02580651a8a00b408889b3113e0902010c025025a008403882dd06fa2ee412e4021a62200847c0404b807a012c000818b23a2039406b82430116137426c80aa809704440a789b300a100f60428002806f03040574025800201c40098529032a0094865803b007a11dc08b825304de180c6dd4025800214a40ca802d006e084c0388013046a045c304845507fa094c2a7869f004a1abc243813d015609bc12092eb062e21c412e95a704360a4201bc037002a0a5a01bc037002600b402588230fe214a40ca92391a1200ec8658234809700dc0e58028806f0a44000808905921b8c03880bd0122090415a834f04ba08241128237006e0182013c0a7096d002e000800b016e01c408f86cb00c61df41cd8027016201b4bb98069001202d2013c00100e2047c031804f001b5c4c016400b80021b3408b811f0d96002c02c800d00be0a5c129804b0482180c34f887110da20848e387e30372009c04681950d0e5924137408d8592045405891fb05f20e6c18f819d0bc6158a013c001238e045c129811f052e0c6436580cf013a028c33a82b1057e0b041378c7104ba225401390bf032a02c41c8802d03a617840f882da80bf000408b811f0d96023402f929f10b642a405987d4811b02c41cd802d0efa5b9c997405f97360bfc5b640598002017c5c48a2b08522af2006c00100161b3403f811f057a0d54aac82f48017000435b8117023e1b2c0068001018e00240468319052e084c129804b04821a2434f887110da21cc15a91c70eca55cc02c84630fc6065401d83b70372373408c80c904ba002c0bf80a906d205640c140c9885209ba046c0010012023406491b710da1cbc1d3929f00362bf2064cb9b14f22bfc3678a30818f031c2b885a90dd2216c85491b7173629e4bb989f2801b000402f812d170e29cc51585df001a2be4004977313d9031e14b829104264de402540c5809e01c42f293d310c21fb403c923900c50306103833e817f000405e8008811f0004282808f0a1a005a047c08f00050266351809880eb26341f7404585ba011403a40b980b6013c031806d1a1201a2003c007017102d600380b4806b001c01a40bd800e0a3205bc007171d01be003806e8167001c46e40b1800e078a055c00705d1029e00382b68143001c951409f800e150204bc007159102560038386811f001c29c408b800e14f2042c0070a7d020e0038b0480f3001c5c14075800e08aa038c007044101b60038a7e80d3001c4fc4063800e2e82027c00716e9000e0278393000e018c0b2815f02c6013c0018323104e2f8a031c04f0211015e0038002809f013c000812500c632740a181c300d207fc02b852480d31a444284063809e004c3b78001024a1d2a027c06300d20fd49f0804f289e0eec03483f52a2e4f84248406980c6000403682f700d101b6a3d80630d5e000409288510cca13941f486af0002199434884e500da045c8a3406d8a4a07fa034c1171de9018e40b947b01c2000424880db0301018600380010142073a02bc6e30cca19b424388a280a3001c1c24049800e01b2017c00700920d2c2f38013005a4324431885b10ca1f8485490dd0e62014402b805b176a00bc582405b800e2d9202bc68517de55449548aa880a30124016801321922194398885b2152218c3f0834b0bce1a14028955100ab4aa455b40518092432443187d70696179c026c007002600b40008b65176a061408f8ba12d3e2dd429480070a7e007c58593a11ad101263428013009200fc0164049802600b43428049000e00041c28287024605fc9bf824d018e048487d40498002025401f8033001100fe00389e70e9227e2011c007070a00040fe8035024607049bf829e8017025400540138002004c003964b000e04fc0118a750d0a2e64000852916d6012401f828d161e01c42c49183172501260038b990d462afa01fc007004629d457d82b506ba04fc34288051731008e00380232bd62bec3498b99027e00041ba852916d61a0c0248c47006a0ac401f89ee8093001c2948b6b16f211dc5cc813f0d06008caf58afb00022afc15d92ed0099008e55f8a2d000201440038389145a2e640118b7901f621bc8fc837d061a4b441598afb262229d2011c007145a2e640118049027a2bec55f81f700aa229c8658b5a80ab2afc516800100a306ec026c117172501260038b99145a0df409f8a750092213457d4049800e29d40118b99145a04fc000828d2a9e27ba019c097048d008e003813f170a2e64516807908f5005e0b081808027005c0118017006600241d280130059008e0038033003e14f41aa813303a2062c06b81e5004500ce0198b8515f62de41978abe802f005c5b58033027e01240288009074a0132028c35d009b22645c2404985062e1423c872b15f500ce0038b98802f2afc23f86af170a005c00487b713de00b408f80332e2204fa019c00704962a8cbb98c14802f2bec5c2800702b200b41478b98800f001c0008051002d001e000800703fd00c62f2898d25f9009609f81a90075005e0ab8017004a01241c04017804a00c400081750d56041404580070a76005c07f807500c1005e0008007020a20a4128824902ea14ec016827f002e013408f808b00662da402a86f310c21fb45bb9239170d0156000800702590136594812c8067143403040258002) (ReplayFast.packedGroup 6 0x1800b0012001c0028013027a432c01680010a520d8c1bd8d9b2452218c42d88650fc242a4398805480030024016813d000a00042f2800d190227f2006c001000a001c004802d219604f405f838f156e4cec3c69194800309bc0008005001204f43b3887110420034109811f128a0a5a006c009017e0a42004c001001e00243498003000e1abc00280b300220d0c1af83db01460274005811f022e473437184870a5221ec1bc85710ba60ac40f8800d064e1a7c3018d968023000400880b30012000c00386af000a027400586cb023e01fc08b86e3090e0de400690e5274225cc1798acb047205b2006c529001e2dbc0068b9a80231b34001400f8006001c00790cb0015003e000802d0012003c01a802d000a004c11a84550071003e0098005008a090411a826f052207d430483fd08aa1a8c42a90cd02e21c1a004c0090022003c0488af8801f0044007800514c61a14000811f022e2bf457f85df17610046007800506ea006c46c846d10b64cec535400f800a0904004800f06120d3c096826f04ba0c940118290801f024409640098002012402c8004800f001c0058002800f00b42948001001e00242f28007000a0fb408f8ab917ba2db2007c0010a52002409e80bd023e004c002807510c2216c3f690a9003d00260148007800e003c02889d10a3a015a003c493001e005433d8007000a11c49298369005a02841a18008801f0054000800709261b8c002800300fe045c24c8f39001e02cc0008369019e02740198053005a00941b1400f8002001408b8adf000e124c00989c910e221bc01688210fea00c48b180188013002412280311582277c35080168013004c00280990e0621c443788210fea006412f9316800f000c3718009000e0af424c40078026005401680050166003c381886f10da1fb43fa872f24d6004400c9239000d0066560918d034d00460008116801f000408b8ade80130004001800f01860022007c66d032d002628e801509265244016836b00120044007839f2e26011483940118002123408b94ce801f00040098005022e087400784f3000d003e0028ac10d462d7400c801280130dac0284007807606fc5be4005800201c40028011001201a4003806d2ee6003a003c007005900460008005016e01240384007800a02dc00380712452489c42d807923320a0c44f8082800f00040388681001d0016003802d00e248a443087f50022432c04b801300f24634002401180b6001c016800100e2004c2f2922910c61f5c294950d009e0e7c007c11f00c5001e0388683000b14a40274003800a000c04f86af000e121c3718011001e1a4c1df80ab10a20ab2007c0010022004c00280070a52003c00186e3004200ac013811f00ee00bc020805d014a01844f1808704aa06cc00e8066805f00040028013001e001c2948021023e00b499d88630fae00f40178036807b00b40098005001e4cec432873110b642a443187e10fae179402692a908f62892010c02d002a0082013c001004e060201bca6d0dea29ba013c0010022004c00280070a52003c001809f005a01f403d812b28f614246ba811f076a0084015816b1196061c0b9816f02e2157402381ad10860c8c05d8e99015a092401780428043263491488650e62216c85488630fc2024405f803f01720d2c9548a6c8023000400380050006027c357881700220084881866702ca00ac01b8090804300040088007000a205c0168529001e004c07181ed023e045c4c68165245200ac138885b07be42a48db80b880230014001809f0d5e001c24386e30d260efc055910310a20c1a002c01100a2001c86580110026008400281cf055a10dc95f80b30ab9001600080072196004420286e3000a05e4294800f005a17940b2802b00e601bc08b86830a862612010d0cb2dd624a4541848f28350016008800705ce0254002853121050016008809505ce420c008809505ce001c294802d000a0084a95935320fa376420893f320e9008604a8398800b00040038011012a1b8c04080050731004600080070a52003c016801302ee04f40088021002a009603a885b215211ec50a8a2f144e1a544ea4021a19600b400a80c480230004003813d219605dc294802d0026003c202887d010201d4430885b0fda42a4008801f8ece2b044ef851b002f2b5434a8a588023000400385290026101443e8081219603140164007807a07fc00380010d22049435785051e9e11fc08f809b004e35a413a83531169001e008808b000d004600081ff0d22005c008801f040e022c072839d0cde440a00bc00103fe1a440928017011e05e40358113004e047ca524011802200ac028808b02ca2a0a008c001001e0124594400f8002049400884f1001e1abc08f80250d22008423f8963013617cc45a40258002009408b802d00e204b41298aeb0329003e01281ff00020094045803d002213c4025800f01ca43f40b284610141012e038836300a2420a008c02500e204b4008802d03fe008401d83630b9d00860008691024a1abc4af8b0a80230094096808b00220004282811f032a0a5c8df802c8023009401e8021002200040b08077023e097c0db900480230094045804b1ad60042025c65d0042084c87e818b20ae052476a82d301250086000802101be01c40258059826e0902025c02502590086012812d00e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33996 : (runProg 6 (evenMask 217) (s33996,get4 s33996 0) p33996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h77 h78 h91 h96 h102 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33996 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R Z7545 u64 64),(R u1 Z8 1)⟩,⟨(R u117 Z1058 117),(R Z5141 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1885 53),(R Z5796 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2810 53),Z6907,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4139 u32 32) u96 96),(R Z7790 u64 64),(R u68 Z174 68)⟩,⟨Z1180,(R Z5352 u102 102),Z1180,Z1180⟩,⟨(R u121 Z2115 121),Z6182,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2951 57),Z7048,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z440,(R (R Z4372 u32 32) u96 96),Z440,Z440⟩,⟨Z1349,(R (R Z5517 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2267 u60 60),Z6466,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3233 u64 64),Z7205,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4560,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5623 u32 32) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u116 Z2649 116),Z6733,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3530,(R (R Z7369 u64 64) u77 77),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R Z7626 u64 64),(R u65 Z31 65)⟩,⟨Z1103,(R (R Z5222 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1984,Z5954,Z1984,Z1984⟩,⟨Z2859,(R (R Z6931 u64 64) u77 77),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z256 78),Z4171,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1221,(R Z5399 u112 112),Z1221,Z1221⟩,⟨(R Z2162 u46 46),(R Z6253 u77 77),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3011 57),Z7089,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4432 u32 32) u96 96),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1447,Z5547,Z1447,Z1447⟩,⟨(R u110 Z2326 110),Z6533,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u124 Z3295 124),(R Z7245 u47 47),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z885,Z4620,Z885,Z885⟩,⟨Z1734,(R (R Z5642 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u53 Z2722 53),(R (R Z6776 u47 47) u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3579,Z7411,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,Z7690,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,(R Z5261 u112 112),Z1125,Z1125⟩,⟨Z2021,Z6010,Z2021,Z2021⟩,⟨(R u116 Z2903 116),Z6976,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4261 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u47 47),Z6318,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u116 Z3089 116) 124),(R Z7136 u64 64),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4453 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1499 u77 77),(R (R (R Z5587 u32 32) u96 96) u102 102),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6592 u47 47),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3359,(R Z7284 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z941,Z4678,Z941,Z941⟩,⟨Z1791,(R Z5685 u102 102),Z1791,Z1791⟩,⟨(R u117 Z2742 117),Z6823,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3635,(R Z7452 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R Z7745 u47 47),(R u4 Z158 4)⟩,⟨Z1160,(R Z5325 u91 91),Z1160,Z1160⟩,⟨Z2055,Z6110,Z2055,Z2055⟩,⟨(R u121 Z2931 121),(R Z7021 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1315,(R Z5479 u91 91),Z1315,Z1315⟩,⟨Z2234,(R Z6398 u64 64),Z2234,Z2234⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7179 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4488 u102 102) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1544,(R (R Z5604 u32 32) u96 96),Z1544,Z1544⟩,⟨(R Z2582 u52 52),(R Z6670 u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3427,(R Z7335 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R Z5732 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z6869,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3684,Z7490,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R Z7575 u47 47),(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),(R Z5165 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),(R Z5817 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),Z6911,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4144 u102 102),(R Z7805 u47 47),(R u65 Z202 65)⟩,⟨Z1189,(R Z5359 u102 102),Z1189,Z1189⟩,⟨(R u121 Z2123 121),Z6202,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),(R Z7056 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z465 u14 14),Z4390,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1364,(R Z5524 u102 102),Z1364,Z1364⟩,⟨(R u124 Z2278 124),(R Z6482 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3243,Z7218,Z3243,Z3243⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4570,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5627 u32 32) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6740,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,⟨Z3540,(R (R Z7385 u47 47) u77 77),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R Z7651 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,(R (R Z5238 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z2003 u47 47),Z5970,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2883 u64 64),Z6937,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z281,Z4187,Z281,Z281⟩,⟨Z1231,(R Z5420 u91 91),Z1231,Z1231⟩,⟨(R u110 Z2173 110),(R Z6274 u77 77),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 Z3015 57),Z7111,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4437 u32 32) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1470,Z5560,Z1470,Z1470⟩,⟨(R u110 (R u78 Z2381 78) 110),Z6541,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3319,Z7259,Z3319,Z3319⟩⟩,⟨⟨Z899,Z4634,Z899,Z899⟩,⟨Z1740,(R (R Z5648 u32 32) u96 96),Z1740,Z1740⟩,⟨(R u53 Z2727 53),Z6787,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3589,(R Z7422 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,Z7699,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5276,Z1129,Z1129⟩,⟨Z2025,(R Z6028 u64 64),Z2025,Z2025⟩,⟨(R u57 Z2914 57),Z6983,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4266 u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1288,Z1288⟩,⟨Z2216,(R Z6340 u47 47),Z2216,Z2216⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7151 u64 64),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4461 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1509,Z1509⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6606,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3376,(R Z7296 u77 77),Z3376,Z3376⟩⟩,⟨⟨(R Z967 u91 91),Z4702,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1803,(R (R Z5692 u102 102) u112 112),Z1803,Z1803⟩,⟨(R u117 Z2747 117),Z6832,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3642,Z7462,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R Z7758 u64 64),(R u68 Z162 68)⟩,⟨Z1164,Z5338,Z1164,Z1164⟩,⟨(R (R Z2077 u102 102) u112 112),Z6126,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u121 Z2935 121),(R Z7030 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z384,(R Z4334 u91 91),Z384,Z384⟩,⟨Z1322,(R (R Z5493 u91 91) u112 112),Z1322,Z1322⟩,⟨Z2238,Z6409,Z2238,Z2238⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7185 u47 47) u77 77),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4500 u102 102),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1553,(R (R Z5609 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u116 Z2599 116),(R Z6686 u64 64),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3470,(R (R Z7342 u64 64) u77 77),Z3470,Z3470⟩⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5117 u32 32) u96 96),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u68 Z1851 68),Z5755,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3691,Z7503,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7582,(R u65 Z23 65)⟩,⟨Z1076,(R Z5177 u112 112),Z1076,Z1076⟩,⟨Z1937,Z5837,Z1937,Z1937⟩,⟨(R u117 Z2835 117),(R Z6920 u77 77),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4156,(R Z7822 u64 64),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),Z5376,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2131,Z6214,Z2131,Z2131⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7067 u64 64) u77 77),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1396,(R Z5528 u102 102),Z1396,Z1396⟩,⟨Z2295,Z6493,Z2295,Z2295⟩,⟨Z3247,Z7227,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z840 65),Z4586,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6749,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,⟨Z3547,Z7398,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,Z7668,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1117,(R (R Z5242 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2008,Z5986,Z2008,Z2008⟩,⟨Z2894,(R Z6943 u47 47),Z2894,Z2894⟩⟩,⟨⟨Z317,(R (R Z4204 u32 32) u96 96),Z317,Z317⟩,⟨Z1235,(R Z5425 u91 91),Z1235,Z1235⟩,⟨Z2177,Z6294,Z2177,Z2177⟩,⟨(R u121 Z3036 121),(R Z7117 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,(R Z5566 u112 112),Z1474,Z1474⟩,⟨Z2438,Z6550,Z2438,Z2438⟩,⟨Z3337,Z7267,Z3337,Z3337⟩⟩,⟨⟨Z913,(R Z4650 u112 112),Z913,Z913⟩,⟨Z1762,(R Z5659 u102 102),Z1762,Z1762⟩,⟨(R u53 Z2732 53),Z6801,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3595,Z7429,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3841,Z7718,(R u4 Z146 4)⟩,⟨Z1137,Z5302,Z1137,Z1137⟩,⟨Z2029,Z6050,Z2029,Z2029⟩,⟨(R u57 Z2920 57),(R Z6998 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4282,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,(R Z5454 u91 91),Z1299,Z1299⟩,⟨Z2221,Z6354,Z2221,Z2221⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7162 u64 64),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4465 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5596 u32 32) u96 96) u102 102),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6634,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3405,(R Z7301 u77 77),Z3405,Z3405⟩⟩,⟨⟨(R u4 Z973 4),Z4730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R Z5701 u102 102),Z1814,Z1814⟩,⟨(R u117 Z2751 117),(R Z6845 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3651,Z7469,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,Z7770,(R u68 Z166 68)⟩,⟨Z1169,(R (R Z5343 u32 32) u96 96),Z1169,Z1169⟩,⟨(R Z2081 u112 112),Z6140,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2939 121),Z7039,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4344 u91 91) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1330,Z1330⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,⟨(R Z3183 u46 46),Z7192,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4512 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1567 15),(R (R Z5613 u32 32) u96 96),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2611,Z6713,Z2611,Z2611⟩,⟨Z3489,(R (R Z7350 u47 47) u77 77),Z3489,Z3489⟩⟩,⟨⟨Z1023,(R (R Z5121 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R Z5770 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),Z6889,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3713,Z7516,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7602 u47 47),(R u65 Z27 65)⟩,⟨Z1090,Z5202,Z1090,Z1090⟩,⟨(R Z1948 u46 46),(R Z5852 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6924 u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4162 u112 112),(R Z7834 u47 47),(R Z249 u14 14)⟩,⟨Z1211,Z5386,Z1211,Z1211⟩,⟨Z2156,(R Z6232 u64 64),Z2156,Z2156⟩,⟨(R u121 Z2980 121),(R Z7079 u47 47),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z493,(R (R Z4426 u32 32) u96 96),Z493,Z493⟩,⟨(R (R Z1420 u32 32) u60 60),Z5538,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2320 u46 46),Z6514,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3260,(R Z7235 u47 47),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z851 65),Z4600,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1706,Z1706⟩,⟨(R u124 (R u116 Z2709 116) 124),(R Z6761 u47 47),(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,⟨Z3568,Z7405,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3809,(R Z7677 u64 64),Z88⟩,⟨Z1121,(R Z5247 u102 102),Z1121,Z1121⟩,⟨Z2013,Z5998,Z2013,Z2013⟩,⟨(R u116 Z2898 116),Z6964,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z330,(R Z4228 u112 112),Z330,Z330⟩,⟨(R u57 Z1245 57),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,Z6309,Z2189,Z2189⟩,⟨(R u124 Z3084 124),Z7123,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4448 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,Z5575,Z1495,Z1495⟩,⟨(R Z2448 u112 112),Z6577,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3352,(R Z7275 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z917,(R Z4667 u112 112),Z917,Z917⟩,⟨Z1782,(R Z5676 u102 102),Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z6818,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3613,Z7439,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R (R Z7731 u47 47) u64 64),(R u4 Z154 4)⟩,⟨Z1154,(R Z5318 u91 91),Z1154,Z1154⟩,⟨Z2038,Z6074,Z2038,Z2038⟩,⟨(R u57 Z2927 57),(R Z7008 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4290,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R Z5472 u91 91),Z1305,Z1305⟩,⟨Z2226,Z6370,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7173 u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4476 u102 102),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u78 Z1534 78),(R (R Z5600 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6653,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R (R Z7317 u47 47) u77 77),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z984 4),(R Z5076 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,(R Z5725 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2755 53),(R Z6855 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3677,(R Z7476 u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4126,Z7782,(R u68 Z170 68)⟩,⟨Z1176,(R (R Z5347 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u57 Z2089 57),(R Z6166 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z7043,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4364 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R (R Z5513 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2253,Z6450,Z2253,Z2253⟩,⟨(R u110 Z3204 110),Z7196,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u15 Z713 15),Z4548,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1571,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1571,Z1571⟩,⟨Z2639,(R Z6728 u47 47),Z2639,Z2639⟩,⟨Z3498,(R Z7362 u77 77),Z3498,Z3498⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z5126 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5789 u112 112),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨Z2806,(R Z6901 u77 77),Z2806,Z2806⟩,⟨Z3722,(R Z7528 u47 47),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3732,(R Z7556 u64 64),(R u1 Z10 1)⟩,⟨(R u117 Z1059 117),Z5146,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),(R Z5801 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z6908,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z175,(R (R Z4140 u32 32) u96 96),(R (R Z7795 u47 47) u64 64),Z175⟩,⟨Z1181,(R Z5354 u102 102),Z1181,Z1181⟩,⟨(R u121 Z2117 121),Z6186,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2952 57),(R Z7050 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z450,(R Z4374 u102 102),Z450,Z450⟩,⟨Z1350,(R (R Z5519 u32 32) u96 96),Z1350,Z1350⟩,⟨(R Z2268 u60 60),Z6470,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7212 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4563 u112 112),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5624 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2658,Z6734,Z2658,Z2658⟩,⟨Z3531,(R (R Z7376 u64 64) u77 77),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R (R Z7631 u47 47) u64 64),(R u65 Z32 65)⟩,⟨Z1104,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1104,Z1104⟩,⟨(R Z1998 u47 47),Z5958,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6934,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z262 78),Z4182,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1224,(R Z5402 u112 112),Z1224,Z1224⟩,⟨(R u110 Z2163 110),(R Z6254 u77 77),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u57 Z3012 57),Z7098,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4433 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1450,Z5549,Z1450,Z1450⟩,⟨Z2332,Z6534,Z2332,Z2332⟩,⟨(R u124 Z3301 124),(R Z7247 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z888,(R Z4624 u112 112),Z888,Z888⟩,⟨Z1735,(R (R Z5643 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u53 Z2724 53),(R (R Z6778 u64 64) u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3583,Z7412,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,Z7691,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1126,Z5263,Z1126,Z1126⟩,⟨Z2022,(R Z6018 u47 47),Z2022,Z2022⟩,⟨(R u116 Z2904 116),(R Z6979 u47 47),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4262 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u47 47),Z6322,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3090 124),Z7139,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4454 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,(R (R (R Z5588 u32 32) u96 96) u102 102),Z1500,Z1500⟩,⟨(R Z2453 u79 79),(R Z6598 u64 64),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3372,(R Z7286 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z956,Z4688,Z956,Z956⟩,⟨Z1792,(R Z5686 u102 102),Z1792,Z1792⟩,⟨(R u117 Z2743 117),Z6824,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3637,Z7455,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3877,(R Z7747 u64 64),(R u68 Z159 68)⟩,⟨Z1161,(R (R Z5327 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2056,Z6114,Z2056,Z2056⟩,⟨(R u121 Z2932 121),(R Z7024 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1316,(R Z5482 u91 91),Z1316,Z1316⟩,⟨Z2235,(R Z6400 u64 64),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7180 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4490 u102 102),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u78 Z1545 78),(R (R Z5606 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2583 u52 52),(R Z6672 u64 64),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3441,(R Z7337 u77 77),Z3441,Z3441⟩⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z5113,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u4 Z1833 4),(R Z5737 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z6871 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3686,Z7492,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7577 u64 64),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),Z5168,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),(R Z5822 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),(R Z6914 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4150,(R Z7807 u64 64),(R u65 Z207 65)⟩,⟨Z1192,(R Z5366 u112 112),Z1192,Z1192⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),(R Z7057 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4398,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1366,(R (R Z5525 u102 102) u112 112),Z1366,Z1366⟩,⟨(R u124 Z2282 124),(R Z6484 u47 47),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3244,Z7220,Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4572,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1659,(R (R Z5628 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6742,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,⟨Z3542,(R (R Z7387 u64 64) u77 77),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3791,Z7654,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,(R (R Z5239 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2004,Z5974,Z2004,Z2004⟩,⟨(R (R Z2885 u52 52) u64 64),Z6938,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4196 u91 91),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1232 u96 96),(R Z5421 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u110 Z2174 110),(R (R Z6284 u47 47) u77 77),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7112,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z546,(R (R Z4438 u32 32) u96 96),Z546,Z546⟩,⟨Z1471,Z5562,Z1471,Z1471⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6545,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3321,(R Z7262 u47 47),Z3321,Z3321⟩⟩,⟨⟨Z901,Z4642,Z901,Z901⟩,⟨Z1746,(R (R Z5649 u32 32) u96 96),Z1746,Z1746⟩,⟨(R u53 Z2728 53),(R Z6790 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3591,Z7425,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3837,(R Z7704 u64 64),(R u4 Z143 4)⟩,⟨Z1132,(R Z5293 u112 112),Z1132,Z1132⟩,⟨Z2026,Z6034,Z2026,Z2026⟩,⟨(R u57 Z2916 57),Z6986,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4268 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1290,(R (R Z5445 u91 91) u102 102),Z1290,Z1290⟩,⟨Z2217,(R Z6346 u64 64),Z2217,Z2217⟩,⟨(R u124 (R u116 Z3095 116) 124),(R Z7155 u47 47),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4462 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1518,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1518,Z1518⟩,⟨Z2507,Z6610,Z2507,Z2507⟩,⟨Z3378,(R Z7297 u77 77),Z3378,Z3378⟩⟩,⟨⟨(R Z968 u91 91),Z4704,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R Z5693 u102 102),Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z6833,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3644,Z7463,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R Z7760 u47 47),(R u68 Z163 68)⟩,⟨Z1165,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1165,Z1165⟩,⟨(R (R Z2078 u102 102) u112 112),Z6129,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2936 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,(R Z4338 u91 91),Z387,Z387⟩,⟨Z1325,(R Z5498 u91 91),Z1325,Z1325⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨(R Z3180 u64 64),(R (R Z7187 u64 64) u77 77),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4506 u102 102),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1564,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1564,Z1564⟩,⟨(R u116 Z2600 116),(R Z6688 u64 64),(R u116 Z2600 116),(R u116 Z2600 116)⟩,⟨Z3471,(R Z7343 u77 77),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5760,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2780 117),Z6884,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3707,Z7506,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R Z7587 u64 64),(R u65 Z24 65)⟩,⟨Z1079,Z5185,Z1079,Z1079⟩,⟨Z1943,(R Z5839 u112 112),Z1943,Z1943⟩,⟨(R u117 Z2836 117),(R Z6921 u77 77),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z225 u77 77),Z4158,(R Z7824 u47 47),(R Z225 u77 77)⟩,⟨(R Z1207 u32 32),Z5378,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2136,(R Z6222 u47 47),Z2136,Z2136⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7070,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1397,(R Z5530 u102 102),Z1397,Z1397⟩,⟨(R (R Z2316 u46 46) u47 47),Z6494,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3256,Z7229,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z843 65),Z4588,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 (R u116 Z2703 116) 124),Z6752,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,⟨Z3548,Z7399,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3805,(R Z7670 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1118,(R (R Z5243 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2009,Z5989,Z2009,Z2009⟩,⟨Z2895,(R Z6945 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z323,(R Z4206 u102 102),Z323,Z323⟩,⟨(R u57 Z1239 57),(R Z5429 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u110 Z2179 110),Z6298,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u121 Z3037 121),Z7118,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1475,(R Z5568 u112 112),Z1475,Z1475⟩,⟨Z2439,(R Z6557 u47 47),Z2439,Z2439⟩,⟨Z3339,(R Z7269 u47 47),Z3339,Z3339⟩⟩,⟨⟨Z914,(R Z4651 u112 112),Z914,Z914⟩,⟨(R Z1763 u102 102),(R Z5662 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2735 53),(R Z6803 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3596,(R Z7431 u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3854,(R Z7720 u47 47),(R u4 Z147 4)⟩,⟨Z1146,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1146,Z1146⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z7000 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4284,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R Z5463 u91 91),Z1300,Z1300⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨(R u124 Z3101 124),(R Z7164 u47 47),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4466 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1531,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6642 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,(R (R Z7304 u47 47) u77 77),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z976 4),Z4732,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R Z5703 u102 102),Z1815,Z1815⟩,⟨(R u117 Z2752 117),(R Z6847 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3671,(R Z7471 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,(R Z7773 u47 47),(R u68 Z167 68)⟩,⟨Z1172,(R (R Z5344 u32 32) u96 96),Z1172,Z1172⟩,⟨(R (R Z2082 u102 102) u112 112),Z6146,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u121 Z2940 121),Z7040,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z410,(R Z4346 u91 91),Z410,Z410⟩,⟨Z1335,(R (R Z5510 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2243,Z6426,Z2243,Z2243⟩,⟨(R (R Z3184 u46 46) u64 64),Z7193,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4520,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1568,(R (R Z5615 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2613,Z6716,Z2613,Z2613⟩,⟨Z3491,(R (R Z7352 u64 64) u77 77),Z3491,Z3491⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5122 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5773 u112 112),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2786 117),Z6892,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3718,Z7517,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3775,(R Z7604 u64 64),(R u65 Z28 65)⟩,⟨Z1093,Z5204,Z1093,Z1093⟩,⟨(R Z1949 u46 46),Z5855,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R Z6926 u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4163 u112 112),(R Z7836 u64 64),(R Z250 u14 14)⟩,⟨Z1212,(R Z5390 u112 112),Z1212,Z1212⟩,⟨(R Z2157 u46 46),(R Z6234 u77 77),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2981 121),(R Z7081 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4428 u32 32) u96 96),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u124 Z1435 124),Z5540,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2321 u47 47),(R Z6524 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3263,(R Z7237 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z859,Z4606,Z859,Z859⟩,⟨Z1712,(R (R Z5638 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z6763 u64 64),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,⟨Z3574,Z7406,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R Z7679 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1122,(R (R Z5251 u102 102) u112 112),Z1122,Z1122⟩,⟨Z2014,Z6000,Z2014,Z2014⟩,⟨Z2900,Z6965,Z2900,Z2900⟩⟩,⟨⟨(R Z332 u79 79),Z4232,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1248 57),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2191,Z6310,Z2191,Z2191⟩,⟨(R u124 Z3085 124),(R Z7127 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4449 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u77 77),Z5576,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6578,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3353,(R Z7277 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z935,(R Z4668 u112 112),Z935,Z935⟩,⟨Z1787,(R Z5679 u102 102),Z1787,Z1787⟩,⟨(R u117 Z2739 117),Z6820,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3620,(R Z7441 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,Z7733,(R u4 Z155 4)⟩,⟨Z1155,(R (R Z5320 u91 91) u112 112),Z1155,Z1155⟩,⟨Z2042,Z6078,Z2042,Z2042⟩,⟨(R u57 Z2928 57),(R Z7013 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4292,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1309,(R Z5473 u91 91),Z1309,Z1309⟩,⟨Z2230,Z6372,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7176 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4478 u102 102),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1535,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6654,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R (R Z7319 u64 64) u77 77),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z987 4),Z5078,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5728,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),(R Z6862 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3680,(R Z7478 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4127,(R Z7784 u47 47),(R u68 Z171 68)⟩,⟨Z1177,(R (R Z5348 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2093 57),(R Z6168 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2944 121),Z7044,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4366 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1339,Z1339⟩,⟨Z2255,Z6453,Z2255,Z2255⟩,⟨Z3206,Z7197,Z3206,Z3206⟩⟩,⟨⟨(R u15 Z716 15),Z4552,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1572 15),(R (R Z5619 u32 32) u96 96),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u116 Z2645 116),(R Z6730 u64 64),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3500,(R Z7364 u77 77),Z3500,Z3500⟩⟩,⟨⟨(R u53 Z1043 53),(R (R Z5131 u102 102) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1871,Z5790,Z1871,Z1871⟩,⟨(R u53 Z2807 53),Z6902,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3724,(R Z7530 u64 64),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R Z7560 u64 64),(R u1 Z11 1)⟩,⟨(R u117 Z1062 117),Z5148,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),Z5805,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),Z6909,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4142 u102 102),(R Z7800 u47 47),(R u1 Z176 1)⟩,⟨Z1182,(R (R Z5356 u102 102) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6193,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2953 57),(R Z7052 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4382,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,(R (R Z5520 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u124 Z2271 124),Z6471,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7214 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z758,(R Z4564 u112 112),Z758,Z758⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2665,Z6736,Z2665,Z2665⟩,⟨Z3536,(R (R Z7382 u64 64) u77 77),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R Z7642 u64 64),(R u65 Z33 65)⟩,⟨Z1105,(R (R Z5236 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z2001 u47 47),Z5962,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6935,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4184,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1229 u96 96),Z5404,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u110 Z2167 110),(R Z6262 u77 77),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u57 Z3013 57),Z7101,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4434 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1455,Z5550,Z1455,Z1455⟩,⟨(R Z2347 u77 77),Z6537,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7254 u47 47),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z895,Z4626,Z895,Z895⟩,⟨Z1736,(R (R Z5645 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u53 Z2725 53),Z6781,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3585,Z7417,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R Z7696 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,Z5266,Z1127,Z1127⟩,⟨Z2023,(R Z6020 u47 47),Z2023,Z2023⟩,⟨Z2905,(R Z6981 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4263 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2214 u47 47),Z6326,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3091 124),(R Z7142 u47 47),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4455 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1505,Z1505⟩,⟨Z2472,(R Z6600 u64 64),Z2472,Z2472⟩,⟨Z3373,(R (R Z7291 u47 47) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z964 u91 91),Z4694,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1796,(R (R Z5687 u102 102) u112 112),Z1796,Z1796⟩,⟨(R u117 Z2744 117),(R Z6826 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3639,(R Z7458 u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R Z7753 u64 64),(R u68 Z160 68)⟩,⟨Z1162,(R Z5333 u112 112),Z1162,Z1162⟩,⟨Z2062,Z6118,Z2062,Z2062⟩,⟨(R u121 Z2933 121),(R Z7026 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4322 u91 91) u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1317,(R Z5484 u91 91),Z1317,Z1317⟩,⟨Z2236,Z6402,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7182 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4492 u102 102),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1546 78),(R (R Z5607 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2585,(R Z6678 u47 47),Z2585,Z2585⟩,⟨Z3465,(R Z7338 u77 77),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5742,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),(R Z6873 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3688,(R Z7500 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7579,(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),Z5170,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1919 u102 102),Z5826,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2822 53),(R Z6916 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4152,(R Z7809 u47 47),(R u65 Z208 65)⟩,⟨Z1195,Z5369,Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z6210,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7062 u77 77),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4400,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1367,(R Z5526 u102 102),Z1367,Z1367⟩,⟨(R u124 Z2284 124),(R Z6490 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3245,(R Z7224 u47 47),Z3245,Z3245⟩⟩,⟨⟨Z811,Z4574,Z811,Z811⟩,⟨(R u1 Z1663 1),(R (R Z5630 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2699 116),Z6743,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3543,(R (R Z7391 u64 64) u77 77),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3792,(R Z7659 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1114,Z1114⟩,⟨Z2005,Z5978,Z2005,Z2005⟩,⟨(R u116 Z2890 116),Z6940,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z304,Z4198,Z304,Z304⟩,⟨(R Z1233 u96 96),(R Z5423 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u110 Z2175 110),(R (R Z6290 u64 64) u77 77),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7113,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4440 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,Z5564,Z1472,Z1472⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6546,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3325,(R Z7264 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z908,Z4644,Z908,Z908⟩,⟨(R Z1760 u102 102),(R (R Z5652 u32 32) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2729 53),(R Z6792 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3593,Z7426,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3839,Z7712,(R u4 Z144 4)⟩,⟨Z1134,(R Z5294 u112 112),Z1134,Z1134⟩,⟨Z2027,(R Z6038 u77 77),Z2027,Z2027⟩,⟨(R u57 Z2917 57),(R Z6989 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4274,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1293,(R (R Z5448 u91 91) u102 102),Z1293,Z1293⟩,⟨Z2219,(R Z6348 u64 64),Z2219,Z2219⟩,⟨(R u124 (R u116 Z3096 116) 124),(R Z7157 u64 64),(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4463 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5593 u32 32) u96 96) u102 102),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6626 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,(R Z7298 u77 77),Z3380,Z3380⟩⟩,⟨⟨(R Z969 u91 91),Z4714,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,(R Z5696 u102 102),Z1808,Z1808⟩,⟨(R u117 Z2749 117),(R Z6838 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3645,(R Z7467 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R Z7762 u64 64),(R u68 Z164 68)⟩,⟨Z1166,(R (R Z5341 u32 32) u96 96),Z1166,Z1166⟩,⟨(R Z2079 u102 102),Z6130,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2937 121),(R Z7037 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4340 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5501 u91 91),Z1328,Z1328⟩,⟨Z2240,Z6414,Z2240,Z2240⟩,⟨(R (R Z3181 u46 46) u64 64),Z7190,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R Z4508 u102 102),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u15 Z1565 15),(R (R Z5611 u32 32) u96 96),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u116 Z2601 116),(R (R Z6706 u47 47) u64 64),(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3472,(R Z7346 u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5119 u32 32) u96 96),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5764,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u117 Z2781 117),(R Z6885 u77 77),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3710,(R Z7509 u47 47),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7596 u64 64),(R u65 Z25 65)⟩,⟨Z1087,(R (R Z5195 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1945 u46 46),(R Z5842 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2843 117),(R Z6922 u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,Z4159,(R Z7826 u64 64),Z228⟩,⟨(R Z1208 u32 32),Z5382,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2145,(R Z6224 u47 47),Z2145,Z2145⟩,⟨(R u121 Z2977 121),Z7071,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z485 78),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1415 u32 32),(R Z5531 u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6502,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3258,Z7232,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z845 65),Z4592,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 (R u116 Z2706 116) 124),Z6758,(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,⟨Z3550,Z7401,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R Z7672 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R (R Z5245 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2010,Z5990,Z2010,Z2010⟩,⟨(R u116 Z2896 116),(R Z6958 u64 64),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z328 u79 79),Z4214,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2180 110),Z6302,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u121 Z3039 121),Z7119,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4445 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1478,(R Z5570 u112 112),Z1478,Z1478⟩,⟨Z2441,(R Z6565 u64 64),Z2441,Z2441⟩,⟨Z3341,(R Z7271 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z915,(R Z4652 u112 112),Z915,Z915⟩,⟨(R Z1764 u102 102),(R Z5674 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2736 53),(R Z6805 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3601,(R Z7433 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3861,(R Z7722 u64 64),(R u4 Z152 4)⟩,⟨Z1151,(R (R Z5315 u91 91) u102 102),Z1151,Z1151⟩,⟨Z2032,Z6061,Z2032,Z2032⟩,⟨(R u57 Z2922 57),Z7003,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4287 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1301,(R Z5464 u91 91),Z1301,Z1301⟩,⟨Z2224,Z6361,Z2224,Z2224⟩,⟨Z3105,(R Z7166 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z595,(R (R Z4468 u32 32) u96 96),Z595,Z595⟩,⟨(R u78 Z1532 78),(R (R Z5598 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6644 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R (R Z7306 u64 64) u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5060 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R Z5704 u102 102),Z1816,Z1816⟩,⟨Z2753,Z6850,Z2753,Z2753⟩,⟨Z3674,(R Z7473 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,(R Z7775 u64 64),(R u68 Z168 68)⟩,⟨Z1174,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1174,Z1174⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z7041,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4354 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,(R (R Z5511 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2247,(R Z6446 u64 64),Z2247,Z2247⟩,⟨(R u110 Z3200 110),Z7194,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4528 u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1569 15),(R (R Z5616 u32 32) u96 96),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2634 u52 52),Z6719,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3493,(R (R Z7359 u47 47) u77 77),Z3493,Z3493⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5123 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),Z5778,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),(R Z6898 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3719,Z7522,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3776,(R Z7617 u64 64),(R u65 Z29 65)⟩,⟨Z1098,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1098,Z1098⟩,⟨(R Z1950 u46 46),Z5856,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2847 117),(R Z6927 u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z251,Z4166,(R (R Z7841 u47 47) u64 64),Z251⟩,⟨Z1215,(R Z5397 u112 112),Z1215,Z1215⟩,⟨(R Z2158 u46 46),(R Z6242 u77 77),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2982 121),Z7084,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4429 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u124 Z1436 124),Z5542,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u110 Z2322 110),(R Z6530 u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u124 Z3291 124),Z7238,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z864,Z4614,Z864,Z864⟩,⟨Z1723,(R (R Z5639 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u116 Z2715 116),(R Z6764 u77 77),(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3575,(R Z7408 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R Z7681 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1123,(R Z5257 u102 102),Z1123,Z1123⟩,⟨Z2016,Z6002,Z2016,Z2016⟩,⟨Z2901,(R Z6970 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R Z333 u79 79),Z4236,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1268 121),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6313,Z2198,Z2198⟩,⟨(R u124 (R u116 Z3086 116) 124),Z7131,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4450 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u77 77),Z5583,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6581,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3355,(R Z7280 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z938,(R Z4672 u112 112),Z938,Z938⟩,⟨Z1788,(R Z5681 u102 102),Z1788,Z1788⟩,⟨(R u117 Z2740 117),Z6821,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3632,(R Z7443 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,Z7735,(R u4 Z156 4)⟩,⟨Z1157,(R Z5321 u91 91),Z1157,Z1157⟩,⟨Z2044,(R Z6092 u47 47),Z2044,Z2044⟩,⟨(R u57 Z2929 57),(R Z7015 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4300,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R Z5475 u91 91),Z1310,Z1310⟩,⟨Z2232,Z6378,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7177 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4484 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1536 78),(R (R Z5602 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2560,(R Z6662 u47 47),Z2560,Z2560⟩,⟨Z3420,(R (R Z7331 u64 64) u77 77),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z999 68),Z5080,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5730,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),Z6863,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3682,(R Z7482 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4135,(R Z7786 u64 64),(R u68 Z172 68)⟩,⟨Z1178,(R (R Z5350 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R Z6170 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),Z7046,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4368 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R (R Z5515 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2264,Z6454,Z2264,Z2264⟩,⟨Z3211,(R Z7199 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z717 15),Z4556,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1573 15),(R (R Z5620 u32 32) u96 96),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u116 Z2646 116),Z6731,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3503,(R Z7365 u77 77),Z3503,Z3503⟩⟩,⟨⟨(R u117 Z1053 117),(R Z5134 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),Z5791,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z6905,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3726,Z7540,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z7572,(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),Z5163,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),Z5806,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),Z6910,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4143 u102 102),(R Z7802 u64 64),(R u1 Z180 1)⟩,⟨Z1186,(R Z5357 u102 102),Z1186,Z1186⟩,⟨(R u121 Z2121 121),Z6194,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2954 57),(R Z7053 u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4384,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1363,(R Z5521 u102 102),Z1363,Z1363⟩,⟨(R u124 Z2276 124),Z6474,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3237 u47 47),Z7216,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z767 15),Z4566,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5626 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u116 Z2693 116),Z6739,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3539,(R Z7383 u77 77),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R Z7649 u47 47),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z5237 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z2002 u47 47),(R Z5966 u77 77),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2882 u52 52),Z6936,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R Z277 u102 102),Z4186,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1230 u96 96),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u110 Z2169 110),(R Z6270 u77 77),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 Z3014 57),Z7109,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4436 u32 32) u96 96),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1469,Z5551,Z1469,Z1469⟩,⟨(R u110 Z2380 110),Z6538,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3317,(R Z7256 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z897,Z4628,Z897,Z897⟩,⟨Z1738,(R (R Z5646 u32 32) u96 96),Z1738,Z1738⟩,⟨(R u53 Z2726 53),Z6784,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3586,Z7418,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,Z7698,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1128,Z5268,Z1128,Z1128⟩,⟨Z2024,(R Z6026 u64 64),Z2024,Z2024⟩,⟨Z2909,Z6982,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4264 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2215 u47 47),Z6330,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u116 Z3092 116) 124),(R Z7144 u64 64),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4456 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1507,Z1507⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6602,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3375,(R Z7295 u77 77),Z3375,Z3375⟩⟩,⟨⟨Z966,Z4696,Z966,Z966⟩,⟨Z1802,(R (R Z5689 u102 102) u112 112),Z1802,Z1802⟩,⟨(R u117 Z2745 117),(R Z6828 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3641,(R Z7460 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R Z7756 u47 47),(R u68 Z161 68)⟩,⟨Z1163,Z5336,Z1163,Z1163⟩,⟨Z2066,Z6122,Z2066,Z2066⟩,⟨(R u121 Z2934 121),(R Z7028 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4328 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1319,(R Z5487 u91 91),Z1319,Z1319⟩,⟨Z2237,Z6406,Z2237,Z2237⟩,⟨Z3158,(R Z7183 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4494 u102 102),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R Z1548 u96 96),(R (R Z5608 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u116 Z2598 116),(R Z6680 u47 47),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3467,(R (R Z7340 u47 47) u77 77),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5116 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5749,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),(R Z6877 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3690,Z7501,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7581,(R u65 Z22 65)⟩,⟨Z1070,(R Z5176 u112 112),Z1070,Z1070⟩,⟨Z1931,Z5827,Z1931,Z1931⟩,⟨(R u117 Z2834 117),(R Z6917 u77 77),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4154,(R Z7820 u47 47),(R u65 Z213 65)⟩,⟨Z1198,(R Z5375 u112 112),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6213,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7065 u47 47) u77 77),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z476,Z4414,Z476,Z476⟩,⟨Z1394,(R Z5527 u102 102),Z1394,Z1394⟩,⟨(R Z2290 u112 112),(R Z6492 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3246,(R Z7226 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z814 1),Z4584,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R (R Z5631 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 (R u116 Z2700 116) 124),(R Z6747 u64 64),(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,⟨Z3546,(R (R (R Z7396 u47 47) u64 64) u77 77),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R Z7666 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R (R Z5241 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2007,Z5982,Z2007,Z2007⟩,⟨(R u116 Z2891 116),Z6941,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z310,(R (R Z4202 u32 32) u96 96),Z310,Z310⟩,⟨(R Z1234 u96 96),(R (R Z5424 u91 91) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2176,(R (R Z6292 u64 64) u77 77),Z2176,Z2176⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7115 u47 47),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,Z5565,Z1473,Z1473⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z6549,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨Z3331,Z7266,Z3331,Z3331⟩⟩,⟨⟨Z911,Z4648,Z911,Z911⟩,⟨(R Z1761 u102 102),(R Z5657 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2731 53),Z6795,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3594,Z7428,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3840,(R Z7717 u64 64),(R u4 Z145 4)⟩,⟨Z1135,(R Z5297 u112 112),Z1135,Z1135⟩,⟨Z2028,Z6042,Z2028,Z2028⟩,⟨(R u57 Z2918 57),(R Z6991 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4276,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1296,(R (R Z5453 u91 91) u102 102),Z1296,Z1296⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨(R u124 Z3097 124),(R Z7160 u47 47),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4464 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1525 u14 14),(R (R (R Z5594 u32 32) u96 96) u102 102),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6628 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R Z7299 u77 77),Z3382,Z3382⟩⟩,⟨⟨Z970,Z4716,Z970,Z970⟩,⟨Z1813,(R Z5697 u102 102),Z1813,Z1813⟩,⟨(R u117 Z2750 117),Z6839,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3647,Z7468,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R (R Z7767 u47 47) u64 64),(R u68 Z165 68)⟩,⟨Z1167,(R (R Z5342 u32 32) u96 96),Z1167,Z1167⟩,⟨(R (R Z2080 u102 102) u112 112),Z6138,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4342 u91 91) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R Z5504 u91 91),Z1329,Z1329⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨(R (R Z3182 u46 46) u64 64),Z7191,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4510 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1566,(R (R Z5612 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u116 Z2602 116),(R (R Z6708 u47 47) u64 64),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3488,(R Z7347 u77 77),Z3488,Z3488⟩⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u68 Z1857 68),Z5766,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2783 117),Z6886,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3712,(R Z7511 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z7599,(R u65 Z26 65)⟩,⟨Z1088,Z5197,Z1088,Z1088⟩,⟨(R Z1946 u46 46),(R Z5849 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2844 117),(R Z6923 u77 77),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z244,Z4160,(R (R Z7831 u47 47) u64 64),Z244⟩,⟨Z1209,Z5384,Z1209,Z1209⟩,⟨Z2151,(R Z6230 u64 64),Z2151,Z2151⟩,⟨(R u121 Z2979 121),Z7076,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z490,(R (R Z4425 u32 32) u96 96),Z490,Z490⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5535 u112 112),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6510,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3259,Z7233,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z849 65),(R Z4596 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6759,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,⟨Z3566,Z7403,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,(R Z7675 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1120,(R (R Z5246 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2012,Z5994,Z2012,Z2012⟩,⟨(R u116 Z2897 116),Z6962,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z329 u79 79),Z4220,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1244 57),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2186,Z6306,Z2186,Z2186⟩,⟨(R u124 (R u116 Z3083 116) 124),Z7122,(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4446 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1484,(R Z5571 u112 112),Z1484,Z1484⟩,⟨Z2444,(R Z6568 u64 64),Z2444,Z2444⟩,⟨Z3351,Z7272,Z3351,Z3351⟩⟩,⟨⟨Z916,(R Z4656 u112 112),Z916,Z916⟩,⟨Z1765,(R Z5675 u102 102),Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z6813,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3603,Z7438,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R Z7726 u64 64),(R u4 Z153 4)⟩,⟨Z1153,(R Z5317 u91 91),Z1153,Z1153⟩,⟨Z2033,Z6062,Z2033,Z2033⟩,⟨(R u57 Z2926 57),(R Z7006 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4288 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R Z5469 u91 91),Z1302,Z1302⟩,⟨Z2225,Z6362,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7171 u47 47) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4474 u102 102),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1533,(R (R Z5599 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6652 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R Z7310 u77 77),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5075 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,Z5716,Z1817,Z1817⟩,⟨(R u53 Z2754 53),Z6851,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3675,Z7474,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3942,(R Z7781 u64 64),(R u68 Z169 68)⟩,⟨Z1175,(R (R Z5346 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u57 Z2086 57),(R Z6160 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z7042,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4362 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R (R Z5512 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2249,(R Z6448 u64 64),Z2249,Z2249⟩,⟨(R u110 Z3203 110),Z7195,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u15 Z711 15),Z4536,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1570 15),(R (R Z5617 u32 32) u96 96),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2635 u52 52),Z6725,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3495,(R (R Z7361 u64 64) u77 77),Z3495,Z3495⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5125 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5782,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R Z2805 u102 102),(R Z6900 u64 64),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3721,Z7525,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3778,(R Z7620 u47 47),(R u65 Z30 65)⟩,⟨Z1101,(R Z5220 u91 91),Z1101,Z1101⟩,⟨Z1977,Z5914,Z1977,Z1977⟩,⟨(R u117 Z2848 117),(R (R Z6929 u47 47) u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4170,(R (R Z7847 u47 47) u64 64),(R Z254 u14 14)⟩,⟨Z1218,(R Z5398 u112 112),Z1218,Z1218⟩,⟨(R Z2161 u46 46),(R Z6250 u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3010 57),Z7087,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,(R (R Z4430 u32 32) u96 96),Z517,Z517⟩,⟨(R (R Z1441 u91 91) u96 96),Z5545,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u110 Z2323 110),(R Z6532 u64 64),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3292,Z7243,Z3292,Z3292⟩⟩,⟨⟨Z882,Z4616,Z882,Z882⟩,⟨Z1729,(R (R Z5641 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u53 Z2721 53),(R Z6770 u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3577,(R Z7410 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R (R Z7686 u47 47) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1124,Z5258,Z1124,Z1124⟩,⟨Z2018,Z6006,Z2018,Z2018⟩,⟨(R u116 Z2902 116),Z6973,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z334,Z4238,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,Z6314,Z2204,Z2204⟩,⟨(R u124 (R u116 Z3087 116) 124),(R Z7134 u47 47),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4452 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u77 77),Z5586,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6582,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3357,(R Z7282 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z940,Z4676,Z940,Z940⟩,⟨Z1789,(R Z5683 u102 102),Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z6822,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3633,(R Z7450 u47 47),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R Z7740 u64 64),(R u4 Z157 4)⟩,⟨Z1158,(R Z5323 u91 91),Z1158,Z1158⟩,⟨Z2047,(R Z6100 u64 64),Z2047,Z2047⟩,⟨(R u121 Z2930 121),Z7017,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4314 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R Z5476 u91 91),Z1313,Z1313⟩,⟨Z2233,Z6382,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7178 u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4487 u102 102) u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u78 Z1543 78),(R (R Z5603 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2581 u52 52),(R Z6664 u47 47),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3422,(R Z7334 u77 77),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5731,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),Z6864,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3683,(R (R Z7487 u47 47) u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4138 u32 32) u96 96),(R Z7788 u47 47),(R u68 Z173 68)⟩,⟨Z1179,(R (R Z5351 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 Z2112 121),Z6174,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2946,Z7047,Z2946,Z2946⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4370 u32 32) u96 96),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1347,(R (R Z5516 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2266 u60 60),Z6462,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7201 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4558,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1594,(R (R Z5621 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u116 Z2648 116),(R Z6732 u77 77),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3505,(R (R Z7367 u47 47) u77 77),Z3505,Z3505⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5136 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),Z5795,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),Z6906,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3727,Z7541,Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33996 ok33996)
