import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s39335 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342681) (lf 8191327250706466537534) (lf 155653)) (node (lf 15503532199) (lf 927853678659469340) (lf 15503532199) (lf 15503532199)) (node (lf 118211393151171) (lf 1022395190134030348) (lf 118211393151171) (lf 118211393151171)) (node (lf 7047274597) (lf 936836693356052500) (lf 7047274597) (lf 7047274597))) (node (node (lf 1646761) (lf 94560953008135) (lf 1646761) (lf 1646761)) (node (lf 130304007577765) (lf 8412679162496524402732) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 103364831240252) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 936836693758705690) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 8926265396) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 1026932871938015284) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 1044959920871243838) (lf 1728707) (lf 1728707)) (node (lf 15839494332) (lf 999903581619077182) (lf 15839494332) (lf 15839494332))) (node (node (lf 51129237069845) (lf 126452897726560) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 1144027563506122816) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321741) (lf 1153018271025725452) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 7010609521500759752752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204359) (lf 3391845) (lf 1153049061244076102) (lf 1204359)) (node (lf 7046897705) (lf 1117010363385823260) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 1022438071088152588) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899561) (lf 8560117993903508357140) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 113254932381703) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 7527109347266800336942) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104534031) (lf 1022424878559035428) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577299093589848621104) (lf 1153025968546758682) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 29139004497941) (lf 102261024309253) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819259559) (lf 1035953265466703924) (lf 12819259559) (lf 12819259559)) (node (lf 120960373522580) (lf 1022438075651555408) (lf 120960373522580) (lf 120960373522580)) (node (lf 17249059064) (lf 1044949473497514064) (lf 17249059064) (lf 17249059064))) (node (node (lf 12819112079) (lf 837764092583575580) (lf 12819112079) (lf 12819112079)) (node (lf 1564847) (lf 927853679867445324) (lf 1564847) (lf 1564847)) (node (lf 69825364418639) (lf 1153035863212032012) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 8117450194722365145136) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 3020251147) (lf 8412499018511429255212) (lf 3020251147) (lf 3020251147)) (node (lf 5302231115) (lf 140752723230734) (lf 5302231115) (lf 5302231115)) (node (lf 13355938164704931299370) (lf 8560289130689348747284) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9961448974183116652550) (lf 783720902088310828) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 9371864819434403758126) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 1022420481317765168) (lf 122609439662223) (lf 122609439662223)) (node (lf 1728691) (lf 828753601639153702) (lf 1728691) (lf 1728691))) (node (node (lf 1761431) (lf 125353251864640) (lf 1761431) (lf 1761431)) (node (lf 94300641436780481642561560) (lf 8486421110491804434490) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 122609976631495) (lf 140753059471464) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178765) (lf 7674638258362913259556) (lf 3178765) (lf 3178765))) (node (node (lf 999903581619568782) (lf 95663954444316) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 5570601027) (lf 9371981929517390020684) (lf 5570601027) (lf 5570601027)) (node (lf 843875) (lf 7305658328797149446158) (lf 843875) (lf 843875)) (node (lf 3375425) (lf 1153049059767681072) (lf 3375425) (lf 3375425)))) (node (node (node (lf 335897) (lf 3424633) (lf 335897) (lf 335897)) (node (lf 33538124898317) (lf 927836086473326636) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140365) (lf 1022431474689376278) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 8117414151631694954518) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957263) (lf 837765197262700590) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526761) (lf 963872580610506804) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510223437) (lf 1022424879901212728) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185305) (lf 936849888300892216) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563942553) (lf 963883579015348302) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 8486529196882861523002) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 999887087602483212) (lf 16711885015) (lf 16711885015)) (node (lf 3326229) (lf 8117360117232259432486) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 918836583665713180) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 1144031961552781398) (lf 15369543875) (lf 15369543875)) (node (lf 1044961022799544484) (lf 1153030365788028942) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391821) (lf 1153043562746331192) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548871) (lf 3473755) (lf 1153049060707205182) (lf 548871)) (node (lf 15503581351) (lf 1035940071326973980) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 124805308317708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274569) (lf 140748226986004) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812045835) (lf 95660598853639) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884109) (lf 1116987273641721900) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 124807858618438) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 140748227035162) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 136347495333895) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 113256140750900) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836819) (lf 1022435875822960708) (lf 14832836819) (lf 14832836819)) (node (lf 1720444884563640382) (lf 936856485370658884) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 33537050976269) (lf 139647037456480) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685099180) (lf 1117010363385823296) (lf 12685099180) (lf 12685099180)) (node (lf 1567305453124812828) (lf 7010609501709550452748) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3326247) (lf 8191201142220318539824) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1153042464845299792) (lf 1335435)) (node (lf 15637749927) (lf 136347495694364) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 1022398488803180558) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 8191201126827155750932) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000833945388945089052676) (lf 6442680325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957880799342247591950) (lf 8412553062806469427246) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100949364644899552838074382) (lf 1022438072698765348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974965) (lf 1153035864151556122) (lf 974965) (lf 974965))) (node (node (lf 10182836931263069331460) (lf 1026922978548154426) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 104465954128038) (lf 1144040757645852724) (lf 104465954128038) (lf 104465954128038)) (node (lf 52232775720983) (lf 140751447810128) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 1044953871544025176) (lf 3293443) (lf 3293443))) (node (node (lf 12819062935) (lf 963864884028997660) (lf 12819062935) (lf 12819062935)) (node (lf 35738356260921) (lf 963882476886474828) (lf 35738356260921) (lf 35738356260921)) (node (lf 17114587343) (lf 1153049057351761932) (lf 17114587343) (lf 17114587343)) (node (lf 3473717) (lf 1153030368069730352) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 918828887084269612) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 846758100450377748) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 792721505414152214) (lf 1941675) (lf 1941675))) (node (node (lf 9961593105863866925062) (lf 927836090164428844) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715651726) (lf 9371873826633658515502) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191291231262545068174) (lf 936845486160740400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852564533) (lf 828759099197292592) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 139646903238720) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 927843784262795322) (lf 1531963) (lf 1531963)) (node (lf 999917878962176150) (lf 7231790286609372577804) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326221) (lf 1153018272636338212) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 1144009971319816220) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 9150548944137946316878) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 7674638246268285353998) (lf 1892579) (lf 1892579)) (node (lf 3522881) (lf 7969840217733447778360) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 1035922479140831276) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827885064449117683724) (lf 1044959918186889238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 7674701301061115166742) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 963865986829303854) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 1144016568389681204) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 882808887701962812) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140754200363224) (lf 1044936279357980728) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 1946378259) (lf 1144027564110495822) (lf 1946378259) (lf 1946378259)) (node (lf 855787295844221082) (lf 927853678659469376) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885001) (lf 6936714439023520940044) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 8191201136722760400934) (lf 3277079) (lf 3277079))) (node (node (lf 774711505958748292) (lf 1026922976333217820) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412634141899923931268) (lf 9150621006130030886998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 1153043559927758862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440975) (lf 1153025970828460092) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 1153042464039993412) (lf 286739)) (node (lf 3288670247) (lf 113256140750876) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1022418279878557708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258153) (lf 1153012774004375572) (lf 7047258153) (lf 7047258153))) (node (node (lf 10403029131) (lf 9060122652) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 9371972904725949218860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 124809469231198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 6936804518712649908250) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 102258876825607) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 1144027563506122804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14161584277) (lf 140752723673156) (lf 14161584277) (lf 14161584277)) (node (lf 141304358887647) (lf 140750643003460) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10478164998020038606860) (lf 1144039658604183652) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823350956079) (lf 136347495694400) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338127) (lf 1153024868095590412) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 7674701315354766327856) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3506535) (lf 8191345279398627213400) (lf 1597603)) (node (lf 12416589993) (lf 1144039658134208540) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 1022413881966198798) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 8191210134026410508308) (lf 893003) (lf 893003))) (node (node (lf 112711552835723) (lf 125353251864604) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 927837185984954414) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967751) (lf 846767996055027750) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 792723705108496420) (lf 974931) (lf 974931))) (node (node (lf 1252013892092182534) (lf 1144016568994218042) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 104465551376534) (lf 102261024358458) (lf 104465551376534) (lf 104465551376534)) (node (lf 103367511432038939215151174) (lf 1044959922616074328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 140752253616220) (lf 3547567) (lf 3547567))) (node (node (lf 14966841499) (lf 1116987273641295900) (lf 14966841499) (lf 14966841499)) (node (lf 11806208975238779568176) (lf 1026932871938179148) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 53332690018385) (lf 792721504877281294) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326265) (lf 1153035865627951152) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 1144008871808237612) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 1044959918052671508) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 140748227002390) (lf 1859787) (lf 1859787))) (node (node (lf 11745222795) (lf 1026915282100977708) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622125) (lf 1026916379263762478) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092016033906830) (lf 1022438073504071728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800679) (lf 936845490254381104) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 963882479503720524) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455804051498) (lf 8412679170193105797178) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777753) (lf 738678309214519308) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 8560118002699601379364) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 113254932578332) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1117005965339394126) (lf 1613893) (lf 1613893)) (node (lf 64328477483045) (lf 6936804512115580141582) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227973) (lf 8191246182614638837816) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253509) (lf 3383707) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 918828888426643500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082885) (lf 1022424877887946778) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 8560226081394077073430) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 1116988374025961518) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 6442975284) (lf 1466419) (lf 1466419)) (node (lf 114912791199888) (lf 1022431477239513148) (lf 114912791199888) (lf 114912791199888)) (node (lf 1153058409375531192) (lf 972880884343177276) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 3959644179) (lf 117656804655190) (lf 3959644179) (lf 3959644179)) (node (lf 1548349) (lf 1035940071326974016) (lf 1548349) (lf 1548349)) (node (lf 6376103963) (lf 1153011673955860492) (lf 6376103963) (lf 6376103963)) (node (lf 3277083) (lf 1153035864956862502) (lf 3277083) (lf 3277083))) (node (node (lf 1026915284316102788) (lf 112155286831132) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 98530627489893313900199942) (lf 1144039658134208608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 6936669407425293664276) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 8191291220809935880252) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1153035867104346182) (lf 1204357)) (node (lf 3825541157) (lf 1144027563506122780) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 1022424876948422668) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 8191147083631627206676) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476787339) (lf 112159112134684) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994347) (lf 927837185984856110) (lf 34637904994347) (lf 34637904994347)) (node (lf 52232238784583) (lf 1022413883442593828) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315726417) (lf 8117414153830718210074) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161240211) (lf 927843786745823290) (lf 14161240211) (lf 14161240211)) (node (lf 12416606359) (lf 125351037239348) (lf 12416606359) (lf 12416606359)) (node (lf 14832672917) (lf 1044959921408114758) (lf 14832672917) (lf 14832672917)) (node (lf 140754603065534) (lf 140750777221190) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 14966595739) (lf 1144050653720461432) (lf 14966595739) (lf 14966595739)) (node (lf 17114325179) (lf 1144039658134208576) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701903) (lf 8191237151226128269324) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408175) (lf 8560145030894435418160) (lf 3408175) (lf 3408175)))) (node (node (node (lf 303109) (lf 3391851) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 783720896652492844) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 1022431474152505358) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 8191291198819703324692) (lf 909355) (lf 909355))) (node (node (lf 7527046280383705464964) (lf 136347495137287) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155279) (lf 1144009971319963694) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967695) (lf 1022438072832983078) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 936838893184614436) (lf 679987) (lf 679987))) (node (node (lf 1253527) (lf 117656804573248) (lf 1253527) (lf 1253527)) (node (lf 66524816023605) (lf 1144016568389730362) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748167) (lf 1044959922884509788) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 1153012775078117412) (lf 3227913) (lf 3227913))) (node (node (lf 14966841487) (lf 95661806960668) (lf 14966841487) (lf 14966841487)) (node (lf 1441187618913452080) (lf 8486529206778466173004) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401457348688) (lf 1044923084010487822) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473723) (lf 8191345257408394657840) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598023) (lf 3506547) (lf 598023) (lf 598023)) (node (lf 12550758563) (lf 8412553061706957799468) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 1022413882503069718) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 6936804516513626652694) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 95666571739182) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288702993) (lf 9371981913024715604014) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 140749300326448) (lf 5436465225) (lf 5436465225)) (node (lf 66527500640313) (lf 1044931881311469616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780629) (lf 1035940073407561804) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559987) (lf 1026922976333529146) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691792317210438467608) (lf 855771899526365196) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195157) (lf 8191201135623248773156) (lf 3195157) (lf 3195157))) (node (node (lf 55528357437477) (lf 126450682724380) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940561512599404548) (lf 9371981930616901648462) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076771388835266596) (lf 8191201123528620867598) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 1153035866164822072) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3506559) (lf 1384593) (lf 1384593)) (node (lf 103915460059301) (lf 927836087681400876) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 124805576917028) (lf 112713566560397) (lf 112713566560397)) (node (lf 909391) (lf 1153049058022850582) (lf 909391) (lf 909391))) (node (node (lf 14027071633) (lf 102263641554996) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 139646432968756) (lf 1466531) (lf 1466531)) (node (lf 712787) (lf 1044938474623098940) (lf 712787) (lf 712787)) (node (lf 15906611389) (lf 140750106132540) (lf 15906611389) (lf 15906611389))) (node (node (lf 12550627467) (lf 1144031962022789206) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 113256140750912) (lf 33539064504365) (lf 33539064504365)) (node (lf 1558297154291318810) (lf 7674638245168773726220) (lf 1558297154291318810) (lf 1558297154291318810)) (node (lf 3195173) (lf 8117396151526836600880) (lf 3195173) (lf 3195173))) (node (node (lf 10847144904496058220550) (lf 125351036977180) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071984270166999206) (lf 828750302298963988) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490135) (lf 1153043563014766652) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 8191345265104976052286) (lf 548869)) (node (lf 11745419427) (lf 963882476215304220) (lf 11745419427) (lf 11745419427)) (node (lf 127007486173379) (lf 1022398488668962828) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 990879888884596756) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 94567060045852) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 9371909854331165917228) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 124807187529788) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 990879889287249946) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 125353251864628) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 1035940071326974004) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 140752723623998) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 1044939577892864062) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025421) (lf 136348368306272) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221912093) (lf 117654187327552) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321693) (lf 6936804511016068513804) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 7231970450385677025328) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3424613) (lf 8117540284307098763344) (lf 1335431)) (node (lf 11342766245) (lf 1144031961552699420) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 1022439170599796748) (lf 5973352521) (lf 5973352521)) (node (lf 1117020816129425608) (lf 1153022669609173012) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 113258757996572) (lf 1155085) (lf 1155085)) (node (lf 34637770743823) (lf 7600896323561772761134) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232104501263) (lf 1022425978070679588) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657385143260282928) (lf 1153029267081691162) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 83417800140907063963435012) (lf 102263507648570) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819259543) (lf 1117018059967332404) (lf 12819259543) (lf 12819259543)) (node (lf 120960776175764) (lf 999913473130086480) (lf 120960776175764) (lf 120960776175764)) (node (lf 3162371) (lf 140751448309840) (lf 3162371) (lf 3162371))) (node (node (lf 14966595727) (lf 94562295316508) (lf 14966595727) (lf 14966595727)) (node (lf 17114325167) (lf 8412643151291691417676) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579599) (lf 8191345237617185357836) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375413) (lf 1153029268558086192) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3375473) (lf 1613957) (lf 1613957)) (node (lf 3154468899) (lf 9371729710346070769708) (lf 3154468899) (lf 3154468899)) (node (lf 630859) (lf 124805308383252) (lf 630859) (lf 630859)) (node (lf 1958125) (lf 1153043560330412052) (lf 1958125) (lf 1958125))) (node (node (lf 9961593089371192508422) (lf 94566925893676) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7010555477762724118670) (lf 7896134300734210031662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 855780692867924016) (lf 131405532684431) (lf 131405532684431)) (node (lf 15168323762) (lf 846768000148668454) (lf 15168323762) (lf 15168323762))) (node (node (lf 1253401) (lf 136347495432197) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9150503897146556252218) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 720654015100207116) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 8117360116132747804708) (lf 3195149) (lf 3195149))) (node (node (lf 999903581619536014) (lf 1026916379263352860) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 5033746499) (lf 963883576398102606) (lf 5033746499) (lf 5033746499)) (node (lf 811075) (lf 1153012773601722382) (lf 811075) (lf 811075)) (node (lf 3408193) (lf 7010609525898806263864) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598057) (lf 3449251) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 963864884029161516) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 1022435872735952918) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 8191201127926667378710) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 95666437619758) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 102261024309300) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436448785) (lf 140752723574840) (lf 5436448785) (lf 5436448785)) (node (lf 141303956185273) (lf 972878685319921720) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139161) (lf 113258623926350) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 9371972912422530613306) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 1044923083876270092) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 8560081975002093977638) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414894044227608580) (lf 927843783054671900) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13758963909) (lf 8486529212276024311894) (lf 13758963909) (lf 13758963909)) (node (lf 1062975421309026468) (lf 8191291195521168441358) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457357) (lf 7231979464182001549372) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 8191291225207982391364) (lf 155659)) (node (lf 8486285992611741450374) (lf 1117004865827602460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 1022407284762116108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274537) (lf 6493992585651732906004) (lf 7047274537) (lf 7047274537))) (node (node (lf 1812062219) (lf 95666571690012) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 1144008871808598060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 124808529707088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 6936768489915630878746) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 139646903238708) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 1026933971449659444) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564352197) (lf 1022438074846249028) (lf 14564352197) (lf 14564352197)) (node (lf 1720444884563509310) (lf 972885282389688388) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 51129237020685) (lf 1035953267547095140) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 1144031961552699456) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 7674692288364302270476) (lf 1810637) (lf 1810637)) (node (lf 3375405) (lf 8560136023695180660784) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3408231) (lf 8560289163674697580624) (lf 1597579)) (node (lf 11879653541) (lf 139646433230876) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 1022399588314824718) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129196200) (lf 8560136008302017871892) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81000834017453136196747268) (lf 8926265372) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 91277957943850287122169870) (lf 8486340039101441851438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300615) (lf 1022439172210409508) (lf 114912858300615) (lf 114912858300615)) (node (lf 958547) (lf 8191345245313766752282) (lf 958547) (lf 958547))) (node (node (lf 10268876947) (lf 1026922978682372154) (lf 10268876947) (lf 10268876947)) (node (lf 104465954128022) (lf 918836583665762362) (lf 104465954128022) (lf 104465954128022)) (node (lf 48934106488855) (lf 140752723771472) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 140751985180760) (lf 3326211) (lf 3326211))) (node (node (lf 14966546583) (lf 94564442800156) (lf 14966546583) (lf 14966546583)) (node (lf 35738356260913) (lf 8486466156383682871372) (lf 35738356260913) (lf 35738356260913)) (node (lf 139652943757518) (lf 8191020979543525720078) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211577) (lf 7969930285327948841008) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 927836086473228332) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 1022420479438716948) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 828750302433181718) (lf 1958115) (lf 1958115))) (node (node (lf 9731956875) (lf 963864887183458348) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959783715618958) (lf 963865984212058158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 1022431476434206768) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523817079) (lf 846773497706807344) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 139646432968711) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399019) (lf 8486430117691059191866) (lf 34638710399019) (lf 34638710399019)) (node (lf 972895731106496662) (lf 8191020978444014092300) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162383) (lf 6936804524210208047140) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 102258474123292) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 9371909873022863589454) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 8191147080333092323342) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 8117414170323392626744) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 1116987273641459756) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 124805308432410) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 1153025968278323222) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715087) (lf 95666437881902) (lf 10805715087) (lf 10805715087)) (node (lf 97318457409680) (lf 112155286831156) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858316945) (lf 1022424880169648188) (lf 114912858316945) (lf 114912858316945)) (node (lf 140754200363192) (lf 140749837697080) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 32437539397643) (lf 117654187327493) (lf 32437539397643) (lf 32437539397643)) (node (lf 855787295844155546) (lf 963882476215304256) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711884953) (lf 7674584201973245181964) (lf 16711884953) (lf 16711884953)) (node (lf 3293463) (lf 1153025969352065062) (lf 3293463) (lf 3293463))) (node (node (lf 8412490009117514285188) (lf 1035930175722176540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 9371981935014948159574) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1153049057485979662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457359) (lf 7674737350748855124028) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 1153049061109858372) (lf 548883)) (node (lf 3825541159) (lf 1026933971449659420) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 846753702403866636) (lf 1646665) (lf 1646665)) (node (lf 8121032777) (lf 6789194534027151147028) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476770955) (lf 102263641554972) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 9371981911925203976236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 127558583844968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 1153022670011826202) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 102263641604154) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 117654187327540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832836805) (lf 1022431477910601798) (lf 14832836805) (lf 14832836805)) (node (lf 141304358887615) (lf 936857584882286662) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805797015) (lf 1144039658738401380) (lf 10805797015) (lf 10805797015)) (node (lf 69823216705583) (lf 139646433230912) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523620447) (lf 8117423153333391573004) (lf 8523620447) (lf 8523620447)) (node (lf 3506477) (lf 7969849220534656024624) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 8560289170271767347292) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 1117019159478976540) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 846754801915494414) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1153025968144105492) (lf 892971) (lf 892971))) (node (node (lf 112711552868493) (lf 125353386082332) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155303) (lf 963865983540789294) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 1022424878693253158) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 828752502127525924) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 112159112134720) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 1026922976333267002) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 140752723837016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 1044957170078908510) (lf 3383707) (lf 3383707))) (node (node (lf 12819030159) (lf 1144008871808172060) (lf 12819030159) (lf 12819030159)) (node (lf 1441187619047702584) (lf 1035940071327137868) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332555800657) (lf 846764700405825550) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359035) (lf 8117540266714912718896) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 837764092986343468) (lf 11745452195) (lf 11745452195)) (node (lf 927853687049044106) (lf 124805308399638) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859755) (lf 1153012774138593302) (lf 1859755) (lf 1859755))) (node (node (lf 13892706443) (lf 1116987274514333740) (lf 13892706443) (lf 13892706443)) (node (lf 3288719405) (lf 1035923578652721198) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 999895880944042032) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 972874287273410608) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 112159112298572) (lf 10805780631) (lf 10805780631)) (node (lf 11584834534455804051482) (lf 8486466146488078221370) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769431) (lf 792721504743063564) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 7010609514903689986084) (lf 3293455) (lf 3293455))) (node (node (lf 8338730055520019054755) (lf 117653515960348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953832472922519257092) (lf 1144027563506270286) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731139018789) (lf 8191183109130111352846) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293509) (lf 7969930289725995352120) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384581) (lf 3408255) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 8412634126500250615852) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301387) (lf 1022438072027676698) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 1153035863883120662) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 1116988373152940039) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 125351036977204) (lf 3959857203) (lf 3959857203)) (node (lf 114912791167120) (lf 972880880249536572) (lf 114912791167120) (lf 114912791167120)) (node (lf 17248919773) (lf 990895282852692028) (lf 17248919773) (lf 17248919773))) (node (node (lf 3959644171) (lf 1026938371710943318) (lf 3959644171) (lf 3959644171)) (node (lf 35738222026805) (lf 1117004865827602496) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241738779) (lf 6936768482219049484300) (lf 6241738779) (lf 6241738779)) (node (lf 3375389) (lf 1153049059096592422) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 113254932676636) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1117019159478976608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 8191048004439824875540) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 1153035866433257532) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8191345269503022563398) (lf 1335429)) (node (lf 7046766629) (lf 117654187327516) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 1022425976460066828) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 1153018271562596372) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 112159246352412) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 963865983540690990) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 1022418281489170468) (lf 44535523106831) (lf 44535523106831)) (node (lf 7047094321) (lf 8560136011600552755226) (lf 7047094321) (lf 7047094321))) (node (node (lf 7748434236364146507923) (lf 927843786880041018) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 126450683084852) (lf 12819308711) (lf 12819308711)) (node (lf 120960776290500) (lf 140752723689542) (lf 120960776290500) (lf 120960776290500)) (node (lf 140754602934462) (lf 972891879459455056) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 10805764239) (lf 1144050653250650119) (lf 10805764239) (lf 10805764239)) (node (lf 12819325103) (lf 1117019159478976576) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 1153029266142167052) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 1153025970023153712) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3457387) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 7527055302971760164908) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 1022438071222370318) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 8560226080294565445652) (lf 811083) (lf 811083))) (node (node (lf 918828891447050372) (lf 136348502523932) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458762415) (lf 7600977388355065577518) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609439695047) (lf 1044959919260631078) (lf 122609439695047) (lf 122609439695047)) (node (lf 13651122103079349665842) (lf 990882088713158692) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237139) (lf 6442975237) (lf 1237139) (lf 1237139)) (node (lf 11511056563710483300376) (lf 7600977394952135344186) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 122610110881991) (lf 140752723869788) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 6789194542823244169252) (lf 3260681) (lf 3260681))) (node (node (lf 855771900466610318) (lf 918829986595848220) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1597507) (lf 9150611993433217990732) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 140748226936846) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506491) (lf 8560280138883256778800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3252619) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 8486340038001930223660) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 846759199962005526) (lf 42336231399437) (lf 42336231399437)) (node (lf 893029) (lf 1153022669743390742) (lf 893029) (lf 893029))) (node (node (lf 1187857) (lf 837765192095219717) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 102258876825652) (lf 4362477609) (lf 4362477609)) (node (lf 6510223439) (lf 140752723509296) (lf 6510223439) (lf 6510223439)) (node (lf 13872496543863466164312) (lf 140749300826160) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 1117004866700378188) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 1035930175722487866) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601495359512) (lf 882793497290637324) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227925) (lf 8560136017098110894116) (lf 3227925) (lf 3227925))) (node (node (lf 55528894341157) (lf 136347495333916) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512800755716) (lf 1026938369496318038) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108474179749) (lf 1153024868229808142) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 8117540271112959230008) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646737) (lf 3539327) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 8412643133699505373228) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 124805711134758) (lf 121509793849485) (lf 121509793849485)) (node (lf 909359) (lf 792721505682587674) (lf 909359) (lf 909359))) (node (node (lf 14027202705) (lf 8926003252) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 927853678659469364) (lf 1466515) (lf 1466515)) (node (lf 680003) (lf 1044959920737026108) (lf 680003) (lf 680003)) (node (lf 17181802716) (lf 936853186835775550) (lf 17181802716) (lf 17181802716))) (node (node (lf 102264984453258) (lf 1144031962157006934) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504349) (lf 1026933971449659456) (lf 33539064504349) (lf 33539064504349)) (node (lf 1558296054108602394) (lf 8117360102938608271372) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3260709) (lf 8191183127821809025072) (lf 3260709) (lf 3260709))) (node (node (lf 10847144907794660253702) (lf 126450682822684) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118210990497987) (lf 9371981942711529554020) (lf 118210990497987) (lf 118210990497987)) (node (lf 1044962122311188646) (lf 846764700808478740) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3178841) (lf 8117504245614475083838) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 8560289153779092930622) (lf 90119)) (node (lf 127005338427555) (lf 112156629106716) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 1022399588180606988) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 999887088139354132) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1138699) (lf 95660598853637) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 1026915279752134700) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 124807321747518) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 999887088542007322) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 125351036878855) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 1144026463994478644) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1022425980218163268) (lf 14430134467) (lf 14430134467)) (node (lf 69826975096895) (lf 140750240350270) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 51129237069837) (lf 136348502524000) (lf 51129237069837) (lf 51129237069837)) (node (lf 33538661785629) (lf 1026938369496236096) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241755165) (lf 8191183108030599725068) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 7674692308155511570480) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3457381) (lf 1153040265822011472) (lf 1597575)) (node (lf 11879653543) (lf 125351037239324) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 1044959917515800588) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129425576) (lf 7010609506107596963860) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 42334217805837) (lf 117656670355484) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 7896044228741662457902) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 972867686110003236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385142991847472) (lf 8117504225823265783834) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10182728842672787832836) (lf 102261024309255) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12013854871) (lf 1144039658134208564) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 1022439175163199568) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 990910676015480920) (lf 3195139) (lf 3195139))) (node (node (lf 14966841505) (lf 918828887084204060) (lf 14966841505) (lf 14966841505)) (node (lf 2089151) (lf 9150512914241415659596) (lf 2089151) (lf 2089151)) (node (lf 14967038159) (lf 1153042460281896972) (lf 14967038159) (lf 14967038159)) (node (lf 3391797) (lf 8117459201921619902512) (lf 3391797) (lf 3391797)))) (node (node (node (lf 122887) (lf 3408241) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 837764092583641132) (lf 3959808043) (lf 3959808043)) (node (lf 647243) (lf 1022407285298987028) (lf 647243) (lf 647243)) (node (lf 1941731) (lf 1153049057888632852) (lf 1941731) (lf 1941731))) (node (node (lf 81605370723237347941498886) (lf 837764097616855084) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 927837187193028654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131406606491791) (lf 1022424879364341808) (lf 131406606491791) (lf 131406606491791)) (node (lf 8121131109) (lf 936839992696242214) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910037) (lf 136348368306240) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 9371864826031473524794) (lf 16711622809) (lf 16711622809)) (node (lf 122609976533143) (lf 720657313635139596) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 8191147092427720228900) (lf 3244301) (lf 3244301))) (node (node (lf 999903581216882830) (lf 1035923578652311580) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13356277955) (lf 8412679181188222074958) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 6936768483318561112078) (lf 811043) (lf 811043)) (node (lf 3440961) (lf 7231970454783723536440) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869320014184452) (lf 3473785) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 94564442964012) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1022438071759241238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 8560136009401529499670) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 918829990421299246) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 1026922976333217844) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510223433) (lf 855787289937690684) (lf 6510223433) (lf 6510223433)) (node (lf 141303956054201) (lf 990893083829436472) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 113258758144078) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 9150620990736868098106) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043081) (lf 140748226920460) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211543) (lf 1153018272770555942) (lf 3211543) (lf 3211543))) (node (node (lf 125905692565667) (lf 963872580610506780) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576645) (lf 9150611998930776129622) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 1153035863346249742) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 7674701321951836094524) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 1153035866970128452) (lf 286731)) (node (lf 1384489) (lf 1144026463994478620) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1022408384273760268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 7231862348601457147924) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885902347) (lf 8925904924) (lf 2885902347) (lf 2885902347)) (node (lf 8707709976289488486564) (lf 8486529189186280128556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 124809066578008) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 7010555466210603302938) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 102258876825605) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 1035941170838618164) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564352149) (lf 1022439174357893188) (lf 14564352149) (lf 14564352149)) (node (lf 1720444884026638398) (lf 990899680899203140) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 51131384569877) (lf 1117018060839911524) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738356244527) (lf 125351037239360) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 8117414146134136815628) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 1153024870511509552) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3424615) (lf 1153043564356943952) (lf 1335443)) (node (lf 12416524453) (lf 1035953265466703900) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 1022401787338113038) (lf 14564270279) (lf 14564270279)) (node (lf 1117020815994978472) (lf 1153024868632461332) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 81000834017453136398098436) (lf 6442680327) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524510375) (lf 9371783754641110941742) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300559) (lf 1044959919126413348) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 1153043560733065242) (lf 958515) (lf 958515))) (node (node (lf 83572884127876) (lf 1116994971229945914) (lf 83572884127876) (lf 83572884127876)) (node (lf 101167016493206) (lf 927843783054721082) (lf 101167016493206) (lf 101167016493206)) (node (lf 47834326425623) (lf 1022438076188426328) (lf 47834326425623) (lf 47834326425623)) (node (lf 3416479) (lf 999920074293493852) (lf 3416479) (lf 3416479))) (node (node (lf 12819062927) (lf 1026915279751708700) (lf 12819062927) (lf 12819062927)) (node (lf 35738356228145) (lf 9150548943038434689100) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332690051161) (lf 1153002877996924942) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277113) (lf 8117504237917893689392) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1171591) (lf 3506545) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 963864884029063212) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 1022424877485293588) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 846764700942696470) (lf 1958091) (lf 1958091))) (node (node (lf 11745239183) (lf 94566926254124) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 8486466139891008454702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 1022435874480783408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147495) (lf 855780696961564720) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 139647037456448) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 9371873833230728282170) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917878962077846) (lf 720660612170072076) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3211535) (lf 7674674287159932289060) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 4295393308) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1026933971449806926) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 8560081961807954444302) (lf 1859747) (lf 1859747)) (node (lf 3178821) (lf 8191201146618365050936) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646727) (lf 3416479) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1144008871808335916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939107644646129676) (lf 1022413882771505178) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941709) (lf 8191246163922941165590) (lf 1941709) (lf 1941709))) (node (node (lf 11879456911) (lf 95666572099630) (lf 11879456911) (lf 11879456911)) (node (lf 97318457376912) (lf 113254932676660) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912791199944) (lf 891816086956720188) (lf 114912791199944) (lf 114912791199944)) (node (lf 140754200232120) (lf 855787294031331388) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1946378251) (lf 117656670437462) (lf 1946378251) (lf 1946378251)) (node (lf 846779546229620890) (lf 112156629106752) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1117012018962432152) (lf 8191093036038052151308) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3326231) (lf 1153029267886997542) (lf 3326231) (lf 3326231))) (node (node (lf 1026913085091496068) (lf 1116994970222805020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687899719) (lf 1035953265466703968) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 720658413683654676) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490127) (lf 7969930291925018607676) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 8117504250012521594950) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1035941170838618140) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 1022420478901846028) (lf 4899528773) (lf 4899528773)) (node (lf 8121032745) (lf 6936768486617095995412) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624254603) (lf 8926003228) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 837765192095268910) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 17181728928) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712428351662) (lf 7010609509406131847194) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161207443) (lf 918836587491065914) (lf 14161207443) (lf 14161207443)) (node (lf 12819308723) (lf 1117010363385823284) (lf 12819308723) (lf 12819308723)) (node (lf 14832836757) (lf 1022435875957178438) (lf 14832836757) (lf 14832836757)) (node (lf 141304358756543) (lf 999907979665588294) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805797007) (lf 1144040758115811430) (lf 10805797007) (lf 10805797007)) (node (lf 12819325103) (lf 1035953265466703936) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001999) (lf 8191210129628363997196) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522861) (lf 8117423173124600873008) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106501) (lf 3342697) (lf 1153049062720471132) (lf 106501)) (node (lf 15637881001) (lf 1144040757645852700) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 1022424877082640398) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 8191246162823429537812) (lf 909411) (lf 909411))) (node (node (lf 774698310208405636) (lf 126452897726492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 95663954591790) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606508239) (lf 1022425978204897318) (lf 131406606508239) (lf 131406606508239)) (node (lf 811091) (lf 846766900637040676) (lf 811091) (lf 811091))) (node (node (lf 1252047977019793414) (lf 117653516058629) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 35737953542185) (lf 1035930175722225722) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511405016791359471638) (lf 999920070199853148) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 140752387833950) (lf 3178761) (lf 3178761))) (node (node (lf 14966513807) (lf 95661001654300) (lf 14966513807) (lf 14966513807)) (node (lf 1441187619047702576) (lf 1117004865827766348) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12986944728738600517712) (lf 936836692953399310) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 8191327243009885143088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 12550791339) (lf 7527109346167288709164) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 1022407285433204758) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 6936768487716607623190) (lf 1663147) (lf 1663147))) (node (node (lf 113811198697611) (lf 1144008872278605868) (lf 113811198697611) (lf 113811198697611)) (node (lf 4362477615) (lf 1116988373153349678) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412365) (lf 1022439173015715888) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798679) (lf 990888685782925360) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 112159246516300) (lf 12416393367) (lf 12416393367)) (node (lf 11584834534455803985946) (lf 9150548933142830039098) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287348761) (lf 828750301762093068) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326223) (lf 7674692301558441803812) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 6442876956) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9371972923417646891086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 1153022669206519822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 8117504242315940200504) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3441023) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 9371864818334892130348) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1044959918455324698) (lf 114912724082829) (lf 114912724082829)) (node (lf 909415) (lf 8191345243114743496726) (lf 909415) (lf 909415))) (node (node (lf 14026940557) (lf 1144009971790233646) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 126450682822708) (lf 3557187619) (lf 3557187619)) (node (lf 114912656949392) (lf 990895278759051324) (lf 114912656949392) (lf 114912656949392)) (node (lf 17248919741) (lf 999902482107449404) (lf 17248919741) (lf 17248919741))) (node (node (lf 10404224881745549475850) (lf 1035945571099918422) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 35738222026797) (lf 1144026463994478656) (lf 35738222026797) (lf 35738222026797)) (node (lf 1558297154291384394) (lf 7010555458514021908492) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3490077) (lf 6936804530807277813808) (lf 3490077) (lf 3490077))) (node (node (lf 10846892702916925472774) (lf 117653516058652) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821732469624815622) (lf 1144040757645852768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 738678309751390228) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 1153040264479834172) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8560289158177139441734) (lf 1597573)) (node (lf 3825606697) (lf 1026938369496236060) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 1022431474018287628) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 6936804515414115024916) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 113254932381701) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994343) (lf 95663954493486) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784527) (lf 846766896543399972) (lf 52232238784527) (lf 52232238784527)) (node (lf 1657385143260479568) (lf 1153024869035114522) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1220629) (lf 963872583764852794) (lf 1220629) (lf 1220629)) (node (lf 12819308695) (lf 136347495694388) (lf 12819308695) (lf 12819308695)) (node (lf 120960776290452) (lf 1022435876628267088) (lf 120960776290452) (lf 120960776290452)) (node (lf 140203706269886) (lf 990906277968969808) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12819112087) (lf 783720896249823260) (lf 12819112087) (lf 12819112087)) (node (lf 140200551866543) (lf 1144040757645852736) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523604055) (lf 8117504218126684389388) (lf 8523604055) (lf 8523604055)) (node (lf 3522863) (lf 7674728336952530599984) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1155205) (lf 3506539) (lf 1155205) (lf 1155205)) (node (lf 3020251171) (lf 7895990184446622285868) (lf 3020251171) (lf 3020251171)) (node (lf 8560262142083443769540) (lf 1022439170734014478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811051) (lf 1153035863748902932) (lf 811051) (lf 811051))) (node (node (lf 918828891648401540) (lf 139646903238684) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403519221903) (lf 7896125293534955274286) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 140752723427366) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 1044925284241702948) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 8926265408) (lf 14429642899) (lf 14429642899)) (node (lf 11511308765289616048152) (lf 7896125300132025040954) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881943) (lf 1044959923018727518) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293449) (lf 6936768495413189017636) (lf 3293449) (lf 3293449))) (node (node (lf 999887088542466190) (lf 927837185984806940) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4765294659) (lf 9371972922318135263308) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8191093037137563779086) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 1153042462697816112) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3375481) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 9371783753541599313964) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 1022424877619511318) (lf 51132727140421) (lf 51132727140421)) (node (lf 893005) (lf 7010609507207108591638) (lf 893005) (lf 893005))) (node (node (lf 1140973581) (lf 837765197128482862) (lf 1140973581) (lf 1140973581)) (node (lf 4362477585) (lf 918836583665713204) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 846777891659677752) (lf 5436465169) (lf 5436465169)) (node (lf 13872496543863466164280) (lf 846777895753318456) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877013) (lf 1144026464464650316) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 1116994970223116346) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900407449987383320) (lf 936836692819181580) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3277077) (lf 1153024869706203172) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 139646432870428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 1035945568885276758) (lf 13758931139) (lf 13758931139)) (node (lf 1062977070778040516) (lf 1153025967741452302) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342663) (lf 8191345261806441168952) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384601) (lf 94560953008133) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 9371873825534146887724) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 124806382223408) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 828750302701617178) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 112159112134708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 963882476215304244) (lf 12550824099) (lf 12550824099)) (node (lf 679955) (lf 1022424880303865918) (lf 679955) (lf 679955)) (node (lf 17181802684) (lf 972881983854805054) (lf 17181802684) (lf 17181802684))) (node (node (lf 15944730714125) (lf 125353251864672) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 1035941170838618176) (lf 33539064438813) (lf 33539064438813)) (node (lf 1558297153620230170) (lf 8191147079233580695564) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3309861) (lf 8560118009296671146032) (lf 3309861) (lf 3309861))) (node (node (lf 10847144907794593103878) (lf 136347495432220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118211393167559) (lf 9372063007504822370404) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071983720075411622) (lf 855771900063236116) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3227993) (lf 8191291221909447508030) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 1153043563148984382) (lf 155655)) (node (lf 15503515811) (lf 1026932871938015260) (lf 15503515811) (lf 15503515811)) (node (lf 127008023109831) (lf 1022401787203895308) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032807) (lf 1044923084413141012) (lf 8121032807) (lf 8121032807))) (node (node (lf 1006739467) (lf 95666437472284) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 1035922479141093420) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 124807724400708) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 1044923084815794202) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570256915) (lf 136348368306228) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286613) (lf 963883575726948404) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 1022431477776384068) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 891820489096872004) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 51131384569883) (lf 139646903238752) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107373) (lf 1035945568885194816) (lf 12685107373) (lf 12685107373)) (node (lf 53332555702301) (lf 1153022669072302092) (lf 53332555702301) (lf 53332555702301)) (node (lf 3309863) (lf 7969840213335401267248) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3539301) (lf 8191345275000580702288) (lf 1204363)) (node (lf 12416524455) (lf 126450683084828) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 140752723214348) (lf 7047159881) (lf 7047159881)) (node (lf 1049465172316979368) (lf 7674692292762348781588) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 80999653353768227677749252) (lf 117656804573212) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 837765194645454894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 1022435873675477028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657384043480219696) (lf 8191291202118238208026) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10182836929063844724740) (lf 102263641866298) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819161239) (lf 1117019159478976564) (lf 12819161239) (lf 12819161239)) (node (lf 52232775721031) (lf 1044959922079203408) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 999917875270238296) (lf 3260675) (lf 3260675))) (node (node (lf 10403111055) (lf 927836086473162780) (lf 10403111055) (lf 10403111055)) (node (lf 17114325167) (lf 9371873843126332932172) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1153043559793541132) (lf 17114587351) (lf 17114587351)) (node (lf 3424565) (lf 8191246178216592326704) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 94562295382060) (lf 3959775267) (lf 3959775267)) (node (lf 614467) (lf 1022418280415428628) (lf 614467) (lf 614467)) (node (lf 1941707) (lf 747685509140365334) (lf 1941707) (lf 1941707))) (node (node (lf 9961593105863934074886) (lf 94566925991980) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781442908838841073806) (lf 8486430111093989425198) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 1022425978875985968) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131061) (lf 140748629737510) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410071) (lf 139646432968709) (lf 3825410071) (lf 3825410071)) (node (lf 136351858360472) (lf 7896134307331279798330) (lf 136351858360472) (lf 136351858360472)) (node (lf 999917878962176198) (lf 6936642381429482881036) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260685) (lf 8560081973902582349860) (lf 3260685) (lf 3260685))) (node (node (lf 10805772432) (lf 1116988373152940060) (lf 10805772432) (lf 10805772432)) (node (lf 13624713411) (lf 8486466157483194499150) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 7010555459613533536270) (lf 1876195) (lf 1876195)) (node (lf 3473729) (lf 7674692312553558081592) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1187975) (lf 3506553) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 1026915279751872556) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 1022439171270885398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941733) (lf 1153024868766679062) (lf 1941733) (lf 1941733))) (node (node (lf 5436219409) (lf 963865986695086126) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409704) (lf 1035930175722176564) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510223377) (lf 1022421581634715708) (lf 6510223377) (lf 6510223377)) (node (lf 136904835801273) (lf 999900283084193848) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 32437539397651) (lf 1144027563976278094) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844221098) (lf 9371981919621785370682) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136903762043033) (lf 6493992581253686394892) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227927) (lf 8560118003799113007142) (lf 3227927) (lf 3227927))) (node (node (lf 125905692598437) (lf 102261024309276) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369609413) (lf 9371972927815693402198) (lf 15369609413) (lf 15369609413)) (node (lf 57731273252903) (lf 1153040261392826382) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359055) (lf 7969849227131725791292) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 548875) (lf 3277149) (lf 8191345268403510935620) (lf 548875)) (node (lf 2751782949) (lf 963883575726948380) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 1022413881831981068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8121032805) (lf 7674584206371291693076) (lf 8121032805) (lf 8121032805))) (node (node (lf 9597722763) (lf 3489890311) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 124809335013468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 1153018271965249562) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 102263507386426) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1117005965339246644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832787653) (lf 1044959921273897028) (lf 14832787653) (lf 14832787653)) (node (lf 14093884494345342271550) (lf 1044942876427747396) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 51131384569869) (lf 1117018059967332359) (lf 51131384569869) (lf 51131384569869)) (node (lf 69823350956091) (lf 126450683084864) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338135) (lf 8191201122429109239820) (lf 6510338135) (lf 6510338135)) (node (lf 3440941) (lf 7305766433879904206896) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1153049061915164752) (lf 1597587)) (node (lf 15637749925) (lf 1117018059967332380) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 124805308334094) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 7674701299961603538964) (lf 909421) (lf 909421))) (node (node (lf 95117487743115) (lf 9060483100) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155307) (lf 918829986595995694) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609573945543) (lf 140752723410980) (lf 122609573945543) (lf 122609573945543)) (node (lf 974947) (lf 1153049058291286042) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 1144016568860000314) (lf 1237015) (lf 1237015)) (node (lf 104465954029718) (lf 963872580610555962) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232641372183) (lf 1022439175700070488) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 1044956070567280732) (lf 3514795) (lf 3514795))) (node (node (lf 14966546575) (lf 1035922479140667420) (lf 14966546575) (lf 14966546575)) (node (lf 35738222010417) (lf 9371909871923351961676) (lf 35738222010417) (lf 35738222010417)) (node (lf 53332690051153) (lf 1153003977508569102) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309881) (lf 8191291214212866113584) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 94564442865708) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 1022439171136667668) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 990879889018814486) (lf 1958059) (lf 1958059))) (node (node (lf 13892722831) (lf 1026915281966759980) (lf 13892722831) (lf 13892722831)) (node (lf 1450033) (lf 9371909855430677545006) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 990888681689284656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147479) (lf 891809493980594224) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 963882479369502796) (lf 5973155865) (lf 5973155865)) (node (lf 34638576050203) (lf 963872581281824826) (lf 34638576050203) (lf 34638576050203)) (node (lf 999917328870719638) (lf 8191048000041778364428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244303) (lf 8117396144929766834212) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 112155286732828) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1035941170838765646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1153018271159943182) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 8560136028093227171896) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187973) (lf 3359103) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 7896125292435443646508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 846761398985261082) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941677) (lf 8117504223624242528278) (lf 1941677) (lf 1941677))) (node (node (lf 14026940559) (lf 1026916381478387758) (lf 14026940559) (lf 14026940559)) (node (lf 97318323159184) (lf 117653516058676) (lf 97318323159184) (lf 97318323159184)) (node (lf 941365585509941392) (lf 936852083230507068) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136904768684216) (lf 936852087324147772) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 3959660571) (lf 117654187327495) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 1026932871938015296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6376104011) (lf 8560027917512914272268) (lf 6376104011) (lf 6376104011)) (node (lf 3162395) (lf 8191291208715307974694) (lf 3162395) (lf 3162395))) (node (node (lf 1026915284114751620) (lf 1144016568389681180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 1117018059967332448) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 720660612706942996) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 8117504244514963456060) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 8191291226307494019142) (lf 1138821)) (node (lf 3288670245) (lf 1117005965339246620) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 1022421578413490188) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 7010555462912068419604) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403045515) (lf 9060220956) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 95661807009838) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1022408385884373028) (lf 1695823) (lf 1695823)) (node (lf 7449747505) (lf 7674692296060883664922) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013756563) (lf 918836587625283642) (lf 12013756563) (lf 12013756563)) (node (lf 12416606375) (lf 1144031961552699444) (lf 12416606375) (lf 12416606375)) (node (lf 14564237461) (lf 1022439174492110918) (lf 14564237461) (lf 14564237461)) (node (lf 140754603065566) (lf 1044943975939375174) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 12819112091) (lf 1144040758250029158) (lf 12819112091) (lf 12819112091)) (node (lf 1564859) (lf 1117018059967332416) (lf 1564859) (lf 1564859)) (node (lf 69825498701911) (lf 1153025967607234572) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359023) (lf 8191210149419573297200) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3359083) (lf 1153049062854688862) (lf 172037)) (node (lf 8560118009301034123428) (lf 1144050653250650140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 1022425976594284558) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 8117504222524730900500) (lf 909387) (lf 909387))) (node (node (lf 918813498284261508) (lf 136347495137285) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221927) (lf 1035923578652459054) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609573945487) (lf 1022431475763118118) (lf 122609573945487) (lf 122609573945487)) (node (lf 811059) (lf 882795697656070180) (lf 811059) (lf 811059))) (node (node (lf 1252047976952643590) (lf 117653516058631) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 35737953542169) (lf 1116994970222854202) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038389123694614) (lf 1022439175968505948) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 140753058922600) (lf 3211529) (lf 3211529))) (node (node (lf 14966841495) (lf 837765192095219740) (lf 14966841495) (lf 14966841495)) (node (lf 1441187619047669808) (lf 1144026463994642508) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 990879888481943566) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440955) (lf 1153040263674527792) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335879) (lf 3473779) (lf 335879) (lf 335879)) (node (lf 11745452171) (lf 837764095133827116) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 1022408384944848918) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986468854513834) (lf 1153018271696814102) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 13892968591) (lf 95666437521454) (lf 13892968591) (lf 13892968591)) (node (lf 4362477613) (lf 1144009971320225838) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 1044959919931719728) (lf 5436465229) (lf 5436465229)) (node (lf 2039929) (lf 999895885037682736) (lf 2039929) (lf 2039929))) (node (node (lf 14563877015) (lf 1026932874152804428) (lf 14563877015) (lf 14563877015)) (node (lf 11584825526706189451290) (lf 9371909862027747311674) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526963769417) (lf 846764700271607820) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 8117414159328276348964) (lf 3178773) (lf 3178773))) (node (node (lf 55528894275619) (lf 125351036878876) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940559313576148996) (lf 9150621001731984375886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280612) (lf 8117414147233648443406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 8191291218610912624696) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3473791) (lf 1253521) (lf 1253521)) (node (lf 103915728511147) (lf 7896134299634698403884) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849541) (lf 140752723329050) (lf 121509793849541) (lf 121509793849541)) (node (lf 1040495) (lf 1153043560464629782) (lf 1040495) (lf 1040495))) (node (node (lf 11879587985) (lf 102263507337268) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 136347495432244) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 999902478013808700) (lf 1728595) (lf 1728595)) (node (lf 17248788669) (lf 1044938478381236284) (lf 17248788669) (lf 17248788669))) (node (node (lf 12550627475) (lf 1117010364258517078) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 963883575726948416) (lf 35738222026781) (lf 35738222026781)) (node (lf 1558297154291384346) (lf 7231916387398939181068) (lf 1558297154291384346) (lf 1558297154291384346)) (node (lf 3522845) (lf 7969822198936891752496) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 6442975260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 1144050653250650208) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999238) (lf 792721505279934484) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3473751) (lf 8560289152679581302844) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 1153043563685855302) (lf 1138823)) (node (lf 7046832169) (lf 1035945568885194780) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 1022435872064864268) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899593) (lf 7674674278363839266836) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624369291) (lf 113258623778844) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 1144009971319865390) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104534087) (lf 1022420480512458788) (lf 52232104534087) (lf 52232104534087)) (node (lf 1657385143260479536) (lf 8191210137324945391642) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 29139004465171) (lf 963872583899070522) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416508055) (lf 139646433230900) (lf 12416508055) (lf 12416508055)) (node (lf 118761350267028) (lf 990906273875329104) (lf 118761350267028) (lf 118761350267028)) (node (lf 17249067257) (lf 999913477223727184) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966595735) (lf 94561490010140) (lf 14966595735) (lf 14966595735)) (node (lf 17114325179) (lf 7896134317226884448332) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 8191291194421656813580) (lf 8523604047) (lf 8523604047)) (node (lf 3211569) (lf 7969876242132420296752) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3539307) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 783720899605282860) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1044959917650018318) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 8191345242015231868948) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 139647037456412) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 918829987938271278) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 846773493613166640) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859763) (lf 140748495519780) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 6442975239) (lf 14429642899) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 918836585008037946) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 119311441649815) (lf 140752723886174) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 7231916400593078714404) (lf 3326217) (lf 3326217))) (node (node (lf 999903581619568790) (lf 963865983540641820) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5033730115) (lf 9150621000632472748108) (lf 5033730115) (lf 5033730115)) (node (lf 827491) (lf 1153011674090078222) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 1153043562209460272) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598033) (lf 3408249) (lf 598033) (lf 598033)) (node (lf 26941055131661) (lf 918828887084367916) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1022425977131155478) (lf 44535388872717) (lf 44535388872717)) (node (lf 892973) (lf 7674692293861860409366) (lf 892973) (lf 892973))) (node (node (lf 3288473615) (lf 837765192095219719) (lf 3288473615) (lf 3288473615)) (node (lf 91880723694654925561987088) (lf 927843783054671924) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436448841) (lf 1022420481854636088) (lf 5436448841) (lf 5436448841)) (node (lf 13872496543863466033208) (lf 855785095008075832) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 1144026464598868044) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 1144016568389992506) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 990879888347725836) (lf 14564384969) (lf 14564384969)) (node (lf 3293461) (lf 6789194543922755797030) (lf 3293461) (lf 3293461))) (node (node (lf 88255274378863047984037892) (lf 102258876825628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 1117010363385905238) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040484) (lf 1153029266276384782) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375437) (lf 8560289150480558047288) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646745) (lf 94566925828124) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 963864884700430380) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 124806919094328) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 846764701211131930) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 117656670355508) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 112156629106740) (lf 12550824083) (lf 12550824083)) (node (lf 1761491) (lf 1022438074443595838) (lf 1761491) (lf 1761491)) (node (lf 17181671612) (lf 990896382364319806) (lf 17181671612) (lf 17181671612))) (node (node (lf 33537051025429) (lf 126452763508832) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977645) (lf 1117005965339246656) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810525) (lf 8560081960708442816524) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 1153022671488221232) (lf 3162407) (lf 3162407))) (node (node (lf 11745435815) (lf 139646432968732) (lf 11745435815) (lf 11745435815)) (node (lf 127007486189767) (lf 9372063008604333998182) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 882793497827508244) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 1153035866567475262) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p39335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47562b08546a3a7212c412474b808a21a43a580c2a3a319f42f4473990b61ce403251a580ca46940ee51cfa1a20cb28e6c1550105472e159820aa39314ec29f81c2a38f1fec3b1c8690ec547164178808a35f057c8d7485390da214c35d51c3893614ac4b0475990d61d628e0c7430e6d46fe0808132a37b46f42c785910b262f2a8ded1bd17a6166c5f051bd8b3a167c5e151bb972616745c151b9809e014419851b78d92215643188550d751e9643687a48ffb216c3fe51b590d21d2a875c6d50a6243ac2f4474390d61d0a8d9c1b7065946c60b091af81ee020a8d6c157065946ae0278051065946a621b86e8a34f03e404151a58ef21cda8d1c15f234303e40e3473b80ca1cec3ff519f81ee46760af81c6a337013416651999322264c041519781de020a8cad0430761464e0b18082a32315842a4480b8da6167427c8577101620743dd887906aa18e438750e38d0a1b4c871518f86aa1ef42be518d87960f1428d518b85fe0bf488b51218d2244823dec7bd0f9620328c4c6890e31420e1c7908306a5461e2c9838f0e191fd643187f48fdb20743f648378cee16743698836a30b03ec041509582de161484a51838f961ef2417c84b105d460616882aaa2ff1c248bec6b306a145ee34f82cf058945e63219177874a1c728bac4f90b1e15d28b9c0fb09ea45c604082ee8fcf21c43f350ed8b8243b28b7c6d10cfa1c1a8b6c3ef0bd145ae300869ea2d3161c33280a52109459e312916584620d1a8b1c4490915458621a80828edf21a43b7515f8e7601928aec22f0c551ebe40887ae8a6713e4299515b8272020a399c7330f15456633b8706907720ec320515789ae1a8a8aac2f721e9454e12a8656a2a3445c32b514f873a4536348871ca297035c266514987ce122a895d12b0fe9451e27f8548a28b1b0428e514386660ee28a0c871100544fe40a85b8a27b101c81e481b8d061c32396c72d0fcd1cbe397881aa277096c0bc910b872e442a89cc8030e6644de40985b8a26b0bdc1cb8368a267193c898504d87224132175c5010a0600ca173c2eb00f20b9a898c3990e3944be0a08330a25b05042a6512b90c621d2894c451089e00ca893c6d10cfa1c22892c2330c5117b62e085eca247172434584070bf944861ce8718a23f0e8c38c511d8b9217341054837a0961c1a3f2c733106e19023c9c7e5103a1e4a88dc72f101544662788574900b21b440250e5849e0bdc8725117889a112c01944f189e220121e6c09f079a04640195115870e19bc146511385660bb2888c6010bd5443e8798874a21b172c2e68032a2170bdc1b751098da6168438347e390961f8a883c65f09ae1104052846aa20b21bc421510389fe152a877c65f21de1a7c880c79710e2210a87fc6770e1143f616b86a2a1f7171c33385dea1f3035c12a839b059143de12a82c8a1eb0504195479d8d82153a398c7310f3943ce431882ca1e3091415350ef84760b4c153483990721902876c3ef0bd943ae417884b0fed43a626986a2a1cf1904404884b107543961cb8366a1c709141c9816f20f741ec38750e182de41f286fc6330c7e1a8c14d84a68fbf15d4235880310e21f7a86ec163068d1e6e425879aa1b70eb419d50d9807a043c09650d7867e01943d6873b90821cea86ac2fb0d86045419550d3878a102a2f8c0510be20adc10550d18082088c0e581eca19f03dc0e340b5807a0a0c05a410f821e043436150cd807e0bec0964f29a19a3ca42128f1aa19b109c2118f20a19700fc0ad8082a19317242fa8656a18f072c0f550c580a60f242248408a1870144125824d041543062e385cb07d13c4e112822305193c1e7838417082a3c22783cf13083a3c1a85fd0bf1e2e105478750bf8836108478350bd89760f2420450b9a17242ec207840d095e0f1424550bb885210ac24550b9897640ea85bc24f0cad42d634590b38892195a854c24b215142c60288227010542be085815b025942b62a086c2a15710ac25784f2a1531a3416350a780a610bc04150a59e6e1a6c79150a385060bba850c5c90d85427e1439096a13b042c096509ba12e02dc338828ca13310e4371862aa12f00f405a477990d61de23ebc8690fad42561ab86b90af5424e1278293051a0db404880f3016d424633386fca11f10e4041483d8fca1904397883ca11b1a4c268508b8aca151a844c8710f651cb6438881289e31cb443944ed89da01ec278508782820712842c4d5088211aa841c6b30e11420620080329fc73f8c6c4845f1fc941fe26a85b8a0fb0e4c34282450e1a41ee82f8354a0af16fc364866320ad41e62b0907789fe41d60a08548a0e706fc15c81bc8bbb171c2ee50718ece216c3a74f5783b63d5a837c683088a1c1c3588574a0db1c1c835c6370ae941a643d83b50f931cc43e4506785ee1b0a832c86f1025418e2e383e70bc5418617b8366a0bf21cc3dac86d0f6941761798350a0b70bdc82cc25506cd415e0ed85d8a0ab13542da50538aa216ea828c4350c55413e3a588690fdd413638588730e5a20142218665209a1ad42ba504d8d0a08ec384904b8c8221cc41cc86d107141262a986cf208f1b1c19c86dea08b0b44342839107621c24821c7c110df21c44375041870640fe0528190a07b172434682090bf940ee1e48410a073165422083ef0949189603b807d05dd188e31180810c49) (ReplayFast.packedGroup 6 0x4aee2ff85f8a5731ce43a752b78f7a15e295ac65505214ace078848ea56317fc2ef52af8c861c62956c4ff0a394aae1ee851aa5531cbc43352a780ee13d2952c66b0bc54a8e1798356a5430dd411f8354a53f1a4c32b529d90461eda94dc24f06cd4a661b7929784b24a5612d82eaa527024c84b52918c32490a947c6890e2d4a362a985b6a5170bc4850506d90de41b2944c6670c321bec37485130bb94a1e2ff83eb0bed4a1688d8576a5071a342fb5281839e07a293fc0ef059149f61e28408a4d349a42fb527b8d1210b421d85f6a4f31a242fe85f7045218b293bc4ff0a3549d67918f19093636ea939c3d30f7e0192938c6670df549be216842f0dd149b643086db24d71fcc42e5269904617fc36d52679e563c642958e50a4cb095416652638cce1772930c5690dd9497e017840aa4bb08d4313525b8d8a180c36e5259846a18aa92bc823100d495629892538fea201a928c15b0259426e0ed909aa49f043c096524d8e4a1d32925c13324931d8c39551498cd24522923c66d0df549162c0844322e9482e2c0920aa48719a41f385dc90a3135442852418fd6202291fc66d0df948be336858b0df5489629d856ca417110c2ba51d1845607c28e5c2330c4d47062228574a37f110c2bc51af81d6020a8b6c5530db543be119862aa1d71a3c38b47e98fd2437e3fa8530a1b708ec41d44c98c9a132286cc3c5081942e641c882aa1471c8c395509b8d92482a84ac035238141be34390dea073171c91248718b8243aa436c443212921ae16990ee90d3056486c4863807a426a430c6d522d9216e10e90da90b3014c85c48578b3e41ba428c67f2071212e2e0922e9093011c8df48418b82474241fc051239520a611891ae904303cc85145d58b7e1752091c037024517a62e085e883bf00e40ef41e1807207820eec03903b90f6601d83d887ab00ec1ea43d380760f4a1ebc03b07ad02ae01a80aa814f00d405340a9806a02a2056c035015904ce0238132826f011c09b4135808e04d2098c0470261049e01b81268183011406040c5808a0312061c0450185032602280c8818f011406341f7809207da0fcc04903f107d602481f483fb01240fe4129806e04a21edc03b07b5078e01c81e283f701240fd4125806e04921f9c04b07e50fd602583f487e3012c1f843f980960fe21fbc04b07ed17ae2e085ea8f1b21b43c647e190da1f8240ec86d10411cf6438873c8fe721c441447db90e21fca393c8410e4d1e1642087848ef721043bd474790821d1a3a8c8410ea11f4642087da8f97216c3e8478390b61e0a3b3c85b0ecd1d6e42d875a8f2b1f2c3ca47778f961dda3fcc81d0ff11dd640e87749077212c41d483590962122411c86310c11e9e43187a68fab218c41147bf8f7e1f52408c7bf106920063df88008fe31efc3f847dd8f7e1f723c3c8110f0d1df6408877c8e4b21ac39247cf90d61f3a391c8690e451dfe434877e8d77216435d473f90ae1aea39ec8510d75190641f864080cb1cfc03247378e7a019239ac73700c91cae39a8064802b1cac00a47278e4e0052394c72900291c963928014a0f70e4c342816f048a41ea888c6750b8244422ebc5bf0bad17662df85d8a45b014c91645f1844a17c205ac0f30169434e02990d2a22b093c88a50f98d2643e2884c683221142f602990bca18f088c86350af807e42ba84ec03f2139426611a9098a47b024484f420b80a2082a206c0530819104602984108817014c205440980a61022207c053081d40ee029903a83d701040f540bb807a02ea05bc03d016d074e2e681d2879f172c1e7412d807e04b206cc04d01b117f62e485fc817300f405c40bd807a02f22efc5c70bbd17862e385e08bf717242fd45f98b9217e22fbc5c90bed07a602081e883e301040f841ed808207b20f7c04103dd0fa602183e88bc7171c2f152158082485288ec0512239430602190c09ae3099c1318d708e471c8c00a523b8136195a91cc40d0b960f2c36152378d86046c91952358a0a141c01952338ca61944050910ca36746cc1945231805e009c229522f8cfa17aa916c3c9081548ae33181db04d948a617b8397225d4886910922780a61532912c5cd0ca607b41475217888213542534f6b9bba0a7c7b551ad868a485a378c345235a1bc2911c5610dd948862a685490796102a90fc4ff0a3d487622880d30141486e0b081c68acf159c2a552198a1e1b0a90bc34301054856035802303d9484e6ac8dfd03163bfa908c5690dd1483e1a2813906554836437881e8f67052c86b47338e661eca905c5bf103e1e8c2eb830f0bfe0ccc3754df1a3de37c23d4c7a90f23212c3c8520982fa31aa903c3ef1a2d481673d8df702fa354a901d04307654176122905ca40338240be8d64a3ff09dc32b51fd80e247ee03781c6a3f338246b2817d1d1147de1848ebea3eb13e42ce85768fd7212c3f551f38b3a1c1a8f8c7c3076947be6ab817d1cfd47b624989328a7314e436151e783b6479a8f5c2f3061d47a61878825904a212c3d451e78d9216fc33182d104760dfc2eb826d0f1f208c431878ea3cb1b0428f51e38f361ee23cbc8710f2d47862e98d409977083c65d51c180ca470405651df80de01cc17251dd8c9e0a3a8edd0890f81476601f80430a3e14842a8857f0b69200e4018871102616d2416c82d10c61fa28ebc2f70651)) (q (ReplayFast.packedGroup 6 0x1974a07540da7a2270c380857f0d521f8c41a940d03aa504434e86a70c7218dc3398679059e26f42c589bb08d6028c148824f136e0bcc1b991eb0f4642241a8838b282716a438e5411a8222702a06c9c10bc65034a08c4e1281f162c4dd540d87a220d43f1857f0d3a1a9c31b82cf08ca0a5424289baa7a31c042bf89c10d52183c32d858b137613849ef91d3106a175c34e81d50c6e4f429efc9c10d524f7a9e8c7e3106a11ac35380a327a1502e384863906a1502636e94079046211aa02c63f0c62500e16b826ca3d70ce48f554018cbe0b5c34f53ff83aa076c2ef89c2a7fb1f943c553fb86720bcc429885f0db94fe611781f0a7ef494437646a98d5227029fac677071e4d0a9f3c6190ddd4a261f791090b4221dc355c7eb09491aa635489c90d56190c336866f0cce26ec4ce89c30d8a13844e3871f0e2e26e417382d71f6216a427646ab8d5227249f389c70e3e1bec2bf89b50d92270c944922f0b8e27144dd86ab137a4fce2d490ea8d57110c35584d50cfe1644905880922821fac4098851094a16d44df83eb0aa213fc911935b0a951ab68ed83b08d531ab435486ab0b26482c88d887922b14fc62bf844308c94fbe33b865d09c21a729d9c23f06a11ab635688730d5219dc9d946ad9376201435653ed85ae26e29f5c5ff27c70b3c34f46ad8f6a164c35593e30d5a4f9c4e346ad8cda1c041b8922f0b261ab4354888711164fac4dc89b7071e19dc385835110ee18cc11f8835133a26d436489c30b8e490c1f385ff0dc2178c34e852303ca0a1c269810f222e12429f5c5930d521aac4dc86770e0e21dc4398835100a4f8c90589bb0cda1c041c3899d136a197c16b86c90d3e270c9f4c5ff24854f8e2bf93e2a7cf1b1c4da53e5888620da9f1c5750b16110c4dd53df90ca4f8c4df86cf0aa64f7c36f53e38b4e4f7c9f286dd0c0e4f8a9f2c5a70d9a4f8e4e293e1874a4e829efc33913694f7633b93db8d964ece2c98706a52b1b049d9929506d9207640e8844a66f4cdc43a53d98c1e175c9e986dca7af13fc2b653d58c1e17529e9c81d10bd4f461678294a79f1e5442753cd8cd2122c24985dd01ea188430f8082a79718042ea5065a0ca1c1a9e4d1050e0d4f1e39785b6a78b0f9c29053c3a20a1a729e0c4ed09ea03bc26853bf830a4d329dec30903b94bf62068409218a4bf208ac6e7063e17e2089c11502261b0a9c1c4490d264e0a3aac7dd0ea94eee129820527731a3416253b7a7521caa9dac101024d1256321864d091d123624a864709191226244847b0cad4ece17e825906d94ec6091833b0f5e1d7a9d7c77d0fa54eb6160938283ef179c0fb53ab8cd6177a9d4c76302614e9e324865509214e960af80eb22c14e8e21c84f4899f1f743b644c98992133a9d0c6890e394e7e88f82eca73b18ac9cdc07d0ad94e6607d84f4a72f01dc2b65395890213d29c9c0f509e54bc603e92f0a72304c400881f4a71f447c173538d832e1c6a9c5c16127024e2603d81c6a70f190c3268490a70b16c47d853838ce24b229c0c1610ad92fa63008be8a6ff01fc0e3537d8b1e1644561537b8f820eca81bc69b206d4de6040807909e51d2e045874aa6ef3cd479185af1e614dd607b82ed00fa071a9b9c3a50e354dc6078921aa6df03ec279808105d91e760a0879d225d4db634682090bf14dae1dc869f26d320d43e3448388ea120c32b53678a161b0a08bc11701220d7c0bd5365822e1b0a9b1c10102494d8609292ff10914d7e0e781eca6bb176c316535b86321b0a9acc3250d854d5e97a8124a6ab040c0be8124a6a7167c56b5351812202da9a7c77d0ebd4d3604380c301521d363a1874ca69701dc277534985f600ca994d3290e9d45fe437908922fd4d1e3e187c10f6a21bc8bf53458d7e0cb29a1d34110761ee443b917ea6831abc35b933f8e12417c1a85081a46a4c7c2a3813d21014cf611581eca67744a497e5339845a07aa8b0c04322c1004e8af80650ed21f74099801307e14cde41186dca66b1b3c2a9858f0a614cce39e885ca663037c768532f82b60d1a996c08b01854cae0708db09f3f108c20e8f9ea6531d9c0984e0d806e00ec01c8e0ca64f140c3615325839207e2991c58b09214c86070877d0e6d4c7e91a8548a63b1b44893910f10814c6e3608548a633091415550d98852436298bc82310e94c560e481dca62709fc0f5531198a20c2c656530f86ea0df44e64a5394a60dcc1bc837b1345294e98789a10702294a987c38506fe277a986cbe70b262f6a985c70d261341942dc530787d614da982c24f06d54c0e17b92eea35f46bc164530181e202f297fc7590ec94bf63458656a5f703a405e52f985ee0caa97bd2dd0dee4bda96ec2f707324b7496f52f785ee0e641b452f58e8e1d72979c2f306e60d4a978c07705d94bbe1ca825506dd4bb68e3855a8ee745043b952eb85a23b6a974c6cb0e154b9e40c85b8a5cb19bc1c386fca5c70824198506b8d6241aa970c20d0c0a189c64952df87321c6296ec64f06dd4b6e33786fca5b31a2c20385f6a5af10ec31652d583b61b242eb52d38d0a1c32968d2af0df9447e348911ea59f0be410552cd84960a42965c24b05914b261258656a58f111434384a8a58b0d7c36152c39e0a0d6c744512ba25614ca960c63b0ae94afe0478032901705bc40550db8d0e436a95ec25b06d5) (q (ReplayFast.packedGroup 6 0x189a845c38b2115319e68b8d2f0a56319a845c5c716b217245ad86bd0c02350469f931d0dce49741f58d332116149c5a74923870e19bc49192ed288f504c64a52ed8d7e171c2e486eb24c20ca41148626a40f0e1c598920725da340aa09cc7523394bb6a098877105e192c32986bf07222a9c9768331287f06d416654138b1a17248b78b5aa5db17245ad86d10b8e2d640f99110a40f069464a4c73931e0e1c3258c73240e2d7a639c98f0c9631cc51592078e3e370a639c16f18e5370e1d2871898e7263c3258c730e3e1c6438b81b118ed31ce4c7866f1b8631cc37d514d8d7a14726f3c10b01224432639cc731bce17245fa85c717e2180435e8c930dc2420c84e851ca107171c2e4807f00fa189a6f3c9870d7a377663a921b038e056428e4c7580f203dc078903898e717245fa85c717e2180435e8c7318ea31ac2c286e1176e146c28e83e302b2189c6eac079038d370e37b8c770dee2e4c4c78dbf032e0654681864b0d7e0e3456b920f219e4b2a6dfc6f719293406406918306a5266e22285788b431684903498f8b92171c3118bf317de18041c38b5d172228a458e837102de31d44cd8bdf131e169c0d88bf7071e34024c7c5c917e6171c5f786010c4631d433a86bd1b7e43cc4c78d010352153c1f585e90da20e945fb4dbf8b922fcc33a864b0f6e21d48418dbe93370bcc2e38bef0d9217245f9864b0b7a13e436a899b10aa16342ce87b71b7f2fdc979838b0e39266e2e48bf30daa13e430086750cb616fc33788550e7e211c8e985d703aa28a46df838716ba05bc4cd4dbf8ca619bc9f1828c9337201c3db857d0aee18fc2bf835706e21c024c7c38b071a0e3c56a914d17ed242607d84f291e71a3ca0947b18cee1b2c384473b8b3a164c5a74543868e1b5c976813280ab011c02a8dae822b1cec2ac40598c86192416440578fa21ffa02ac04b009237846e185430be617d402a86e9022a1baa02acc410092370c0258de10a8617cc48480551bce0c9410093670bba1784335943c80ab24242e780491b860c7c6ea804b1bc2150c2f98deb0bca015402c80570db2185c40887b1064e0cfc6ee918911e524260248dc3063e3754620804b1bc2150c08985f31bd643446df898f1bce1b64484943f061204b46d6498f8092370c8688dbf1882012c6f085430be637ac19286c326ce14346ef899b1b59150e0248dc3009637840278c41064a0c7c2a1804b1bc243646ea80491b8648e4040842d085e49846f3898f288b4344a1e94438cd617724c7cdeb1bbe36fc2f0898ea8830424096498f8db2174c4c7499b8612174c48248f38092370c0258de10be608246f586d913360e4447945438a861b0aa1fc15102aa36b41848dd4a87b072c0f4543b81e6425a99ac4f9266950e617e825906cd50de0ac812ca86b178c11785dc9577138426d8abaa86719a41ef85e2a863057484e53d58d8a4f526c7cd8f1eb209947c4542d81e603ec24752b381f24acaa15c0f10921419683285b6a84b013c02681c4a83303dc90d53ed89f215f29e8c5610dd14c8e11681f0a517147c242851c9f6b15f488d887922112676143848c90c3170443046df9f6a267436f941913921a3c4de859b26453ed64ce858d251526764e086df09ee50644e48fb5138e4f444de867909b61c7c4dc92e5133a0b9c32f82d71f621a8c27688450cda201437d857f23814f46a0c90b313914c8e27f89bea1671a3c2d491309f6b270436f84f7283227243549323137e1b3c2a993d127da26f485985b7102e1fd44118fb50a6142ce35e8887111616044dd92970cda42ca9f6c9b90dbe13dc354867909b64fb42c089bb285619b4a0f86db070e21944ce883528014fb640191c0a7a31b3c354868f0d1226f493689c4a64713fc36f528ba83244c44e44fb58db60fac2ff86070bee271236fd42d137e13e4a0c89c90d5227044dc86df284a4b944ce82e705ae336c66c86c305e2214c39e89b5108a1e2c1bf8f8d06b24c8c33987188dbf50644e489b9285a26fc4e084f90d521c7c4e386cf0aa63ed44da83390dbe219442f8791106a4c8c31a867510a64a2c4e24fb5a832272438f89c727a250644e489b9133a0b5c17389c1285a26fc4e385530b1e50c49f689bd0b524e2c7da53ed89b64fb42dd54319372267416b82e71d960dfc4da542da83227242d3942ca7a319bc9e8542f8e5e16e2a16d41913920e6438e864b20cd509636a9425138950ae2ff860f28554fb632f84db0cf2206441a93ed0d4550ae92189c2a8533b4477d83ad1dc149b633c85c10c0e49b28f9c6d323e55066a0c89c0a84f110425254258b92419aa11c4d30bfe1a72a10c60f0db55066a1086d1138a1b4ca0c89bea84326e433b85930e0e21dc41a87910fc64c8ca1089bb09c2197435182cf05ae2674337824f05221c04051857f088611aaa10c6770b261c1c43b8791106a4c8c9ffc66d283d4c8e1b88387133a26d416b865f28021a8c2ff84d309b613844de89bb0cda11249ff827301464c8aa0fc58b0e015076048836aa837136c22284a4a8331724a0bc4ff20cd42d62e490b4a82b460c43d8708a823082c194540f8c02503633a9400a7e3169489653df81c60b7c05387430f3d4f76421886f27b94f4636b89b90e4226d438089c127a2270ca0685ff0bba0f442c589bb09c219749f887e327bd503638093df281a) (ReplayFast.packedGroup 6 0x2dc2a2ec6bf02c60d1c2b682270a7a0cc4581c7150e412c062e385c91606180c580545b9916323c36b86510b8e173403f8081087610cc1a381ed1926122c6438c7f18f2174c22e8b6f06722c02851cc950dee323c8518c8ca8b3171c2e6822f03d9515e117828ea8ab163c27c8576a07301bc03c80f501f640e2a29c5c90b9614ec20654518e86029aa09c88d1122020a930c8871116020a908c47d1bbb10c41f44107820e1bdc3378ddd192946ae35f91aaa14716cc6454de7807e379a6eed1fb1a7347f463a8921838e01f40a9816b8d7e17242e6832b065a0e8410541078cde041c35e816b124247f46ee4c738d7e0e9419549219242059c4c7c5c70b9224ee5178601146524862e485c70f3f188c64945a1886e4e5c279416b8d7a05ac021803f0a4105ae33781071152323c33783870df61c7c0b588a906e21af42e385c90f3e31cc645898f0a3610c42b285a11926472c49045a1991a16b42ff85a10dde0ccc49d498f98e6322c2e485cb0dca1b842b4856118fe324c2068c890096106c4c78c7d05ba160c69c423783fe08da69cc221124a0cdc69c82870aca03d463c8c8709ea00e42e9845500ca1efc1ed4d3984ba302481c909500f2115427a498f8ca20a0c4c793990a2e124a639c5c90b96097427084e709ca16cc64686e50dc215a42b08c7f19261034110869b191231f40258283272a302449283372129263e141827d272a24fe84589249277171c2e4867712760e3c4f5860113d124ee901870c924b171c2e489d90c02275a3cfc5c70b92160c51a89dd146219d436486010cb61af464986e1191a146c2d983d10d3a20742ea45a18d7a1bbc64685b31916146c28e90af0aca31ac0c28c088acb10c40ebc0f508fe13d20b5c8a902d6059c4ff416b9152171c2e4816b13f627e4300865b191e19f464986e1191a16cc2d681d6878321cc3da835283af4f0c8b7416b9152059e2c18c8e820f0e1c1b885c70b9219bc12e898f18e6159437b85a1020e27dc5c68b8f1662180445489250506324c57889f70d7a171c2e486e102ce484431341678b922e3c2e38b8d127e24ec32586530b7a0834114816707160e4c1628ab482cf180432d867d0da21b24179912710ee21d443991d3106a21543da85d50bae1a7434f83c120ba0d4c0eb80e705be05ac0b387250f3d22a68fd90a28b43171c2e4807500e600f43138d38820f16841b892611152428c0835211886a146a083c925020d428e63a90a2924b323c6498c09210606140c58c6b213a310a490c653051e40e403c807d045e071c64948a98b4249841b88283020e504c63e8c7f075a48446499083124222a4635909d1249504e07890a3a826071c84186ee924b1af464986e10a39248632586bf07160e3c1c883ad154e31f496588ad83360caa454c5c902de2d6c5718921124a19f498e91270d920cdc19a865b02d205b443b91d3106a17542eb869d0d3e10741de81d701ce428a083c5bd0b8e17245138a2513aa22a445689e70da219f417986c9071e196c384887710ea21cc43d91d3106a21543da87c90baa175c34e869f07824bcc1a883b3083a085c0eb80e7020e092419b90a2a4c317242ff92610dde0e3c90885d128264e54143828318f231f42e98c870866430423f94478d36322aa09cc7524354e566478c09030a062c6359431188517463008a268b430dc437185a123f6324c930838f0ba134e632885c70b92010c4bf897d092618044a98d39184a118c68751fba826057c8fd52618b8e17245ad860116b1174619985c9191e30241d987c30f821ed4437912716b62c6c513818525e5168619983710b9200f414394130b42324c9088c8f18f20ecc2e887c50f861f043d387b510de449c5ad8b1b144e0bcc9798181062148462e385c916b22c645128bed1247449c43987b502de4bca2d0c5c70b920e3c5ad8b590c02324a2b2c565124619bc2e385c90b421bac93092110c4d16862d09446a4df03d49ca52118dd6159435f920784520ca28d4c1630106260611892108b4301bc03881c70b411bc686882c48b4324f41c78c848acb0e8493791a90b4215942c6892306e2192c32885c90b9619bc90381b90b4a0d0c378840d2072132c07d8981235949be8d485a10aca19bc37d864b0ca217242e5803d0742481c0dc85a5081a132c07a8481016e007c8d65211845a0a3a8d4c5c90b42172c20585650e061af40db91a90a9616aa378c97f11561bc447552078aca06dc35f85c90b9a481c105832ca353159438185610b5526064c088af11da1bc6368907a8b434844930831d235249bc2b2864b0ca21af4373854b0b4206e426545a18e0616aa2b2c64b0ca216843789261063a159493791a9098e51428d4c4392351159635e85650a915146a278d3ea8931dfc39545a18c96194435e85c9009e013402989810a9e13444b885a112c91bc62e385cd28921bc4a26c22d03d91bc637894490cde194c147803d288d1bc6a24838b12460e1c1b8864b0ca21af435f85c90b9a172c1678231107e0c74a2586f10742433ca2680fb01da1334205854f1922513e38191bca89b17248d68017003225fc48088eb0cfa41743dc879b263202fc0bd81bca897171c2e4925ca893171c2e486eb0c4e481ea2486eca11731fc63c83091885248e1c392071246422c37592610dda4bb4a24c07924363252976c5c70b92)))) (q (q (ReplayFast.packedGroup 6 0x429c63f8413087232341768c89060a0864645814f00960d041d48c85107e0ae463d8c2f26424c521a0c34115e21eb4273915ea88f511ca2c8c92a88f527413f8c7d020e19bc38085c70b9a07b4040926f288d527e2408c8aa93b041c3378653267a0a42a4dc6bd07a2147aa4cc3070296048aa45c145290f040409854778d7e0cc48dc945d827648caa0fc6bf0342066c1984b958c0e2e525dfc601177d2c8e2e385c91642181c59151fda90e343c20e8d269977522c65d8caca24b0c2c98a4f13a2be1d740924b27808200f41494b01804e507c05b443d8b8e17245938f13224a10f4337810716021c047898653267a0a4c079921b1926162c8fe533d8b8e4cf2789c5c70cde041c3808b010a2a10f432985cd05220a34a2c81ed00f201f4a0f9351038e31fc6418c9318d6310c0bf830728ed2c9e2e585c70cde041c3808b01164e10f432985cd0102526478981ed05193c4e21b843b010201ec2e385cd19c6324c8fe93130a2a3c4a8fecc8318fe194c1498c7926a214541828c6b188605fca3b4ce380fe4e22593c43321812c0621e866f020e1c042e385c90b9a172c67191fd21820204580883f0b96171c8608429086a020403f807b0b92173428c81c718fe32346498c7b191207b462586d90bce2c9a580c5cb0b8e19bc083870119c64304040807f00f610f432985cd03da0a4c580945ca93319bc083941ea8bb071c63f50c18b160fa2580c6bf0ca6041c1b3866f0e0210f467191fd04fe03cc242851926a2430403f81c7190632141d48b00a3fb194c2e385cd05220a3424290c1010207b25f4c6bf06512f962e385c917d22f92671c43d0cde041c37e86bd0a3e194c671945d29220a42671c5c90b8e188c63f8c83191a324c36c8ce318fa0ebc8fe4ce38b92171c3118c93190e31fc64686d919c64cf62e6933ca92f03dca4ac159038d5176325865318ea4dd40e3872105c20e9c0a9945d0e3a068c16654938c022c9a625d49318960c146225493860e0c2464f4ce3990631fc2e38c79060a338aa48c159291f03c40e34b5198fe320c1838c42887b171c2e486230cde194c0838b510879523624080b6a8ef171c2e4947713b5522e10d8215192d521e21284211a0d46960e491a49e27171c2e48c83192630246218c8b190e062422f8a0b1412180c5034b5182be071c07b80f1052110f633781070e02162c2e3866f020e1c04329947505263c4c14682310dfa521c28c80f305da00f432586bf2126519c9a880b72196023c28a8721087a0e8c276871d059a168c18f8c831926322463c8c53190e32346358c850a56174c1a68b50a90f171c2e59479068e058ca43848507d152262b2926f086e147aa33c01f00ce02da789c66f020e194c789947505193c4e33781070e02519c789815b22c9519e02986530b92172c215840d24de0a4c1488041045a03ec8d494670105521e35e851ea8bf023c06c4f138d7a17242e58f13081610b4214851e9e27521c6498c8b28be194c083866f1e2617342e4820b0dfa192c32882b5099a16a4390548780a619bc08386fd290a1c8411886bf1906324c621898f031205fc6048c6b007a03cc04882ed221a04441d18330a90b324ca2f8c8aa8a710b4a2954818c965202a41cc8d192216c46455481a2ee1c82a3fc769026551f64c78d40a8f701e403b8346a8f301fc0408346931f171c2e4898e98eb01bc63a5463832e064c19554418266471c2ac51fd972e47ee3008b9a931f263c69cc6070c1e28b2671c5d3164526060a89440820f19bc08391fb130234e4a328c92930347ec4c081070d7a19bc2ff947918fe47f463a921b038e338c0ac9462a8f3171c2e494790c062c6419c8b8ca8f32c6c19c8b8ea3f7260408386d70b8e172433791fb28f2324c5f6866f23f6041c36b94790c0e324aa3cc5c70b9208d4314807f068d51d62e385cd289951be30385c70b922fb63078beca8d742243d154658dae516a997c6bd0a35260608386d70b8e172431189809603422c63589cd02de2b6a4c0cb01130210dca3281070dae194c337825d265e324ca378163068e089c118822d041a31ec63e8c79051e0724a3a87810ef2077c2e9946b190d51d62e485cb03f207d42f3829f191230bc259840aa8df323ca3782870b06171c2e4947528ef276430189d6a8eb31e463f85c721160ce428b89f928e7174c643546f98fe17249ca89250c0e0ce44fd546da1a24d12997cb01130210dc337903928e1260658081071302020421c843128dd2606a32866f160240e408386d70d7a516ca368c930db24cbc4c0851b28e3162c27a49818ca619bc860847f130231fa997cc930db21b5c35e946f2182162c28e932f18fd51be36b86bd0a36147c37b932f19c551b6a328c8ca8d711fc8605469804e04b2a33c155214551963378b012072041c36b86bd0b8e17248fd921b038e01fc03e81590c52338ca31c6f70a39428e35e85c90b96152c2a484af08152c0608386d70b8e17243378b0123f647f463a921b038e01fc03e81590c52453437b8ce39a8234cc36c8ce29603325485181070cde1bdc5805461819e1332a2ec6bf0b92173410583a30655516e2e385c90c452c0636b85c70b92323c64585af1922188ca2d8c8b0dae1944649945d18fe2c0486084910506517e34d8c7c9603322c64786510b8e17242458c8708ba2c0419c8b6f0c06) (q (ReplayFast.packedGroup 6 0x934454541d814a0e146b440938176024ca0e53b385e60de49d9541586ee505299dc5c9267500060238000a103169484055458466551219dc21906755436214950ca97f1054a5f5509828e5422849c21521254ec60a593b0a4db1b54936523980a648e23efc4430fbd1ab61b986acaa97109caa5549d86ea52720fdc21503f553b688e94eca9f30384a7c433f83120cfaa57c08b295d4efe06e93bea5131a0c944539d88764e729a0c635268121ae33d886a8abb109c2ae55438296550a8d3c04f234d4c860a59320a9630384a58535d82924d72892c20f22492bce0768af2a69b03749a653a5846a4e920fbc21503ed4ef610c93bca61f0de4987525b8d9a496aaaac42f2aa9553e117954eaa2b1134a8a5315845e4c52a5ac435296931d63228c74a073191481c53d58cb64f52430c67f10c14c4e1159312a6630384998532b81ce4caa425c6d1109521260a2884890831b44420483f844a20fa410c231104126de36f89b6a957023ca554b1981da2c6202ac04500a9517e074945eaaf70e94479527d885249f2869c42921a5431e02090c6aaf31a4c06b82ccaaef1864390504b8b82412c893557586e60b543565573873241828f5c6c723d51ab61c686ad293d55c60b78578aadf167c2bc5415871e05bca0a8354aadb1ef41ab556b89e21c3aab4c5a72741464e1189192aacf0fa401580b8aacb08ac0f4555d846618b29d7c42301ce1caa1edc0f50179015e21085d3016e425c22a825d07b64ebcaae40138a221b0a001c5270b62000c02b85588007149c24c83f08003004c001800128fd558e040807b05d9558602381490e71557e040807b05dd557610a85d32ab707240ef523b81da036458c923aaab316942a6555784ae0b0491d55558be6102aaa9c6470999554634984caaa9f176c0f6554d83020492aa5c2210f97053c39c455d829e1b642ae400980761f2c39c800907a555260799516aa8f193c32a84d0aa8b4e64831862caa870c24094554181ea12049a8553fa4f2188aa9ec0f9243554ee07780d8aa1703d4a854b0184662c02a9cc09f013a195aa9bc0f909e954d604f8452a9ef03d4a7b5533892e4cb2a98c0ef09dd469e0a991a6aa5f1104232552d8b96172435e85472a5710ac2055397a65a041499442cb80f64e5a161c2cb0c9e0b0aa94c67b0555549e34786910d122b1aa92c6af0c81548e2e086750fc9548630c936caa3f199c380551d90f61c32a88d5110915546e88683c50d860bf401953cb8cb64f2a1a9c37b06a5546607895178122425aa8ac0b12a27094405055118ce2425c246550f83b63cf2623c101188d533e20e83bd0932533a9b1c14526c55436856927c962b1b641848b14aa1711fc05c5509867a1ebc098550785f6046a9b2c4092972103208cc11926c95416230818b2a03021ca8055038c46418e334906283f70a940fd4dd580fa3752a80c0dd015153fe0e481f4a9fb00ec20e915ea9f710b404154b1811652c2a7cc461277d53de23f80b6a91b03d4a4641fb8bce07eaa7ac49d01850a563b4813085170a2c3248294a9e712cc27954f18a4a04caa77c161294d53b617d86c2a993058ca6454eb885e1032a74c43b0ad9539e0f494e5a88607b2a71c0f129c3121405b54df81e202daa6ec47f09dd536e2d194a0a90f08d404147af8f5e1daa623c145188e521aa6cc0dd08be12749a654d7810e037406154d586461b0aa69c42d0811534604780e9016d533e29783f0a99b0c5436154cb845e429aa64c235068d531e21b856c867f038c19f54c5803200840415451802e007c041433f829608741d78267060e0cfc9d887ab00165142a61c6e528f6486aa60c3c707d152fe02583bd24e552f6312824b25e152ee11a8628a9731a2c2fc54b78126025432b54b58bb60fa2a59c2a5018150f6111943ca963126c06154af853e0302789c0371e2552b601b814d08463c4aa55c0e9212d52a627f854ea94f00f40788082895b12b425c8656a94b10dc27a54a3882a0ef41f883d30f9e1f62a50c68f0e39527e1b9838d20b952761c7823f22fd511e2d190ea898712f4261865685630ac415e8656a6bb14ac099532182060c24091427380fa01fc2f9862a84d709ac3198272a63b10bc2f9922ca62b10d49ae433b83921e1c3d7877d03ba07d4168833aa127012420d85e70e6e1e1c0fc508f846a08b42ef504389fe158428f4c4b828a04040c09360988f4bfc09240038fa2457c00183f09633026415880d8898310a4260927c960303ec8474af3856a082c01480d895cb00ec20f915e920b022c06048a9851a0a4c07980b6887b14ac63443b7812e44321a0c9e7144e28ac50d89f714220e3c1f7931c83c7312c64d8cdf0616311a083c66f020e10f40f18653164e22a20f1c66f020e1bf421e8653164e1c0412e8c83288e0a341498c7901e60d0464981e3190e121428c9351188631ac185817f1249078ea238c7904ba041c33786fd0ca62c9c21e828d052603cc1a08c93059e1c7c38085d303c60ccc64183b70616310c5809250876f194c35f85c70b9224945798b21164a0ddc572836707160edc821912683c7324c2108c790ba6086c01c86530526320c59386bf0b8e097463f86ef060a14544eb890516322bcc0f18c4306ee1de40a58ae50e6a424c273949e868331e401c8c830dae171c2e485cd0dc6472c37090830466) (ReplayFast.packedGroup 6 0x578282ac59920a95bf6203854e85031a0c2cf870e84eb09d41408656adf7060c6b256f9870a08ec16995f8adef1a4c96456f5a1124172b08c60f2c215bceae785fcade3190c9c38493086213cab77c23121955bb620083ceadd7013c02681baadd31f7400a528788821a7494384a4a7d7094c9f555f5888257d2b73c6070bd15b963659158adc747d4278c4f123e55b8633b91f2adbf54e40bd52c18e0e21d49608872abf70df411f865f2bf55b762e486231a811e3e3c7922aa9bf0244a6f482583b64b544128312adb70dec1be8a4ea67f0e4c3428245267d5b6632f865d14e15b5e42a88070ae95b5606b86932da7452c32a82c8ada3422440f56cf84ae0b321eac7cd07a9590e2229642ad9b035c0e150dfa1be21d2b65c64f0521502e4379089281517b633e85ecad930bccb63c24506ad56be32d883aab5707a4ad595ae95e7089457956c1ad822bfab62c1cf0d854d2617c9348ad871bdc7e356c189ae2c22b5fd49d0f155aa619c86cb2d515af6437878aad5b0e44b56504b8cfa412ab5dc0bb2b32096c88556b98e421bfab5bc3a1210d5ad606b82c2ad6703c48ce56b1ad322b8a960c855100a4b02b57c65f21f95a563da9694ad5b1a1438456ab8b8e419ab54c37f20895a9e178870106e20d42b52c4f123815a8e3db887528154d0631e9340ad430e44553569f838606fc04b80d8ad3b0e3c1c68ad685cb0894172561f8b821114b0f51538d22454ab4dc5a70e355a661b9837713a95a5e1b08656ad2b594442956938b4e44c2b48c3a50b4e1c72b47c3891f915a3616b82d5147d560e1c39582ad1706ec38a81bcad130e9c4795687aa724f62b42c1891a995a0eabd89bca5370bdc1cc838725355a06afc967f8f2a2032b3ec37706ea26aab3dc2d10d5959e6abd84f28d670ce435956778d1217da964c66f020e4b22b3ac2d52ba53fb67f686f7204520f641e952eace7134c26456018d225802b38c835103159be1c6884f0f9258eab36c6670bc559a616a9668acd70ce4aba56018b4e5802b34c67b0d45599e02180410bc51ace1bf86b2accb0e940a085a703850f1e1e395acacc7019c019566183960a3ab2fc7e308c959762e0867f088a20eab2dc2f7072e442c0bc91b902ee4432b2cc15522c9595e11d82d12bf1364ea5b80ba9b1b02946c6835b1b2559561d0917aabf757ec1ab56538d1617dab28c63d0d6e0d42802c69b2009593e2ff964ca7d708149f5564d86661bbab25c17d1abd59262ff83d10bb90dae12a839b06d5591e5488601152559161a7883aac871a1c41d564180a2014c2fe563f8caa0a3ab1ec1f50f0b1e143b4563b85aa0ed2af4c6752bd158e6040820aac6f05949815635a1b2131ab19c6750c0e1b342f5563184a6074ab17c3712b5158b61d68efeac57181c36686dca2670bdc89955a9873256a2ab9c24f2ae5583e2e0960e8e531e1c394558f85f2563ab14c4d72a5d589e0b78354ac4b0e849714355871a09141aa5623905e218281fc377207d58860a081bca2b707040df80cd22b5587e33f87e487bf00c41ef959aab270e2cac9561d8c7e0d52b09c6792c25586e31f8356ac33026c22951eb86e647aab0bc09102f556569b6959520794f3e9e786a2a7b304640bd46b38cbe076c30793d90bae1acc8f456158cb6183c34e561389ae1a72b08d3d5103b207434e560f8daa215295dc79b106a0a9c34f81f3257558363be8728ac171a242fc56098c8e1954149560785ae0ed2b02c041007a0a2ab01c6912c030e8c38e55ff88b21a8a3e1c7c30f6a0d52afec449092157ee35b883aabf30294332826eabef385c746817d1ae957d6332883aabe708c417255f18312062c77955ef878e114aaf6c1ab065557ae222857ca2af19e48ab55e98c0e1a7aaf3c65f21b557961bf83391ee944ce1cc913306dd121e23c84870cad578e05195a4a7b3196c9ec55e1888615eaaefd4b7016d577645480910525576e1c390e4abb303cc05e55d78c86193424555d5a6060b9a73dce7b1da9574e33d869eaba318642fc505b872a416a032c0650fe213a273dcdf7030239eaad9c2d72b65573e02984050065573616b950f86fe543aae5c2270415572632f823b0c0e565aae3c0f52a2d567686382c5059a08acace55c580f64882ae1c65b0c02503c40e92d48fe71fcc42155c184124ee2adfcee3075a3b4aadec60717f556ee346820503a64fe42fc55b9813e024424855b7809e01340e155b581f60bbaad9c2d5148556c609d8032ab5f18ac2ef55ada86a18ac2ee55abab36020421a81e90bbd56a6830864f0e39569e36686750c0e17ac93586dcab4b197c13755a3891a12440219116ab4319ac13e85df0bc610d487752078bbe178c21a905124b2481aacfc6072811567607682eeab37178ca1a81e8a2971a4c8a5486d8886190441d9183101221b288cd1f309f2167488c5599812202eaacbd4010fca210aacac235085e18b2ac9c20926da0ca42ff83330db94fae34682c527d617e2ac8c0cf0991563e129820303a556363388492ab0b196c30791d3106a4f5422e869c8e670dcc32d95850e664ecaac5c37f05a2562611d922aab0f4b7c3279572ab0b076c11f9402a2f71a349b682090bfe45eaac1c24f20c1560681e936d2aff10bc204516b85aa45aa834c68505aa41a438653fd85a608ec9fe826ea813502434f557d8052))) (q (ReplayFast.packedGroup 6 0x2f444c1965b05a208ec14b838b05ce197cbd585a717be576c544865f088a1a1c17b823b20ce4a644048791106a436cb21826d17de17040ea92b123122fca958c6f525621a7a94cc4f9088a26144c1857d02ca4a62bd5c4452266334c0b2964320ce202427b857caf532c745c8839117ee55ec5e882f70716576c544858d0b364e848bc8bdf17e648a4ae1943d240e2fbaab7c4452add5e9e114832eaf4b55ec5e857a3812200cabd0d05b15a95e7e3818720af3b20bc2f6577b837e025c0e1546189d651827d9d0c70bfa5dec2fc4f879f0e1bdc7d95369a6d20ed2bcdc84f0d3d5e6602491a4ae5f1b34b97516d8d9e45b2bcbc42f08151a0634085e8a1b716fc86d5795a6da1cb2bc9c57f2ea541b68a0906caf23561488c50db8cc6436abc7c401098d5e3636596e5262e5082969c39125a55e2e3698a20a2fb1c34385863922f912f632a84bd05995e261229642af0f167c40d57858ef61eb2bc1c6770e195e063008860a7bf18449ef57298c025ca2bbfc3a52311588eb118808aefb1804b9556fd82825bf2ac9d5930e155dee217822f0c595de6341859f0e0d55ae2ce956b23e92d4e2228b52a66f1b2c99b96e4aeef1a3c2635771898e5936216840ca90f0b548ab53f18cee4f0c8ac50eb81ee0bba5b3d2f526c52d6e21c948693d716144f5472d8e5a2d6a5b2c3390d8e1b725a9c68322312d2e33b911893d7199405287de8e5b59345a5872d16a627ac9f8881293d727ac270964d16961cb45a9858f248a160488d85b510f22b9c5b385a921d6154c5b250eb8e3e43aab26c9eb0e5a2d4c2ca84d5248a1604404911b228220d443c8813221216d45b385510aa62d9438f86e90bfe1974b954b418aa6411a555c2d722ad27ae3968b53168227ac4378ae716ce2cd455553f190de2b9cabd8b66966b1c7c9174ae78b2e1b4c8ac4aab93d62aac5a5872d16a64504bb8975295572d049178a5baaf61c824f5cb3516824ffc1b8922f1086204c3e0872d16a62b9c2a98b650e3e2d9c2cb86772c9a17fca008a5b020e27ac9f88b4b27062aacbb7c39120d159362a8964d245e1c7c5b393ff06e20ecc1dc82d714b6041c4f5839115564e0c5a593f189b6160c2dc4ae7968248bc42e872d16a64fc45b3871f16ca1b3c8238ae6a7e31cb45a98597102627ac832c5830b6d2d8636587068e5b2d6c5b08b672ee241942cc976f0e5a2d94365870710f21cbc2db90652ede1cb45b284ff27e22d042c584970aa2146c86996d38282152a9f8c5990d961c1c43c872f0b0241fa396d06516c22d9c2cc84972ede13fc2b084450282152c1f590d30a3615fc2c58b4109aa1294396907ea63f21bc42b5065969655ec5b38b5b02821694bb784ff0a9227ac2a8856116ca1b2c2c9858320c90ff60a085a50d26035c1d096b703865284b69820303fe5ddc98f93f10a9202741fe86c1059220a4195577782c2020c216843709915b4e1d085a50f3a44bcabc840104ae4d22a50c0d70d2603e407b96d2a0a7075487d4b618b4e0e94a508b4b16b62d845a084ed0cba11042d394a11696136cb008aab2ede2cd4b3488430fce16447fe8d23094e0a8c3f24b618b4e52845a58b5b09b65804555976f20a6196c5b089eb166a160c2c882d50b72206441a93e90d49414e2d394a116962d6c26d960115565dbc2228591166a59a4421884d0fce1cbc25283eb09fe414c2a35775a70e144c24a577386e24ffa8c8c4ff23215dc62c189eaaedf19dc33d8b672c022aaabb6c029005a05eabb5c0d70995469610791a4a7231d9c3c19390aed3021c060576785065522bb2c0ed05d95d8e2198043009a03b48c95761870e55dabafc15921395d7605d80bd2b325764980802700ee04b473d575b81e60bbabacc02700ee04b2babc5b11f8d000e20c80028ee31c9c3b88174aeab095494f575389f2166c8e047758f761dd42c3816f03215d460b7899b8b0616444cd574f8bfe43eaba6c11d0a415d2e41a87b8ae930ddc1ba89b2ae8f148c28083e8ae8b04047895743888620eaba0d0fb287a17e2b6ec5c72db9595e1c1965687bf19a41ef54af81be52ba2f6c6d10bd9596e329965aa5ab198c96a53a5809a4e92a26c1cf28994ede02493b68a8705242a1551b80a6546ab9fc4430b0211aa8f4c66325aa076c8f455778cde1c029e9d5772485496e331860325aa4f4c92d573d86f60df4528573b9e5a38140c58d60ae730dec1bb8af8ae6f190c38b5735813657ba277c43709dd5cce1e892628c7b201c4068855230618f41ab45358096011c29a56678cce599ab98c0d7211920f6220883cae5f196cb96c60f2842501cb95c67909b61a72b94c6750d395c9e1e885ff24c54cce2df933328415c961228350a2af19748ab56158cf2136cb0a572386e60c3ab90c3c507d15c7e3ad93628d6b1ad4905571d89b61a8ab8dc4e10cba1a8ab8cc6770d3957d634195f4ae2f08e4148507f8b3241fab8ac4d5284d51060a49440ac93137425244698d3a5924234435382de0d4ab89c1cb2a9d5c46342824510755c3e11f865f10755c3626d84a4a8431b14a1056a390465a8a5d1c4db09c22e8a57dc4e115f55a961be89d6ac1b58340ef42818502167cb52570b8d264b2ab84c5530b691c3e8c1887b0f76446c27c859d0e1e5c1e31b857cae0b434c28f57038b26482ab80c60710c15bfe0b795e18b0a) (q (ReplayFast.packedGroup 6 0x1b2c38388790e5e4194449557d8ac224b2a7dc6892c81532e8a587332e614f3e346820910564b22951c2d526d259a2834c38120d14a6602094caa49b049c00881e0a30308ec8c051578cd60794abe5041809e014c2a74bf7a49a030a5f9c2f90d852fbeb618fd497bf118424e934c97a3014ca7d435385e60d4a5dad47b23392e4617b930303564b8a5aec1652dc52c7619481a906592b5627c95ea9453197433d82d3279e57e2491d05f06ad1cce215840c85cb1b5494c42c5840e17f2153c2e516ba0a9c5fb8b91071e28a40b78b1d25e6460c43d873317e60b145ef89230b1a167c5e88a8989fe5bf2491cb91054e41045fb4733963a2e441538bf705ca2d741c7892314511cc622880d309a10b161538bf7058a446c1728b5d172228a4387c38f0b3a1b4c27c837702de15f4387961c88df05bc95142a785ca2d74162911b054e19b45da873108de2f7a398c73117a2536c1c582e516ba0a9c3338bef0cde2a245c8873316391cc6153866d176a110c3338bef0b7e0b945ae866f151208fc32c8679107221143988bdf2c022b544c2c2d322ad1cc6153866d176a0b945ae82c5223611be27c846e854f0b1488d82e516ba55ec5e88445054e2b54b00873117bd260e0b78e80854f55ec5e88b9105ca2d7416a82a7176a455c42287b5293e2c72153cb9105ca2d741c682452af62f4433c84452b420a9c5f790ed10631f1cb1d42a7854e2a244c2898327fe162c83183e7050e20c424950ed8b7e56ba829c3a52d350a9e1538b908e6313e42cd95b10af90a9e15384452f490a9e1728b5d06ea097487696430f720e94abd82a70b7e1704b288bef17e60e34ab48ad50c83560481e8031078a566a153c2d70cbe0b945ae823f0c82414cacb873117de17fc3008bf30d124db42fc8ad503e60e341535707871a3e6ab21c8350f220b945ae8375047e197cb879403280216fc0ea85ff21f62fba829c23f06ea1f94acb878b0bfe414ca0155578cbe565a418d063089a19440f2911705d6043c290446fadfe28a2233c46f0c62119a3efd49f2e9659d21e3c5c90b8e18a21d1d18904150b16aab8879109a1eec1728b5d058a2fdc33b8a2917220e3c1bb912706a25c945f982390c66595456a42c5aaae213441887bb05ca2d745c88b1d06e6527c56a82c5176a19b45149601074e2f7cabd8bd12c0619e42c6816f06ae08e4319823f22f62a245f983c72c850b1651487bb17220b945ae8b1d293e2b54b01858d07461974348884d2af658045e88bdf1556455c26b84f90b0a1f7c54482cf014619bc12595c1058a0a3c1e390d0ac8721843008beeab430b945ae83771451555e1728b5d05e62c72876c6792f4941061728b5d071e4102438d11b10f220348c1838f22f920ae2fe85f9079255fa1e3cbf30b8e26144c186910746580c125865710560b3404d81b506620cbc9a49479078d20ae34885c70496195c10181f309f21b542e389851306555c17586c305f64d2489483e117a2177433f83ef21da17fc438882b0aa22014bc9851aaaaf260c4c282032be608240ff83a3163a555c33395aaaaaf009c2e3869105ca2d744c289830cd6555c32b95392596545489484ed172256845da8bd109ae0dccad88e96abe7171c324824b04ae0bac361959b07c24d22ad8c16f1451363611781ea84b30bf412c836e85cb0b946c6930285cb0e5c17243dfa96e02d2172d5db15122e4456a82d105ca0f7ca3d95f3233a3b321efcb1d14522b54b218bf70d0a5c1caed8a8917220b4411d8d8d05ca26144c182f7221643d412d825917be1b4cb5688770f221e6cac595f9054e2fbc5da81f307be56c41975643873e2b54b8395db15122e44168823b05ca5ea4199947b2af657cc5e88cc307621f1c32f9642af530e7c56a97072bb62a245c882d104760b9417b957b17a20ca434381f3054e1e6cbd0c7c707695c1eaed8a8917220e0c514529f8e423b6a3b9c4430ee5363694f8bf7073e28a45c8929f17ee0b94aed8a8905ae36342bf8585176a4ffc1af83612e0e0b9cbd08e1703163b34a8c8d74af4342bc4c0832aae0f1a448a78199035e0b24aa48625213a484a6c6d5db15122e4494f8bf705ae28a41728d8d0b163e5417395490c4a453c84e819924253636aed8a8917224a7c5fb82d714520e0c1728bb52b3236340528d891aea1bdc89082e6a53f26144c1929f0b3a2f7c0bb8179221a505a6c6ca2905ca576c5448bb52b32363294fca290e065c1c2c2929eae0f0b948208873100a1c0c0b2857908864a7e5da90db8e4248ba820c81b0e1a1c2c8b78bd10d0a1b4c5f98ad5227a2f7a3b9c5850af21dcc82042e585ca2b5486d8bf71306596c514930302ca09541c5970717be1b4c27c859d253e446c43c977922de2f445f9979d841255e294fc57d2bc210fc2228bb517a219b494f570785ca2b5417b90db17ee4c0c0bc838b130a260c0a0922921ea0ff497181f303fe080c5e88bf3068e48d4341859f0da2058c383854b10ee0facbce520790de450427c859d2e0e47ca86dc2e515aa1a4488f82f721b609545c8838b2bb61bd49038329066259641625207963a2a24a1e8209240e2fccae18beea53319fc87650dbaf420b965c8838b2bb62a2414b839105a22fdc17b8b1d06fe436c1b495a9033206ac195833128f60b9476550dbaf52576c5448b91163a0dfc1c88bf72af6) (ReplayFast.packedGroup 6 0x10bc21c8bfd0b92171c31186450e02591c0838c451526213c3e4884721e60dc437085ff0c96194432984cb2dba2feca4195b3036e0b22b6ecbe117ea21845e95647a81a503e84181c6a81b171c2e48ca980f65e4a5fdc6bf199a33442d68cd518fa0ed41c5819f06552a4e2e485c70c461b842ff91ab0d7a1afc5fd865b2c8e2a4cb3a8ca9008610d428e862704520cb4084910d281a2fd456c972b2efa03545ec540d97f6196cb3a86510c8a19d4a07869d1486134cbbe808f09212fee2e385c9152250345fd4a938ca219142e4865b2c8e32a424584d30d3a1a9c33a82d71525591e32d964717ea2a4c27082d70d4d591e32d8675281e1a74adec4e1151532a65e0940f14e931160b385c70b92188c37086bd0a36171c5cc85c902ce188c5c9810714da25243708bfd0bfe46ac35e86bf086a14743138229065a04248868c45108e1f5496a8af8988b17245ce86750b8e2e6432d869f2e560b4c5c08ab901aa5df25ffc5c90b965e5a5fec5c90b8e059c11991cb00f6041c177416782ce1bacb6e8bd58b922ff20b3c1670e412c962e385c92c8d22b62e385c9173218045ce45d995720b4c536416782ce17645928c930d7e06844564b258d7e1bbc2b085c90ad248e40b385d91a32196c2a881070c9619445ea84d317fe2e745c58b930cea0fbc34e8b81109a13443978b2497ff041c37786bf0ac217242b4923902ce17645ea864b0ca22ffc27984d1188a0bbc11291b2988b041c66b95b319265df4bda4bff81f2324a5eacc3f1a32192c32885c90996349c24d8bd9170229f4ae18b1082cf1afc37785610b9215a491c8551020e192c32885c715222fec5cc8bf117ce197c16b816717fe132c5ea83ef09b6344a5ffc5c90b8e2fec33a8bf109a61a8c426872f17fe2f5427983ef01f6331a5ffc4d30c9619442688b258b1a16ea0b3c645020e1bbc0b385130b8e172c2b483e917322a4416b856117ce2fc44c8856b23561944a558491232e4de462297bd05cd059ebdf86bd0b8e059c2908b250dee078a0b3c5c71732041c54882d70cbe1bbc2b08be717e217245fd86bf0ad248e42a886510c8a14540b38cc707de2f545ff8c450916332c2708bbc988b12dc2c78cd497ff17242e38bfb0cea192c32884cb09a2134c2c686a32ce216ea0b3c5150b8e28c4a0c81668bb35efc08386ef0b9218045ce8a9305ae17642e98c99283231e22ecc2d70cb6172459486c906fe076c2ec8ca1104e145c2898795188a32a4135818b14692ff65fe860f0c022ffa5fec5c70b9256f45fe57c18d36336abdfc5cd0b8e041c0f757bd8d7e0ae415a8328af77320c63f83af18f95ee611581eaaf6f4474bdac64b0ca60e840b5819b05915ece19382c8af573254bd58329033a0cb23d4c2f30d9208fc0ed922b0f520c3abd8c6bd2f5f10cc28e57ad8dda10ec8e543b782220eda8d7c64b0ca646bc88e57ab8b8e172431182292f531bb4bd2c43b0c4d5e4e03c8626aefb192c32981ff058d5cbe21b84f2ad8710e41e35673946e28c43018a34aca328d43038a36ab633a240c28d64ab5f38cc70d82a11b5948a69148e08ab43110c2228b68aaa715242a5858d07d617b28cbc437232d49262a891468bdb45bc88785eca453062c6b251758722455616a8f9aa0ab24acb2d9416a03f190caa94f6f88424922495c397245245541138071068e00fc0219042924f4d24361491790a220b4430452d8a5a249a47ccde509464062401d02d203e126c6f4452d9006019c0298051009a01ac03685510a5a24c4a7d872d11f255f448d84f309b6164480b902d1ede1c7c2f3862b205523e60338053009a01b448b84f509c21604264891b0b2245d42da452d900601a4036855111f2247c2b685971256245cad0859700a6013c73b901f0a5a482c2c0914110264152ad0c9171006019c0298051009a01b437084f50bf61384264872d202e0fbc48d492b80da01a447c856d123e200c0298051009a48bc37092430bf619dc573892b0e5a21dc300865b2b5e20d448d96730d3923e640188f8a0ab014c02685b520aa134c264891aaafb1a3c22484d0a2eb1114029804f102a20148e0917509ee153c48f48f989fe4102401c9270b1a1544abe891f11f2245c2708581100523e603680690ada247cad0892b0cb623e448d892700a601440268449245e244c38f86e1126217ec33b8ae70e5a21dc30088352cea1a7447084d32aa155f6ad0892b11f2246c2c685510b4624c4bc6957cab435684493858d0aa256c42bf85610b16247c48b84e11007200c92255b1ab42199c37d871f1262014402986e10bf61cb42c6916f10f21cbc49385512486245c27095b10b69568647c891b00d201b42d2856c91f3568447c89270b1a014c02885510cce158448f84db2bd615fc37d86e10e3e490c2fd8931122e1cb4b21c441251157ae2da8815100a5d4a496cda11d5205f471e48f9925a57ac36388f8abd701a4036856d2bd6169c49855ebab4224b4493858d0aa21b2c5b0887510f2208c39786db0bfe490c48b90552b63161c44955a1892e019c03684f32b412d863418b60ab4324ac493806b00da1544ad0893129f61cb4ad8862709b6180481755b1a9f61cb438f972f1259568634184972b4156be493806900a60144036891f0ada442437088770bf620d4396865b2ef9568638189270b1a15442d58561125a))))) (q (q (q (ReplayFast.packedGroup 6 0x264e01f804f0212066c919488f800e31340a4898118b91eb628a8d088023341c6868007189a108c2ac97d50022042462e40119a1a001c626803f0c9619442e485cb0a4a5f542938c5d1a0a013c20889932219001e6438007183203c4490400799b60044003817d18e2321c35f9462867b03dc490401199b6338410e8219198a4cf46504007a572341c66d8ce10296001c62e8101067a30643d681230022039c41f8cc48f5b336c67085c70b9a0c241838ca119d60a1c0f7433d800e317408092b91a0e336c670814b0b8e03940088123061251b465040118202011c6838cdb19c2052c01b85c90b961d5c3ae876322be104c20b8d0529e21032003d2b91a0e336c670814b006e1724a1d888f0f5a1d748928007186a011439a8779196632841848123002207844ec833d28ca5f2a687c5cd0b9600f4bd14cb3a572341c99e8cc528b21a6c6874007a572341c892888f0eba50ec0278cdb19c2052c01b85c70b9a5b0c6628007194201041db8c710206048c18390d128b207bc6758cb31a1e097414397cf18321d0c99c4007911e1d74b618cc52572341c892943b009e336c670814b006e0c24990812318e2001c00883b70e6a00f43bc8c1904ca0772b61ccdb19c24cf46509321034e31c2892c0e1186a066c643488fa572341c3bd888f01ce03848928cc5186a32cca5dc225056a4472447c0372572341ca1d8cdb19c2052c8af80491966336c67085c721a23284184888ea877104c21184172f92342299cc08901c6029a95ccc8701f22482688c85f0db533f6147838899b7321c8d18c87233a50ec66294bb1966344467e8779224a1d0c35f80f101d6306461a9339010e029c0be8cdb18e13446a5d8cb3287633141088cfd0ef244940248d11006e065c638819d0342317461a8145257252ba99cc5c70b9a09741329339194150ee8cf8c86a24b341c2e385cd01ce03840728cc5186a3064bda9313287633ac650825d224952ee6888d07044e4474a5d80e701c2331415a8c349a23104c68854bba9760c7c62e81452f9a00dc8af8769291552ee113911d052e171c2e697d30ed21d44a5d8cc5056a30d4bb480c71832125c24d93131a0a32845ff821b1a1d52ee10b976499fb1d94be98cfca3fb08d437396c29a23171c2e48d07084647f468486e7297533f665987812fa20c746888d0f042a33f40fa81c92ecb51d46504cfd99fa0a5c152829d186a33141189764afa31d94be857d58a4a17242e585290a5e3424b268d04afa70c7cbe8d48b18b95f3e02482150e695f36024804719660c7c62e4d118b8e172468886e30c455f2e3018d0eaf932f5468257c786de0e22be2c28305cd5f0e14394aaa877023ca1d57b5811e02d2bd9c64b0ca65ecc4a557ad8b8e1724bd686eaa3375ed4028864b0ca60e6c8cd97b58d7e5ed2bdfc03f0b9a172c04b810b006556ce62b8c690bce317a2ecd5b30bb15ef63008bf0af735ee46894d1b9a363222908c5c70b964842bdccd270bce32da68dcc7b0bce324a65eccbd1a81328e68285d3194532f665e85e71a355ed6bbe92eeaf5708c4ada57979a8234442e98caeaf272ef4649577d82ee05e488656dd83620db2b68d2d52da24ecab31c0f328a2425aa39c43b04660f1a9d8c5c70b9a5ee2490d19d12414d1660c84611a0d482663e8263190540e62e385c9046a40e28d9d28b07d1435e60a8ceb08be33c281cc4350c51339e6048c7d04ca31e266fc5cd0b9601bcb314cdb83260cc2653cc7918fe0c146414c9ba412310a64bc22522392ff623f83e897f71af42904bd58b92172c29f840c9783325c2e98cb2907f1afc2e485cd065620fc9a24bbda8e631e2594c30927612c9636a85ea9327034c26648ad8c0228c2427c9810a91059e0b385c7109e1c8408394750dc6264c5cc88ad14da2ca457c4993820e171c2e4899317e22fd458f95c31515264e5ea806700de01ec0b3884f0e421b8c08386510b8e19142e485cb2cb60e2438090c1164a20a407c92b31326138453a8bc1177a570c5824b258b96171c5ea807b109e191408381670e4201bcb2d83890e02430437186e50c961af43298b2505ce03b41d082cd063e06ec857851e964b041c5924bd582ce213c39086e3068a0d0c08382ef038e2c9663e82d7164a324a4c9cd2719960b5c592484f82ce213c4c98bfa9653076c656499382ce35045ea83430dd2264c59282d719b60bbc07b8c949327171c5948bd5132626445fe856923592ff663a8c9496532f54a3a8caf0ca2171c32285c90b9618042e98997132a2ca468881db0866144c1f48b25235a40e4059849097f7059c4568d41109f50348ce8c9482cf1afc0b3884f2f552a4e6578cdb04ca309a4a5c2292239213e2e485c702ce188c3708bfd0dae17fc2e681071b1a213c5cc8b9d1296251c5368af90cb619d40ed92d51936326465387d5029e0b6410e884721ae108c34e484f82ce041c42786f7281a2ff48418a9317f6071c63e4c458d7a1afc0ce8197246d2feead982d720b629741b98a5095272ff46608cdf2b660eb41d08ce6909f059c5fe81070b92171c3118c451526213c3e4884721e6191438083710dc217fc8d5864b0d7e172cbbe862700e608a4194832d23660e8409d81412b664434a758bfb0e625b72bbed1ab0d7e17242e68075010205ac09d910d2efa06cc0689410aefb02040b5814102ce) (q (ReplayFast.packedGroup 6 0x134c26588a3008648cc3a486bd0d7e48dc08380ff01c2011428981d9033e151c6978a0f0b3a059c622871c83b3001c289819f134e171c50983eb0d7a17342a38a0f0a4e313ca56820d03b207ac655474987d61af428b81090a96283c28c8d2d0a5631922dec3eb082e054400385bd0fde1d223f8c6bd0b8e172cbd783e88fdf15fc32883eb0c9602fc26984cb000e171c32285cb0fde12441f48a010866118460f85b314211fbe003857f1a251d26328864b017e134c26580e1008a171c2e48c6b0e9233146298a13142a228c6f38d0f188603fc0a287ef08664b8478947ef8afe45323a4c57f01c2134c32885c70c8a172c2488c0907d2021c23080a908661d2464687f10b6613a22dec7ef0b6615fc2b985810ca20fac32580bf09a6132c3228a0109220f8c2e38a13020e269c33180a30c8a1c041b885c9142a192c32985bd0c0219d49fe89bd18ba189c8e58c9b84520b1a62ecd3126e2324a3f7c65107d6192c05f84d30996171c2e485cb0fde115423083e900f610d45098a150c02041c05e8c248fdf105c07087ee82a3001c0a88cdf18d6326c3028c8b01c2343464781811886145c64685b30846317422a874b1912126c3f7c4e90fde46d4a58474b81c2172486984970e9531762e385cb07d201ec62e4d0d8c0a171c2e585130a3212146708c4307d205fc03d8c83017a0a0ca424c9b98d6302464d81850a32323a66fc151000e3474686851919bd44966a097c11a55337e00380bf0ca2194c05080430d7a1afc892811b246e337c8e1c069038d449605f8043009e5172686cd15271219442e386450b960fa424880f924364492685cd0d1a15449635e851d0c8a19442e385cb07d2264c2484d158b8e172c03f807d00ee058468a83e8a103194c32880a100861af435f85c90b9a014c86c9233027a420428b92369a67434c86c85a509991d2e274874b0fdd34760038d1781e2171c2e58d13090a4dfc1f44d1381e2486c0788d13038e01f468ac6bd07c614740ac94c50259344e35e80f10b8e172c1f480b70a3a01fca344d09833e152a5fed21b22992596078848518b918162e385cb08622ff20a8c1510c0a259468481072a31342600386510d7a171c32285cb1a125ec41f4851d2a7a1242686c6bd0b92434c2a791bc9a17313c69b818b1845342605f80070c9619442e49211099a434c5e28c8718cf349424d8d16978b001c28985c921a61af42a3819318be171c5e28bc71786180400385130b8e48442e58c671a0f10d48604c679a7a349c2d88d3098c734ac69f85b11a65317e6338c630a4e14a462f4c639a2a14bc63149658c0a054405f80070c96194435e85c91922310c68284cd1916434c24e8c8912ca144c64694830a8e149c5e149658b92434c6218d0519163244647818b0b5e25946044cc5809e341a4b2c6bd198a25942a78d078222343a682c5c70b9610c490883e9191e11fc682460582a2001c2e385cb0c0a10c490883e908fe06646218c8f1a0b062c604460583321812675c5c70b92472a302c151000e19442e386450b92172c62186050866144c1f48c8f092256e40c68c83016a521464a8cb38dc2188a302c0bf000e192c32885c90c0a132c2d290d88c0b322c646842302a2310c0a68ceb01c2001c35e85c70b92434c644849b1966343c088854b18a614ac5e28bc719c2324c302800099c31af42e385cb086a46ca659c151188630240c4818b190636fc6474151817e001c021864b0ca2171c32285cb0a2e042c28c8cb302a233840cc8c8d191e322c675910d1bce56e460483e908c210d42148c9309963224857849b18fe1bbc36c8ba499d7322c64680bf0c9619440278053189a314c26591c319113386baf8c9082a310c40a8909d17cb01dc27941518a2e02fc67084af0b4a06646468c89215e31fc84e81512106314c64986ef0a561b645f24ce18a2e192c32886bd0b92324467084d09967001c28c8cb3191e264c66d4ce18326152486c4cdb8b1a194405f864b099a145c35e858d0b92434c2a38cc49967163408580070c96194435e8cb31bce0244029904129ee05ec2638c87226225842ce81669967001c659851719b6163428b80bf0c96194435e85c909a2213c86c4cdb8b1a54b4662c58d0c96513c8bb816699671634328857f000e145c05f864b0c8a1724266849121a6321c65085ad0b5e3472650c5851741321e24e84a31a2531c63a680a6989b1af402780530a9530d602692be98330574a6340118dae1c82003c011000e313401f8c8702b206640e381a3034a01ec03c806701e203dc8d794768ff706d42a540119a1a004468587fb0ae231c23fdc6510d7a34340038c4d0c96042c44787fb1832379c0488053208205ec268913123791fee0038c4d111e028c3fd86510c8a00442498c351a1634343258d07099a4d142d7849d17411fee3fd80f9190d1fee0038c4d194205743fd4ca180224cba62ec1070179004695c8010932705648d0488f809a5efa3fdc1c7190d1cce2e485cb0e651eb653f80a51751004664387ad1a0e34340038c4d0c96194435e85c90b9605640e3807b01d6004461a84cd18e2127420581931a0a153c62e852f17851eb66838d0d000e31342d887ac8023001c6268d071a1a00fc0b285151a12223c00887fb236a1d8c6508c5d009e04244c9910d011e021461a80e129e9328608297d50265) (ReplayFast.packedGroup 6 0x46c0d68330980f192c32885c9036a04f4b1a47f1a9a2324c0558c79043600e464584250fe21cd43ac804d0b961734021808f006603fc6218485229a049c84587fdaec652123f8c6bd0b8e172c02580471912314c2148bd5236502ae64980ab267a5212055d4750b8e1734055825d03dd02ae63f82210b922594644841b0096171c2e5843107d211543028c090156145c621933d1a0a052c63e855b81c64252055c5c70b9610c41f484550c0a30249088c8f0d7a1724646851d084e053c36c888f18d6061404480ab0e8a1ff42ae855b0b5a149464890d9191214ac0da8c5283b303140ec8c948f07145c62185c70b960fa422a8c0900861e0c3ae87470ef602b405580e3001a31f49de976318fd1e0e621804d0ca619142e493632a86314c63f8bd502ae46a48588d1b135d04a6302843119d61d046048c7d01c6171c2e583e908aa145c8fe8c4318fe34140a580ad0e8a1d6c094945921151d062e385cd04ba363467341d9800e07643f88c070f0631040d187f10e81305e60683e8980f001c35e81d90fe2484428e86051882223c69d8c27030a31da3f8c0430c96194c28b85130fe21814603804d0346066c0ca87cb0e2e342c90e910c981b194432280f92855301e6148c3b031630020ecc00703b205848d087f092cb12cc86947f18a26145c3f880430ca2191424885cd0b963104026808f00661f2e35e86bf0336065408d41d9800e07643c1c5c7086a1724a2d925d0dd91d2e2e4949316451d063748d4118c607eea3782a682a310c4063c0f909e503160038151018a07ec06345458cb658420fdc0070ca2171c32285cb03f615140ac851919c60fa4a4784908c1b1af435f806701e248da2a2c6bf0b92125c8698c8718ce06640d286bd033e02fc0218545237248da2a2c6bd0a8a259428e45bd9a4e126c68c45458a26194432285c70b9610cc1f49371092107ee0038993242203e45fe41f5892e513a064cc1b0946308a063c5c9092e434c35e85c70b96322424d84a31916324421892110c0a0fa46048455006a0374a8087450eb61ff40638517191a10640648c530a9614acab08149143e08342ad860d0dae0f1c64940c98f06302406e8035008a02fc0fd8c9319d65ecc63e8c7b053e08440fa8741039231fca3a8c78818f192c35e8c430a3a4d8c62981570a7a06ac2b68c6b26aa16ac0a581b718fe1b9438c40c582a2001c06280c7191203242e385cb08520fa422a85c921b2434c02980bf0c96194435e8c8b099a514c2a28c8d18a6108c2de84852516323c6f385b30e9631aa2dec4550ca2191460484912a0214643a2971f188503262e385cb191210a41f484550c0a4d3460440c7800e171c2e580c7086218141f4845501924d3460d40c98b8e172c21883e90b92434c86c84550c0a02fc8408193269a428c2b08623131e3092063c0bf000e031c328864b017e132c2e38007019210d42e48627017e192c32982330452331c65a82c7053e26f2064c0bf0c9619442e385c9018e132c0648d1883b31ba4a3e40c78c9619442e48d32818b054405f80070c9619442e385c907d607642de80c7018a132c69380c9942a180450940c58b8e172c21883e908aa4d343028045017e309420d80c9181e037c10f80c50326181460287cb18061fbe0a297448f971814602843107d6192c3288517183e428c2958a0f03321342062c0df086218140218c07018a3014996874f0eb61d9c3f740c5980e022c10f80df083603e402280bf009e469c0a9923301fe04246018f1302963044858822d181a302c14f81c9018a07dc3a9c7870ea503263028431017e010c3e58c070116032402d80c30e9e1d6c3b387ef180a013c9198829021230440a58c02819318149088c2101920a5c64b8c0d054a305c6038571034a308a3e5c60507d6192c32886bd03260664602854f09a2308c2978a0e8193181405f8043180e022c064874f0eb61d9c3f78c05009e48cc07f8109024a300a063c3eb086a031c06e80df0f9618146758c0e818f171c2e5843507d211541f58c4f0e8a1d3ca8087cb0c0a33ac60780c7052e0a7c4a58c0c8f97171c2e5843507d202fc32586510f95313e2e385cb086a0fa422a83eb008a02fc3258651269a313c3e5c4cb183a121468a88a3294e08cc11487cb19960a7c65b47efa6c60414601935d0fdd313e302875b0b8e10d42e4862724ba08341178c11181600e4aa1874118061fbe28b8c1e8f97171c2e5843507d2192c32886530996307424288a31a2a26f464d94a68e8310643e545bd8b8e17242e58c8b086218141f48c0908aa00d404380dd01521d143a091b5018a0a5c2de894b18f60a7c8e58c7c8b7b1d6c0228c93083607ec646851718864d8c62985bd18fe052c11087388b7b0c7c63d82a5063a32120fdc41b0f060114aa58c7f28ea31e410d956118a60c7418f8c8503f631ea0ecc3eb02a202fc325865109a6132c2de81d9000e323c28983eb0b8e172c6278d070fdd313e64683eb0d7a314c2a5852b141d1fbe2e48a150b8e284c6498d1b0c06285c18f86ee83b3001c68b81d88e93121467183e883b3001c0a885bd0ca20fac32580bf09a6132c0ec87490a26066435e85470326317c50747498ca2191424887f119b6066469b41d98ca20fac32580bf09a6132c00388a300861914919874903b212443f841d9800e0fac328864b017e))) (q (ReplayFast.packedGroup 6 0x176064805b00ba036c2e385cd18d6041402f81f5185e037c63e931318f2041c17382ef052e089463d81310f0a53fa02fc6bd0192031401386bf291a323c0108c6b000e0f442e3851b00be51d48e7405f81b6032405b8455212e041402d805f000e046c1418c7d01be30bc3148c89077a0f4c9d487cc823710dc06d803d0ca6218c641855d2326061c6498ca71249031606480db000e1af435f85c70b9a322c07080e7185e31f404794bb03ea4c4c63d811b18f2015c0628c9283eb00f42e685cb1869032606480e303ee1d7c3a487330ef6331c62c80e3199a14ac00383bd01ba30c463e864b0e96223c63681050346068419d81f519a91dee41f875f020e5eaa3a4c6bd0e92152a3afc0c901c603740728c8b1872332ca5d86bf03420cc20fbc0c903ee039464580e32832332a0fbc0db243610dc06480e301ba036c6178c7d03ee18a42ae94bb1a36324c6448c53000e0f4435e85c70b9232442a7852f17c64cf45de4741800e0f4499740c98192306c604874128a6068c60080e1183a1ccc3a4c42b21451d060648c1b18121af42e485cb0ebe15243a0842d08161d2460080df2832303a3a4c053181217342e587cb01a6035c01980730e911d7e32586510d7e17242e58733082248e4266914b01021d2688e941e8193301435e83eb0e82300c08087490b1a153c297858d000e0ef41f58c090c960cec0648c01034207d638e81f502cd1d2ea4d80068e93308c6048749034630023a4c741180a302406d80e101be30746078749038e15746128c0300fe057c0b090a3267a30443778c1f162a302a3a4c0df181e30242959419183d1d0660482b982b2036c0e340c5866208cc01e86bd0b92172c15c80c5037253ac853815d0a910cee02d805f067518a625986048c1b001c1e88ca30bce2f02302c5c90b9654aa2aec43919d50cee19d81328ab70ef41f8443d80b604c21dbd63d02610cee3b487d107e1089e2e385c9196507de25b84f283bb08d48b041d98c96194c2e485cd044e082c858831b01f649fa095c6c9104904a6025804919690316325865128be06e426340ab9a6210f468c4007800e02ac06281291a2a03ac0e341298156001c2e385cb19c64302091cb230c1e1d2a062c007018a02ac09181d90252171c2e58749018a001c0558129242230e40958c290c9619442e48c0102fa30b40cc8c3d099a2f148698499186d07660949211025630a40ec8153188e30aa0eccc39187e071c07b869b186104a6095812917f904ae28c94950253171c2e5807b182d048e05580070b8e172c21a83e9024614646069494824f0414a204123800e03140ec80ab0246049c21a8ceb0256010c32586530d7e338409482c912960ca2094c19d032e311430691c2824f10d409585c70b92145c28986e1270230a461d86290a4a08a45f4819d032e30ac6258c2c824702ac0ec8007086a171c09586bf0b92189c114819b065902ae0ec80c5000e1af461780ab086a048c675812b024e4844094851c82571b8c81c4127800e07640628c2f0246171c05584350b92189c63f8c7d1916310c0a585cb0b8e10d41f4804d0086194432285cd045208bc63d8c79211604ac64685130922023c01980ff024e0cec3af412b809231f40738c43006e15442118ce10e824692091c5c70b9602ac21a83e9009a010c32886450b9a145c28c8c8d0246322c248842301d2023c01980ff021204ac629916128b205241068229046631e463d8c7d0072039c9db41238b96171c0558519191e223c6358517191a10d41f484550b9218144b2909919d630243138c8918fe31f43a08185041a012c20c814f0ab502ae0268123086203bc0ee80ab2dde18146049211191e223c63581850a2e32342e4896503ba52ec68d8c9318fe1bbc36c8a32815702ac09181dd1926484435e8c430a3a3414bb1893e83bb10c40778605242202ac63c86bd19ce0774621851d1a0a1e0a0eec605181231f407180ab19ce324c2e489651912106c02585c70b9610c41f484552422323c63c821b0a2e223c6468c6b030a42540a48c530ae206d46484123a90a048c645804d008617342e581dd01ca30240478033021220fc091804d0b9617340218c8b03ba0394604808f006604246298517191a146464785b3297603b435e85c90462432c2148c891a36152c2958bdc83bb02ac63c94bb18f603b40918517191a223c6498c8b084a086c01c804d008617342e581dd1812023c01980ff0212314c0a493b683bb31ec0248517191a324c645842518f2086c01c81dd22be1ffc0fb8c7f0a3215742d98c8e83ef324c63c8c7b007207740e48231219610a48498c8883bb145c646814f18fe08c486584291a360f8c63585c90a32323c23081851411048e6498c8b084a310c0918c0901ca52140ee814b029a31fcbb18c8c83bb02ac63c94bb18f60124649821b0072010c39a875903ba4d5463541dda97631ec02685cd0b96025c1db803318a603fc9db41239886048c0a5814d18fe1ff46464123809a172c2e68043011e00cc07f80e91886322c64980ab18f2086c35e87f101ce31f4a5d8c7b0392301c14b82b918420edc6358c271882048c3ab875d0efe1dec0fb81dd191209742148bd525164bea620cc4318f20c2c84588211905309e0c094e1191d3086a5d86bf0661301ea5d804d0b961734021808f00661af435f945f180e) (q (ReplayFast.packedGroup 6 0x47b246ec6f70605235e43f807100de00fc01e81c724024b0a465c6f71d75221e00b88d72cce23bc038806f007a010403980750cee196c465888703b62304337926111fe23741c382ed11e1237600b806f00ea01cc03892610cde599c47785bf27fe2c9c4728239049e21b446e48ff802e0dc41bd8b27049e2372443c01700de01cc1768017119619dc038806f007a01040398075110e2304337911524c223c614788dd047250544714887802e00f402088f127fe2394a0e888691e3005c471801700820b5c7a486f7125223ac7a1858111c90176182805c91cf0bb414748cf849e442a465c017007e010c36586d311e2410c47348ab8bfe5c62452c141065d226643b88352e31223eb3388ce90ab4654386484b8cee1a7a3afc255072a5702314c07100de01cc03a86f72826071c1c18eca803b164c4389702803319dca004017915616fc314801d007e010c8218929002e254c4a788fd0d922b9c27c801d0da623f443a887310aa20141798915260622640b2858323e9005e3148929008600fc821806f00ea212c4b688ff09ea138445280430c5200fc821807100de006400b888f11961d7c48e817b038e260a447c03d0082076c0528d6a909700744478677088600744259118911f0074221888e9157599c314801d007e010c821892912e6255c221897d111f16045a547ef808e1fba425c58511550ace159832c8f970e3c9d947838c1e240a330c60f2f1a40d42b88eae8c5301cc03a87830b9e18b43e5866112a61e0c4ad86c5003a1b2c038806f007e010c03980750c524db44ac860322de21d441186db22da154490f894e8fe3011c92546618f06256c00e8661132a154442587f12f19212e03880750f06256c33089950ada1544362801d0d962ef436d886510ba20bc437884b227a25fa425c01d22de449c420884b0b1a0e2c1f581f3111d2ef62ff860325b225fa4cac6c5003a00fc02185230afe110c365851f09ee1b0427f896d0b3a446483685750cfa217488d897f10f2564a4c5c8790e5e41fa330c01d0f06256c2c986610cee183c27093c32dc925de19c8eea92b71f2c4ad801d054e0c0c2bf8593088619dc270911912ee13fc8ec881510262014437970312cf1ac48ac47838f06599c4c647838f06599c4be4783acce1e0c3e5801d12ae19dc32e84e127ba1a723c1c041008617fc2f0898d0c0e4db44c544538b322d8200ec453003a1e0c4ae87cb80e200fc02180750f951e0e229801d1332599c4c8807300ea18b44b3803d00822ef44ca88d503b61e0c6b7499588a601cc00e80752cce18b44cc8967177a4db44ca867517822644362865d007a0104125866f051e2524167833928112f06229801d13321b349b68994977b114c485496780e201bc020804300e601d42ff860f0bc24662181c071007e010c03a83028f97162c181c52327ae148200ec45300e201bc0398075003a599c8cc401d88a624a44ae898709c21974037807509ea010c01f904312f2491440491d3100e242c1d084f9003a173c36487cb0bae4b5446a824b06065e74ac04303807e01cc03a89950c4e583c1818e3a925301bc01e804300ea162c336848d123324a424948c98b7e46da44fc2671e89114eb449667127e1a44038806f007e006400b801d008601d4b0083a70ada148c28f857f0b1613dc36086bd038e114c88f960325921bdc379858d20b2195c0bd8239177a227c48c88c902de0df44b34bbd888a470433c8809228243b4409897d131a25cc5d19708964744e49224b158b0644e4ba94967807e00f46f849659d660c2c76e49638d8214824b0cd010aed252e701964b1d0524fe38f911e8f9717fc9b687ca92531124279488f81ae551cabc4825acce24a23afc3870ebd1ffe21f96f68f1f021c06e8c712ed118a62c69451298a18a4041882501ae1e3c3ff858d2c0625e42c789868f1f18a40418825111e1e3a495c0d70d260e8416482c30caa0824a65478f81ae00742c6878f04121034a6584c9089213d23fec5bf0fca1e2c915478f81ae0e8400e80410b1a580cabc82c3047219541258255059e532c8a5873b26da55142ff95210ffa24ac3c2878f119524ae2ce8972911f209406b862901061634a2894c50fff1ffcb5b48258c52020c3f8862901061634b0189670b22261a3ffc92b02f51ff6485859312011fc62c9859f12c51f2e30089948f1f23542cb88cc8f0b4b541bc878e8f07029445e475f849619bc59346298b1a580c02680530c521e0c4b4908d07421d7a3c1c0530b1a580c314805107421e742cd897a8ef7014402786c106611d7e028804d0caa193416646298c521d7c2cf859d12c11d7e0298051009e16342a786c107420cc2314c05300a201342c686932a8e0e84166455d845210bc2f98626813710a4b90409981b200ac014809901364324b1c840a898705dc17f92ee867710aca7942b9856a130c57985f5247507de9de934f264107d6a1e822d03d20be4198411b80f201f4a34909681930384a7e40c58a1a1b0a02ec3091c55015e02b805d18a6036ca07405780ba032406d80070b8e173463480c518c203840738c2b18b2023ca5d931318ae015c62a40c580ba314c06480c50902041c98040c580ba314c06d921b0e81017e02f800680bb031402e80db000e0f4435e921b0a3d031615c805c80bf0f445fd405d8192036c02e81072a2d) (ReplayFast.packedGroup 6 0x25feb168ed480eb00eca5f400f8cba58a2004c017087608cc8d8400588be00243a280a9000a003c03a497d8be648e24bcc145020214bc483947e860716c418143138cd60f9c83181d503ca0c4cba68973802e0f9c28182eb222e02c4249493385f20e94129820312660b324b6c66d2169031686680c492bb5b9490693d492b713fc2b0851c92b3190c32384ca92af357c78e845f1e19254e0528d5c929f014c02785610a95252693886e124c525162d98f1e90a34914920885083ef07240fb4941898a12fc32b493d82fe5262499d603036a0cc2497c01721aa4542494c4930922247621880ef09e50a06341859909f2111414085310b661292487c26703064ce2485c01716b5241e3a887d10186003c1f84901842e0a74a7f48fda9ee523429148fb89fe475247bc07b00f218aa47ac6cf0cf20fbc303882d8bd220b425248ef865e4b3c19548eb802e189458048e781ae1a4c1cd926491cb005c34984070bfa5cc43988205225248d409ec13d0a9d238e21b939891bb00dc01a8d4491af196c36785532e59235633c88350fd6135c94348d3888219e425248cd81ce0452465c4e1248a163c8a088132e11231e32f823b05a609b23c2c6c906f208fc3c291e9075a5b42462c2092af24f3a461c02b005e05ea460cf05075a3baa458c67104a202c4147488f829204ca446c25701aa028243fc4e109ae2d223c1c66f05160a440e681ec88b7005c041919304661baa22cc01701f62c048c986ea860705342948559238e2122174c017009e473203ac03b08be107493940739b9a3e641528f6280df37ac80482a51ee5010e32a848e80830b4cac4403f86123ac201ec39923ad006e179949f28d65c8a00bc017007a23ea00bc03f00de01d400d80430dfa19b427a801700e619bc174803d2cce01044718941118e24cc0ed82d310fd00fe037801b002e01cc02186fd0cde0ba4475845b119900f600b806f00e60bb401f82d70086006c01e804100e33e346c082691e9100fe00d803d00820a2c00b88c1008600fc16a8f8d1c3624746c040438036010cb33801700e201bc01e804100e601d438f862d05da0d1c145830308b2234c44788c111860ce416a860f1ef91166b3380430e3e006c01e8041002e01bc03982ed05160c0c16b8459131a543c4834459803601cc021871f00ea599c316801700de0bb401e804105160c0c16b845900e20d1caf2878288b300f40208f471afe09a47c5430380e601d4316801711c6250447d88c7128a183c22c401b86061be4458804300360e246e1801700de00f402080730c9e239a181c88d060522f637d866f071122c644688dc8037223446e807300e222341a38043002e006c96f82f707321a24a08488d911a010c38f966700e601d41cf91890e32189c321864b0dd21bec44ac50920cd2236021871f002e01bc01e804100e60e9438c82ed0c86193c67e405d80ba3f3c1858e2088b3005c037804100e6097416981db05d23d1a021c459008601c4037803f007a010445e81c7112a22346fa8d510312062c4658eb4912b11644a488bd00e201bc0e38043002e23d401f803d11aa477c16883831bee354c765818b0dee3b52446c459121611644a4807100de071c00b88f5007e010403982ed05aa44546fb892f061255d2443c6f71dc9010e22c807100de01cc0218999121625241a38339038e3baa021c459121611644a48459245e25744c38043007e410c4bc9245101a460c40487912cce264400b88f5293e562c49792e511a9209633187fc88b7599c037803d0082010c03a82d312fa24040ed8d671e7e48bc27a895308be3d0222cc01700de010403988870d0a0bb422c845b0726243c88a882488b7221c22c868508b62096463823b05a6599c4a0801700de01cc176804111f6076c7a488251e7a0e1444a487f89c23d02412c3710dea239222dc459110e24f400b806f00e60bb40209605222a23ec1b8890f20ba460c43d85932f05116600b806f00e60bb4443868507220b5422d824508b258141b8862888b3221c22d824505aa0e44342845911860dcc314d34707691166443845b048a0d2416a96670d0a197c1ba949d27ea1e2c421843f2b4a59a422c84d30c5223bc4ab4629807a010c336848e88b7221c16a8391002e01bc03982ed0d0a00f4020845b0cde581488a828f06e2209411c864f1252196c39692bb2f41116e22d888705aa0e4400b806f00e60bb4342888f11862314314888d11ae256443f488d8cb600fc02080431e7a38547c183090ba64daa314c38110fd116e037807300e201d422d838306fe504a22dc65f110e08ec16a801700de01cc1768685007a0104021888d1e7a3e346b98f83197e22c40ed85d32b2e10fc22d88fd0cda18a424948b1802e01bc03982ed110e0b5444683911f020e5c412488d910e0b541c8801700de01cc1769667007e00f4446894f104a256c458488d910e0b541c8801700de01cc176803f007a23dc446895b92b2386c6c0917502fa0d6c747495980e201bc01f803d0dee071c909835b1cf5253e44382d50722562c3c897a09253196c1c8868522d64414893491d831221fa48ac17d1d1d240e2308f9c91ff0c2c1848d8291e30bcc99f48ef910e08ec34288fd122a48ac1c9917f0f152396b33825d002e00f4020804323be23ec4a0866303b61ff479e8f491ace3cfc21f86f708b6)))) (q (q (ReplayFast.packedGroup 6 0xd42683c5830b26341c43988050f6a415452c838f02de0ddcb0e8ac69a0f00341c7905514b1341638789ac9a0317fc303936d151933aeb018a4099c30ddc4d64cdf852e0b9c8aa4cdb852e333c917858b05ce0b547ca87151f71333e2c189ac999b1b0c28d83d1000d332e665838b1999332e4798cca999b299c6668389199d1aae1f786ab1011333e6668a5906ee0e9438f8fe8999b42cc665ca8514f62c562c784db16291e1617987849993180496a436985fe05dc1b44cc79c520c247ac4cc5ab7a29d265bc95f09c22622514c23b14510aa633b823f05ae0e3c1ba949d05524d0c42195fe996b4624bd486ea996701fc9534ca78cca43f2651c41f07ad326ea6583a10caa325e60682032af1321e2b7872c97d70bcc464456f841215ba5ebc38f0e12417c9794bc78ac20a9a594c231045a0a2a586c10316512b1e2c19570932f110c33b91f32f2221da475c71f288d1ff633c84db190d18de31b86352dad1fb616b82d3155d1f0e2e386c28af70ffc2c99284876f08ec22196570cca1e54a92400d8b260ffc385870d223641aa005c21127221d3c060800b001a0eda2b7c68b0bfa100c06b83a1059a095c1298c4b006604ecb1244bd888616142ba428187fe1fe43f683ef050112ae30c86ea87ff164c43c9782855308fc33b82d72d7e5692151c71f26e508062c6820127c2163410085910b1e55ecb018bc7158e2df482a93730e5a1c7c5eb966b161908062c98201173a12f4100858f0b262fac82a872d071a091416a8a3502de0ddc3e183b4840312f410085930b2246f45c082d520aa2d341c682a9054647c2154cb8120aa2d341bb8a1885471ed41aa85910b2605bc50c4201897a164c2c7858d0ade0a5c5448baf0cba138422185810cf62e2c16a96691086080412e823b132e0b9c3f28cbf19b21bdc6674201852e2a245d784e10cba2e2cb3488450fc25cfc05184430b0211941e882d50cf60aa420183ff0d16590454182a309ea1ff410085f9046618743908fb085472a0c5d784e10cba2e2cb3488450fc25cfc05184430b0211941e887b5100a059c06782a32732133432a845118961b0c27b857b02ca442c5ab949f162d0a8e0678b8b0cba1384b34884505aa19ec2558cd91b9e20e412282a316ae0e5c7cd44ab97160b540b3866f11d6195c14884ab0dee240a475c24f11d51ff627a82ed1f62240c66486f710721bccb8b456f897a16342c98167052e2a242c782a907fe1a2cb2090c517822e2c16a8c9701060bb43fe856f150619c485b88eb91d62d5a3fec34502be4a7a2b7c58f0b262e2c09c856f261a2c5c32f87fd0bf20cbc2ff83970fbe2d5a3fec5f3248515be2c785931716265c32f823b04ba0b5433d85cf193617e48638b170ffa543c0ed856f1e861bdc7a44c9b8bfe479c58b4c9797160b5403e82010bf208cc30e856d0e423edc2d6858b1f793236bbd8c4a97b341c4a6b40b9a96e02e256ccfbb0dee3e2a4cbc383144523ae1c68a2306ee2c5c398c3b523b64172154d6530d1617f40f98a890e6211245e084d1098e02fc5c584d30bfe23ac11c82a88e630a5c39896530d1617f411482c52c82265ca768c0c932f131c21c93c08e631a2c39882c52c820baa154c2d50cf60aa488086a491d7059c32b866d274512f62c885930b1e16344cb8ad90d16590425e8acf2246101c0a082070e6230842a744bd8d1659049b6903d041244f420183a11256035cabc84bd099a092c4754ad98b22164c8de896915920e840a0903d04121a34971840518960344b67499795b22fac4cb83fd17b11ca602487291779321e2da96710d393216922816f2ad91dd6052816f0eea0d5a63dc2d32ba500b6096802d03d131de17583ce98e3110c88c4c6d8cfa47ca634c66920c625ce0f289730a35319e430910f2211319635c835698c71e44135490180720124a2489008f5f051c5fe87af10b5241633386fb0dc6498a3f4c15b249d10f608291b50ec610f448241d98daa0fbc33f859b088a13e43f484a4802f005c0ec4c61802e46ba62ec017232d316600b919a98af005cbbe4c45802e311262ac0172be52f4600b8bd0924f005c4934c4f802e5bca625c0172691310600b965a987b005cae74c39802e456a61bc017234d30d600b951a9603005c5804c31802e51da617c017235130b600b92969857005c94a4c29802e4f32613c0172675308600b9234983f005c91b4c1b802e48ca1e6c0170799305e00b91ac9053005c4144c11802e462a606c0172251302e00b911685d7005c1754c07802e42c2019c0170065020e00b808297d31a145f44903980e240c7d6845f1f41240e2318902980f35ec6bc845d1aed30166c882651eb90ff600b83fc98070b2ca52420b8d221a2410543a3a23e0e8a600c017086e46125fec147026113a624e85af09d2413ca6b4bfb872241a24ccc67b13310c0e2118302857352ec15c4bf380725e625f4c6d32ad504ae331812a931b196c4c648e58b4a2392469c4d711a5232e2c088ca819301140644bd588724bb23d4c3790f5120ae326882a978b17345f94bc18892518225ec693097924ce3488932927b040c49e455b882a156a446c45111192ef610794fe8a0b1414b764b5b81ba5da24a7c4ff129d2c9e1be96069333197c9fe49958c9a5bc24c8c2532b75263633a916a930f19e4b2446b38d8e1aca4c1c65f2805) (q (ReplayFast.packedGroup 6 0x2fb63038bec8d4f2e943078ba28d4b10c481c462f8d4e18bc352503981ea40e251dc435078a026c30c840a9233246427a47ed8fda28ec16a8a5ea12b1a34b20509389ae2de2680cabb1a022afa846c0df1b69422e8458a5f09ae2982845c2d30fda135c558508180a610a4041507189be13945b64b3b84ca2cea835c0df01c6350a834d68d2021417e93e84090796148282cd60301b1413e02680d92c620baa81cd4512a15404653282d315693f7e07a84f48f5f04143d74d07878a00ca682cd071a093f062b6852510924bfc9b14fbb885a14fc0ab856c819303243b44f79808e039c9254f678c8a19442474f638dc243ea3aac49b29621d542ad4f4f9ec63de410b8f4e9ec7086410e8f429ebf3d8c7af821f04223d9a7afcf631ebe08547be4f638426088410e8f62899f06ac2a343f78a564d7426783f69f434af40194f7b9ef63f5c34d8fde974b138426d8ba488cf028c2334f9d8d1659046134da594a6272c4cf83751399366e0bf81831a8935c68f78dfa80170a7c0054979882e12644bc4b6796ce029a602cc051ae2369422e8d9a9ae3117c230901083cb1c7c0f286fb0c863e82602d00d1b42118c81441e5980a057c6b8871f1f3a4fcc7d086430c9e193432586892d6607940e38ca900f6019c07586e901421584284840f0d860f3c6254fa18e2e069438c4f9d87a2001c602815f1ae21c7c28986e9086a4e9490c81c7074a019c07891890e324974327864d07c202846254f739b9e126c7d44de19006127424c8de09ae31c7c0cc938c980b1c7c37683a50e36462438c86912436067c542c07911dd24567d88da11bca3ffc4968a8480e301c46b88c0483eb24546c041e58bba1b9c8ce80eb00ce5acc2e385e30fd24dcc1d28dc30332067c327864d03ea02840f282eb0a3d168e34785a32f1d3d762c885532bd53d6692289f49e8b16044f84f4187ba00ca79fc623085e434cad64f0d93fa27dc4fa88cb13e13aee4e089bb137a26fc42889c49d633cc40c08e089d5f13e492a97529317262c2294ea998b25d5271fc65d106a1f8c23297270d39242e0af80f9121538ee12585c70cd6195a715c68d259138a627f855f0a3d1ad627084430d46211440286b5107131760268c5c9c43580c3904dfd839a07a2093c423024d37ce360851a9be3194432584ca9bd7025c04e82c89bcf052c184924c9bbb11fc07a843102b253dc1ed9467010600ac0f38ddc9b9b03d421894dc94e710e42794827856a48ea398c8710e1d198e1c683730e6109c6349976a825708fc179866303b629cc09592d52112209c1ab879502fa09c26c7cf0908c635726c2c6450df5344e3818d771a2535ae27c8d6a9aff167450d4d798b3a2b2a642c245190934762708d1c9aef164c2c78a829adf06ec0df80d70b5535b627089ea9ad705bcab696fe99c313846704d678b1e2d5a6acc0ed01053546bbd817a8bb7176c9fc4d4b9a9636141848d6c9a9f35446d18d4b0302353a6a8cd511d56062c6f94d5182fa061471f4d418ac213fc4c0924f2322152c2d28bfe9a77013c028832e9a6f50940e281bf01d6020a34bc809101a1f8c3c8918308d657e434b95fa9a67014411480829a63164c520887322dd34be28a93f69a5b21dcbc14d1d89f227aa68bc1cf03dd34560c48e049a27167453f4d0da086026c47d4d078b2616745894d05963e163c58b489f9b1e227c13182691af9227e44f8d6c9a07356477681891bf9340626b8ac499ff16ac0d1895899d7281426b8a1099c3135c53c4cdf91a20de4b524c6584d22cee2e988d090ff21fc59f84db16752b1e7478ea90d363aba548c0d700b1299e1be8a66951f19dc6384a8585421e3a540c16f2dc529ee93886670dda142428986c32b36073c2f14a738cc6426a533c23f0cca21b252cc67d223129063da880502de2b1c2bb863f18c923464688a84935b138498448d1935a299c53d8a5911a20e2c5478a9107fe446c2c98d0715024914539839b1482336e9ff8ccf86e25dba53dca7b14cd332e2ff86ee951b1614b7148d194ce234452c8a7b951e341454848d1935a2a3c5488ccb14ce0e4482a8a4115022344981887302ca333a468ca8f1522234482a8a8114ce44241c88a7b148215bc6368a8c9997332c9818165135a2a3c548905515021b4c2ce870b10e6333e4028ccf23e9332e5208a8f15220bdc4d688d11996505c8338a81185a0dbc0b28be9199f160c5424ccb935a194c68190610dee2a142c18cfe95b315fcb714a8f950a299c6658cdb14b2337c5208ccf0e3e0b9c54782d5073e34349d08a8d0c46181cb178ad899bf336c52c8255073a332c66f8ccf26062e44830871f0dee188c54781991a023cba66fccdb229e296266dcd1319be333c66d4cdf871a33aa66dccdb0b2255ec53d4cdb99be344c6708a81119629cc66d8a41074e162c8014cdb9502337c4658cdb14e53386665960114820b9c16a8fb90dee33847c44d1399be333c686c58d0b4e16a45408a7b0aa65d4c8a0881320ca26b266fcccb0e3e2a3a665d11f1482299c6658a8f19be29641cc918905ce188c6868a8c99bf447c5208a67071a0e9466f4ccb874a299c88f8a4119be299c88f8a41071a296482a89ad19962a02686c60705aa3f02682cd0d1a0a2a12687c4430af9343654089ad1a0e2a12682c38f0da6165c3858873100a3412685c2f306e6) (ReplayFast.packedGroup 6 0x4084b04871f25923ba28cbd0bf0222144c284828b1c3e510c38f8e47232b02049cd50bf8dee0442789d0bf18fe3c4c62151938b923c3a6acc2331ab1462e6af81831d0535766ae818b1e3935ae5b68b311ad62e0a088d57b022146160b194790ad945fe6fc8d5503163b928bcd4531be145d6224958c9dc33b8477d83a91ddd45c616a838d06ee3e028afced522be37da861c0b101665442853c56b249d428e2708b70a11b4d7c9b3504f8c8a194c1494fbb9aba060c7404f21a6be473a77bc11906b65b7a088c71f022255da6fac5c71e1d36c60968981004e0364b454d63a33a44e25e6cba3179a2e8c26b8bb09a231914329829097731234353893b1b723c825cbd511016d2c8632392b49617190cb6546a78d4e2c2c6a2818f1c05214e36388531a212c2e0c695f11abd1a9e6ab95f11bf519ae77b8e070312358a308c60f0c0e2ee2088c11102ba121e0968107021d044608882cb0e221c5402f866b05060a2413d8287296e195c05b9063090e2e5c59086a70a42486c28196eb18161844b4589331cd11846165972f211618445858e7b1a721a6c6fa4d39a11a3a1c0c08f2e8d4f19ac144811100be1c443534b21a4f636c2353d7612d0d19ae02f811105965cbc38897610cde486c35396871a7249eca7d905f2cee49e45908fbb262a19aa69cc1110e22017cbb0866f2d0e1a9c165921b273a34e493190fb248609e432b97352d1534e6088871100be5d8433796870d4e0b2c90d972f16423eec21993670ada01f49af8d392d153eee337805f0e22123429085012d16428c69cc66f22a20a3c964825101b12c8608897610cde1a9c13e8ee90e22017cb4382cb24361c54b4582b501a22c84bb1832e9643258c82785208d4f0b2c90d866f2e5e1c5412e81571f7606ac586856d211606d4b3b808108663d544b1848d21660ca4861828f1dd20a5c3538b211a7136e667584e109b6280269ccd630f1e36e2590ce071ac605f474346a78d4e2c8449dcd3912752c865908e008cd719ac2f1828f26ce0f841288c4aa14709e4b0c86569e2f10b42074ed9a6ce1232590ce8102fa3572088cb212ec20e94165921b02223b62787c15d249d3ba697895630ad92c861d28b210596486c7674b2182ae15b484596031eaa558c5904ed9a1fa0702088c09102f60444767d6032d3d3b168b588c307d1177e13d84870bbd36c6b05967721464322587cee9211a37d48538ec502962c3c34d8f0f1e2e117403a4b0f9d9e3b6476b8db1007e128c587516b8ce21242590d17722f24772587cb21161d457e0c58d52a2bb062c6b1492f85f224ba8adced7075a3c028a7d5352bde453a7bacc0d09953cf679e8f75061238528aac39925f128e616b82d514714546323963ea29f1404290514d8e5a1804599513d8d921754b7a881ea273580c1d288ee9643181c3078b20a2032e94153466385aa198a845c15728f205042b64c7798ee00ca781c7b31dc13adeb3886a2961b1b84a74403b807600e475b40739bea0b0c3538d0100e6422c8344b0ba11a37d48538b0b0d363c0c1d68b0c96173b6401f8b0a9eab055ca74856d010210cc75c94e7074a073c1944e1f8dc244026facf211dc23bec76883ad17290a6e12f829b0f1d25964b28df51bf20c146fd4e0f9c1e387c71383091ea93c4e0a58f12807f37dc01f8ec89c1f387c18383051c1d2c2e5f684db1616183c58741f783ee38027a6c1e315f6322a70fcf4d1c3e0c2c7e34dc1809601240228dc0a25309f494086c2a21b09f4173510188764572859d2631e8f10ec3154d49806e00ec01a8d489c8f539c9af90b29bff0c5c3618653221937b629d82cb21552fe65fc8ded028e37e257dd6c109b62bea5cbc43b0c5a54fc03e910e972b44045ca8b968ebb4de4ada47478c4a44a2308c6231ea218447be84df9ea23d1a056c5c90c465212002c0ad1bfe37b46a28df9083a0012056cbf9024a1d743a38e47083a137c0568d5a9c8f1fbc78980491c8d426684c80e701c63572894c2cb22e215b2845cabb05aa422a673c43712313266bc98ce711a1303e003828b181e330466b8c65193144762f186430e393c0e781869b1df5445e26d84e116d1443e2169224a21b0b2488e50c58bba178486289589cd316a4a2f4e2f9c5e311c7344ee98c46426c3088ee8a203183c8fd50fd81d2023c82c4ec59daa1a6c7974eb9a87a510c8684e499c92311c6fb41f79d8a3b8474081f71d7118ae3158623045e59b2865ced11dc20ebc77750c78d1e1334858c4c9089e1032846d0b11c0137268468dc89d7b536c9d090d30a9d177e1e88007050e0a2413d85df2982195a586cebd161a3a1a846c0e721193d4610f8217043a3d7c7a850c5a9ce00c40e593649e8f3d7c7a34d179a2e07bc859c5cd0d853d7e10694451ebd3d1e10c82211e8d42c66fb869b1c0d429e764869b1dd1428e1e48408a13708641108ebca0434cf411596c529cd3ad60288225010525964b2830706123ad2267c4cf0a954066129824b03d1392e0728d648d4f1a9c5f6cbed054d2fe60a581451c95185620e83d6800b051c00246118c2a18443058bf89ab301346ac44e380a2020a20dc4e3205e106c80c44e3884a105c81044dd89ce138c26e8ba0a133354c0728ed09b6b36c406e8d529a8736d407280e11a8536d66ae80dd1b6940e6110841b1e253726998932b1b91))) (q (ReplayFast.packedGroup 6 0x2840d887190c861bea774c1990141377e6ef94af1ed9396e0c681811cfd384e34d900c9c1719c413d8656860b05140a58e5a856b0ad470983051c15307e35f86bd183d3ac67588e889d9f19c48b58513091d36460be817f1b213b06aeb87189cf3462422b4e738ce20a42722ce791cae1a6c7394e3d8ce209341474e379db23c3a050c005245e0282522ca5307062912707d7750e3137b6326864301f203c46f641c983921ca26fbcfb11ee23f647398de5161f037c5874ded9c1e4aca6e5d09316d93706a6686ea860f0c1c78e4cb5a3163bca050c005014232d23e1c7c3288617841169280996b32d437e4d859b0236a434d8da088af447c47740a1814236148ca82cb08ad36c603680690ad936166c280a1000a300c1e7977f27393616050938a96cf2d9c70d4cb58c86370a5b3ce450d3638f2050c0a10a2a028400287b28fdb40a47de869b20691ece0ae8d85249d0c1e1838e0089bb0a0caec445b8d224b2222bc005273d0f8683485810fd90efe9148f30853b39cc71e8b671b41082e680887f048a0efa050c0a1000a4b741c440a1800a447c9f9856b0ad20284026945f037206d438c86430c9e082c041845b185e0a3c11786ea841700149f991891e2e1c64326864f0c86447ca2f804d00f203b4065828f04160a7437388ee853b1bac19882fb289a0be462583e118ed02866d880a1196a0e9414e43bf9a0221fc57d8bcd2e4a196c3dc913d21da107422b83bf24e50a762b585691a661b9c00293f3223e1b5c38c91892dd6190c78b808308b6083411786fb0a2600ec6e084ed053a50a47838dc91e06380214ec4dd1a022bec01f82d520e256bc7b587b3053a3b026d8c0a12435358e71b8d9d02fa3a9265ac0052436358a1e7d0a51db502866d8940d0dce00140338079074a4fcc38c9189196a193c3268f1724e2142428986c3079e4a946258287014136c600281e51ac70e9437587190376190c325935b0a121bea673cce70a12144c7b386c29aa704b49278027212e392261fc44922910016abd800498333b2c6a981891bed304630089ae977311243368490961f051c0054747a69a372a021c6490085168682c81bc850b11340504157a0c60a148a440739c3e540a002c15700e61c7c00282cb2a2e52ac90d8dec82af1c7c0398005059602f42d0871527fe0b2c84b80bd089a545ca55921b0376055c2b684330dee19b4245418f830e063c6a6407380e6145c28a871f183212343a380731302057484e871f05962c3c0df83a71b612c3e039815d0e3e465416587470a1a04b408690a11302358a3a3c71f180601cc286815d025a043485089810a2a145c0028715232a2c34787802d0bc21d1c9ca8db91276349a3a3c71f059646741954285a87a20aa12dd36d1275073e9d0913880e71c7c03980050b164ffc33682cb07120a14b978433092215b40348c1119cd01ce38f918500e63ba4587871f180600143a38f0d0e260e7c0e78db91b4a3bba0e7c6a7039e171c05640738e3e461412d93a1232e3ba4587871f180600143a393a11d9e055c7aa856d21f63d342198bb90a1230fc6b881a726b201ca61fcdb9187d3b3e1658ece9dd31c7c9c54b0f8dee1c7c165921b180600143a390990dea0e248c2805f04b60e7c9d091971e2e44cc1af8179229e454c06c969f1eaa4d9c88e8b0e84b71c7c1658c03000a1d1c8c2921b04b61bdc77481af1e1b35c46dc90cb1e193ba638f825b0de61bdc28491850e221c548ca8ee9035605ac79dc6c305ee5a1a774c71f0596486c8c28c031ae25a2c6dc8f55187d096e38f82cb2436461438a91951806001412d86a72a3e36e40f88c3e84b700141c4871f00be1c5438882cb24361bd412d850b20cd096e02f89630a421404774825906de5bac12d82ea9dd30d84a9a86569db31914328848a9d070eb47654e498c8a19442494e0f8a264e1a6f6c3a5038134e673d869b1a71366e6058f4118ed339e02f8ed8987f3b8470789cc8b7b50e41b48fa089bf0b5416989a286c750f49408328861705fc741430783023a0215acf3d06160c1c79d428b8c02428a105c1cb04150a16673848c84370a148ff4111871a21fa04ac4df1ea23cec10d8f7c800b04442c58107000a044438f82cb016e025412890bf232a144c28486f30cae1a443448ee9232e42cc723828c84eb16f461f427380f2391a002c1110a1240842e48689214209d49d0800506c6073e3799686800b04442c590bf02221454810927b0e3e4e046b882750ada055c0b191950a1242842898c030de63c34002907325e10016a7d825d16420a2c84c82912196073c1288db929ce5ddc1398403006603fc72482db000909d685f8111204249ec38f856d02c64e0434485c90e2a366c85b827518060ad408c86f32d0e52f478694391f3a36e477042758e2a49ec2b681630a12428434485c90a2619c485e8275091e4a946f69278a17b19c434494fb0b92195449742b59b36408493d871f0ada055c9c0868925e24b2485e85fd056a5a2a85bc111217e1454810927b0e3e4e046b885c90d121bccab996869b371c5485f8111204249ec38f856d02c64e0434485c90a2a2c84379858b216e5a1c6018d711e1a50a42d48db89ae335c46cd96851bdd408638f8111217e46548108513232e510c3c196031dd1408681091978dc24e72810d197217e044438885130a12) (q (ReplayFast.packedGroup 6 0x4e4c7ef8561036504f62d3928f0e2e190c79e404587c2011418287b30ac2157c27f866124361c8403380eb0b4e464c6d18f0f0a72172c60d840b027919862b080ad9bea02b47874305808a0f8421b83052a6e5294276806701de16940de81090ae3306c787453d81a6249a182c04501b3145c7248f0e808b198406c83e1060a157ca9b8563038e01e406d80eb0ac2157c2b184ff24e21bec29092d70c86026c22b8f3916ce1c5c6dc859f1f82011429e85f7127639c2182c66101b2158427f83e108aa4f1452d921b00f2036c96b8f390fda2b1c6c28b67011202a43a2875b26aa0c140a58571033e3dea52dd53d0cc3296c06c855f09fe48bc37d86430e2e19842d284c68e2f169c38b44c7a4e21bec29094c10c86026c263466187c2157c2b080d914b648bc4a584ff0aa2167c6dc92710df614841f4864900562a146af9429201627f44ff866113f1357e0dc8f34950b0f8406c8a5b245e1bec3378a85117a0e6c82c4a5b87c203642af84ff245e13b427a85a501de017c191c3230d8503662b08a5b01b133f62d284c90a7e06f206cc3e10ac2036490d872101d6169c67e908691e7160c2c28abe81b303642b083e1129636e447985510e42169c67e9429274227cc4f889fd13ee27ec2c8865d0b02181c3fe4cfd8ac20e9439040d987c223cc2b0805f09fe12349d39387278a036490d872100f25a4c37a908d19f903661f088f309fe4f142b0805f20a24e1c39085a72c061c741cf86c30dea124422680d900f20e249af915091e7157c6af85a511e63db427a80ef2c4123ce2b084eb243606ce6bb84b30e42169447981b3295135de2d281bd0a7e55f43904d5f8ac237848359038950b06ec29e81c087c32a141f08195035a025c6af943129a252ac13d8289050e157c2b0805f20c636dc85a84ad1aed36de835900b079d357ea1883e1034e06545428d5e87c32a141f0922f0df60a24acc43e1950a48bc93886fb0c8619143238db707c2169426843e1950a48bc93886fb0c8a36dc1f08193033252a26dbc4ff01363c3c29043e1950a1bec3228f0f07c135de31183ce87c3157c5429271245e13fc29083e909da1bec33786431aee230c798835b21ee0f826afc3bf202d2f666db8e031c9e357c5ec8848a0b335dc1f09013205135de7d88fbd1aee36e2460c8c11db52a1682c81af035a069c04b8a8520e31584390506b81de5cba542c8f32c064e8454280d885170e1c1455059a0a2058484e9051032e06640c984ff0ac2148475e87208a7313247af8538a0a3158481cd6650e413d7e328864b09990a2e145817a812b3d7c04a4117822e43d277bc5610e421c4c37a8ef6a06f19c48a88492a06b164c2c88ac88b3f167c2c88593143140ae4ff89f3204316644fb459f9456167c50850139a9a0b5468040df9db636ec06f829c9c27404c7098fa2a02f38246238e509c17382c84b500fa05a40dc7df4da38d7e3c3a6bbcd810316386a40ec81d0bad344e6898d77151536666cc90271b46117c807500d8dc24b5a805c62d0c4601e411493b901b13b9e4f0966b139d1f7e32d87de9a4b456c7734cd59a4a335434d8d3ca00b058c333908f068d2eee986859d0b1e2fc2308c61117753fde2e585c90ca2192cbb84f33976e16745d440738dea5344a55847900e609ec71590b528bd255e7fe90051f2d028605089569b333ccc6cc845d1b3d3cce23084632015363e7998ed70d363c7a050c0a11b1d3e8662583289cb73cb474281851ac1390696582c30d1a08a4828862a81fb0b5416b8a3c80df03f40374de385c60b84041432383820c8c0de40459c723f5c7538de32056405c0a58103008a40e26f7cd7f1456163c5114d7f8b2635fa185d3711a9d061e720830b1c06061c6f7430b9c82396c1854e419bf6396c7794e199c32390434d8e389f3b3e247fb869b1fe13df67968e85030238127b8c44912b2122a6e5ca5f14c649145324d4da22e372a698c5831a6135164dd85811381252e4a58d451a9a062c6f74d45830a06046a24d5d9aba380269cc4512a250c1e69c830683cf079c9d54f6d81f252927b5d3c90d453d5632d865f11a13d464f884e113ed3d36866832a982330444684bbfab623cc25ddcbbf17753d0632a81d318153cf621d95ad0c453ce63f68d85030a2b1a6f0c0f92e5d23e621d90ee9007378447c88029e5f03840738dce9e1b4d440de4f079e5e45747034f03a73a0f3a774c0e301ca3ec26d4d01308be36a2760c21904263ce26dad06b1b69383e8f1931880df515c041400580de00149b94d5b886e1232050c46108ba356a037c06f2862028215ac2b51e79115e219809b2982132a037c06f230a001405081b1231206ac037919508ad37960f189cc9ad7311c70d406f800a01bc2d48d43a45e13b2037c005014206c403786e703561f0e8c497a708ad0a7676d8dbb1ca2002c763428b820e0462037c06f014206c4145800501221c64325829d02323b0444a817a853b024438c864b26ce046408b958702f50a2e03780a1000a06c4707406f814201bc048800503621c6432581192b324b940bd406f814206bc774800503621c6432586430b52462488f81ab0dd63c0c28485130f861b0c37582f106661bf41b8835f0712097418b8d4300de36e414e406f9e46340443f8bcd15f655d4122806f051635aa14ecde51b42021c14e4f03800a) (ReplayFast.packedGroup 6 0x446c43c8ae69c1b160c7a24e0585e60dccb4a4e0386ea581a6dbc6772dc536be529930f148d36b61bd8aec9b4749145754d979b2e3cc26adcf251e5a16c478e49459ab625126cdc07f26950ebe126803287570ebc1d583a91d910ebe76f83af1d99365e79585b31e4536562d98d5fab7e3bf24a2c9451e4d356e2d685af1e35346639d8b5e99fb3a7c718817d1b29323624a968698ef25fc28a8e5a983b169cb4881410d1244e260dcead1b4e05f47214bf38162366a5e6c58114152e9e2c28a7096b716145db4a49976e0294545497f9c0a35840be8e84922b367c71c817d1d4d241e6d6829f1c2123e618482651491118e4bf8ee488bb001c231845d183923760a0874d87420cba308c6cb071e0bccb5190468b47058c8b245a1a2a20a3c1288c768a7f401c1d68fe08a7b36bc14f8e528a7310cc6ad4505800e108420a8d18898f07fc19744b1a30654721acc04d00a6132219ac71f22410abe646832a83ef0e7cb4d40cd819a4b2a071c38d2e490356520838f10e60032050d76d03d9011602280d50b92171c00383d101c650642b088f903ee0abc37b8ed909ba324c0508610855f041c9c741f78e423252071c0d5008a038c0838b5a81c7011421b82af2731035607181f701aa0cd42d284c6866b07dc06a80452832158c27f85610abe038c37a87210b461a3ca6d86c31e1e0f7c77b89632bfa0fa4b008cfd221a356487d40d583ee169407184ff0a2607dc28283350962013406a8926866b15842b1804505ce459412e910d03ee157c27f86f90a261d3437b92630a0a162c26e85152832038c36190410a7a4b647918e4b09920cd429f8bf906420d645f68f36898f48bc27f855f0f66131a258c6930a72132426686c100a6114449343598b4212c20fbc1f70b4e241a0fbcba7122a01141ac84dd1e1e237427f86c312c650642b185610abe038c12e838704fa45949d5809b29823b14a54894b064a36e40fb491589fe241c36180450ac223e49d088dd0466245480690051e1e258c98a835909ba50640718ef7129636e45d3825d064207da5d3c045120e2d6eb0082e6922b5cdc37d4359920e3c3c46e84ff0d86258c820804501c60f74336835907be12442268c4a920f0114a0c88dd0ac2038c390922f09ba1ecc6db48dd8a2601142af856109fe1be43a692630b161bdca0c80e31e4644045e6860f1e6d1d36119955d2252178a327c68d2d0d18b6a80874d16b512c67918ec71d7e13945f944ad88923b3a1acc6912f8a4e1a18ac3150bbe136c5d343358b4a380a071c045086e24249cc8449028219b407194db055f41c491740e381f6357c02a82ed05ce08c413b821b2a7a12c425684b50193153c3608b1d0379015615782bb0cad011602286f700aa0324892953d1929032602280550a2619142e485611e79015602286f7008a0154071856109fe144c06481991e8e064c2a792c5023217bc37c96de827b40d456240c9808a145428984ff0ac201540b080e308761494a9e9371038e01e407588f7027a4b5c361858b0df2178c9408279183609743f6814101920cd40d289151c82404a19ac43b0a9e368c2f785f3125a0b1c809431589c2177a17ec767109103267bf8fb11cae386c6e78fa31a9a2bec0a28849066a0322105c2fd071107d67198d9702fa3a82037c1f51c35015602a806f09fe4b1404893d880df011407185610a263d1c02280e30ac613fc02a843b258a082c37c81192d0e05ec327868b003e025c276806f0711082e2c5804480ab2374071843b008a158428a85ff06e2391493784ff0a2605042c594d10376372467e80550df218ac1c586c305e2241c1ac85e31c1a18b403c820d045202f4aef90a90ce60c546fb8bf904153916071843b008a158428a81410ac63a247048e5124023f02709c5a7251d382e07794a4920f08bc143928081c7241ca9e80e29b47167c6d140e3920e011446e85130a4a050421b851524de038c72849078282241a563c17d158d241e483937111ba0f3a483c8dd1c8a011c2b080450a4a361401a85130a2a2d9c0a288491dd2384c3b48763120e083486e8094920f382c39548dd8dee011210fc849120e1da2071c8dd008e35947048f371db63c440a28849043e038c7b74e0ba9fa10848174e03a39213226fac00707a24e4c72484ec9b6f0efc6dc8f229b47390c7e08e769aef312c1954c458342311262ac25318a9357e112911298f7197c63d42a98cba0aa26aac10d24a12e461ca8b90841f083c9924c39828a4ed2614d1791ebd306e37394c88b47113c2d14a85841e556a52dc22d03d1079e31081e68a0b113c28244698cba11a2416c67b2575116621b84588fdb1694b7e46c58d8a4cca38bc3a11871198633f882c8bbf2f4c26b8bb68b433bac8fb8e0887c33acc1328d548367172420540239852008cacd4073a96e382a022c04503660f84a61807287c301cc92880270ac22604857872128f6169cabd85a083670114039805f0ac213fc39085210b4e1b0c18a908b1d7901ce82a88bc808b011403987b2808b01149b881b2860b48bca6841b3836615842af84ff00e6011491792710df61484144956700f24b5c1e741b3808a13fc2b28520815b52ac13d84ac80e701149b881b30ac202b42b087210b4e157c27f852100be0c1487e94ab00e61a3c2ef43058ac21c849b89664836701149b883e1086e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3149b891bd095619661b886588957058406293712a7a243c675890f06165b0443f850906f61b0c19087c288af486c9b88197034a37b49ff858b17820dc478791bd08ad099e8de8c1a83e346f441b84ab0dfe4b6c28a81f104cd20de84886268f8737647e68e631f122c3c7b44059aa7a01621d4c6c326ce1424249436f8c961ccc26842a18a124b12089cea70ca6044a0c1d0031f720eb47ee41139d4e1afc1b74059a43603ac03d80590226060c9d090c68307016490d81131fee019c0c18ea703264be20c1c2a100b2486c0758113203e5644a508ff726e250640c188c32c9a0d9634596868307407c15a818306e23b4c37d851518350ad668c8d7923760b54b8342a1a4360164089959129423fdc075806700f201ec9b8941902c22c341508ea7032605e41b28d7923760b5415a835f1e1e1bdc9b38ce712063cca15ac11928720bac61a9431218a341472382b48543044c90d941902c22c3402c94a11fee03ac9b8825905420ea41b88f0f0cb31bdc22bcd4f1da50ea64ab8f7b1f3a0ea419fcb3117260e4c55a42a19a3237bc6bc91bb071a0b5478795f68227001490d80eb00ce506402c81130542064c19f817918ae115c2efd439099b0bac833433fa37a230ca698fbf100614fc5bc42a18226486c033807900f601640b08d37054246f469f8ea68543486c16580eb26e250641508371237a48bc375940d117a142428a86c3064a0b0c7698cfd122a21fc6a6838f0bbd0a868de818284cf243c44f8ce08307099c7df8de9200e3ab47fc8da70542060c3c74113a436019c03c93712832016419f91bd0226064c0bc8c5706cb0d9422bc35f06550d969ff943905d61b0c1b284572aee547c0f884c888af4ffc37982910999044e90d807900f601640b08d37226a0dc437b86f51302044c1858ed2867f486ca0c8161161a019c9b8805908ae059419f86f70dea46f4bb689571ef6335478781192d0e3864ad186730cb228ac4fb838f13cd19662b883ad1afa062c7dc457197062e4c5468b6c867f064c90d82cb2832058458686d726e24ffc8de89571f3a3dec7a683a91a9a0cfa266c1e90993227c47c4457a43603ac033807900f64dc402c81611a6e46f422b83710dee1bd40898ed3027615c41854113a4365064075806700f24dc416197b702263c3c10183250616568c9b38d991409115e90d8059237a01e40b0807b1a6e5064586937127fe04ec096890f10fe5b04675837b1f390966264842d1fee230c9b2964d0bea1334323968680b354f402c405d9d2a38940be8d8880b3058402c8b0d033e1f0c90d805902c22c3403c807b26e209640cc819f0b56424437e86270c9233fc201921d1d9d0166002819f0346066412c921b059616ac375858d226a486c9ff941900ce01e49b8816100b21c04abb951f0c8619647088457106e01741c188f9974e2a2a02ece111e9a07c402e405980b24ffc28a85090a261bcc9318a571d8e23bca838783184e258c529823911f1295e9318ed31e421e0c02e4059a7fe0164349870125960b2428a85131c2208e480c926300ba258c52988f98b7e196c5898aff27ca2c7a02ec8f900ba3d5441b8d4714ae1a6c1c78b671d1529ee56b8b93071a2d7a4b1ccdf16b11ebebde8bf480bb3a6c7e78f8b1cca3d6c02e87ae8b43360c70e817d1d210966a9e9419034609640028ed10b5509664b186f71dae258c00294190332068c0cf85ab1852486c9b8807900ce0b2c28985090df21bac3618259065e23bc7639507071212ac2f981ed0b41096603392e504b20bfc1ae8a7b184e32a25b3c16f16bd2b1e5b38ac71b093b5e28a8963800a50644b185ab03463b4687c869325960e224b1c0050b56258c0d18c291e1d258e9b880050332068c0cf816112c6486c586807900ce16ac02f8ed111dd3b4e51589f72ede2702768c68b0bee100c7538ecf1a720e224b1c0050b564dc40d1819f243601e47688bb924e2115c4b1832a9c2338444fb4ed18d1623ba767cd3b1aed3b2676a85ad1dad3a9e83382f71b3d38ee00383d11ecd38e6175851c9b3f30b41b74d69ae8e14726a3cf851fca0eb47e348f99f0236247e18fe31c4a23e47a94be580fe2f9247fcd4711fe35a2119c2330ddd343e00383d11c9124f66878f2a921f3ebc7538ff11b3e38e44878fd68de338ec12586f0921f24f497a890e850b095c14242b385660caa19fce391b3e3ebc19f8fd69d8f0be419542679ff2369c1338fbe9d070cbc2ae86ee9a1f3cd42d88f2287570eac7768e831db9265e50d8a25132e28125d8cbdb1a1e2ec2762c2eb255600ca011c3e70cd2008a6bccd7915ad39fe369933e9aaf13e425e4d0f89f2343a670cce114e106166ab81851cfd120e3678be087b703d424183da9d7b26c42a989a889074a4c2414eb389f211147da4ea1a87a37f4abc4e9f9fba40cc36c90309c9f393c7804e859daa3b442d98ed291332264bc14e7181ea4d4272dc209065d394e77e8eff0b663bea727cefd0b5a3bfa725d05b0dbd39162ce8e44974f29fc53889ab0cee110c5d391189c8b13e490391f30f1621cc402857d0c7e110c5d88aff06fe48aa5a5c4430b0a2d2a721c67709e215f241bcb8316622e4c5c68a6516da110c2df823f106d390616b89029c2338444f34a5796b22b8cae68a569c631b4c5eb4e119456281415489aa9ab725146ad4da39b46) (ReplayFast.packedGroup 6 0x1f241918b271bc629fa076c0550b1a06c40d785ab01da1b4c33b816500b21544383887710ea21cc41a87f5100a0dbc167878309f25b8c25e857d0a6215fc318843f07d61a8c2698bb904e22cfcbb082e686fb0e1c1c894311a050dbe33b858d0da61c1c439880510ea1fd443b8835035e06c40b2855109f25b8c25e857d0a6215fc31883eb06de43e4bb0906928621a8c02f8ecb22be134c1af975d26ce3dc21b7cb31167e19b4bb78aa70d260b24329968681db0d24369867702ca1c1c83e887710e620d440280ed0d260c8c167878309f21c3cb71857d0ae215fc31890e917710c8e1a48deb059205ec3298118846f2b5cb4e82d51d9903ce1b8837d06ee55dc53240ed846e2ad206cd24316b10156002805901b2015450d8def01da154451586d3059e19dc8f9887710ea1e6c3fa8533025e06fc0de9073071602fc17389c1263254a44f3863f2ec215fc88c40ed8956015606c8059106e03b4079832327fe19b4224835905ce035c8a581c106de01521acc10705063c3c4a543238ad21ccc1ac82e72bb20c8c286894a86b355dc26e90a7129503ce07688370ad215ac06c80590b16142428a93990e660d640798d71064625fc173845723750c8e06b832281e703cc47c44579bc635e41c38d050cc63462076c0d900b21e0c076845728625cea22bc0ed01b21e0c02c87c281db03643c188370ad215ac02c80ed0cd648bc9ff866d08ae112468786e106e203ec48c83a924863c3c75a83dd05e20d7c5dd8f072972532c68c86010f5e2f7473f8d788cd703b441b856901b24e64335957712061c02335c8370ad203649cc835901da19ac173914b01ae15bc858466b9e6615a42b5976104fa19ac46188bd1ec60fa2076d1bb106e15a406c80590b164e6407688ff25b61bf4481c2e70c8e452a47fc8370ad203642c5939906b23ccc39985130a1215ac37c866b05ce1a4c79d466b86e219741c38de304fa34646bc92a5048a19ec5dd85bf10d903b62c58f330a26142428a857f0f0615a42b586e50dc21bdc37992630cd603b468991d10706029447f8d0481db2eec300939906b205946f18d7901da3ad4a5c87af17ba09661c88be881db01e40768259049e391caee48378ad2036402c91bd106e31dc07982b511f3162c28480bd29a2041c1914837a37a24240b28783106e5cec28b848d1b322ea45db8eb3174120de8de87c38a2a0a8479a4783aece03cc9ff9350895b331c7e64457889212b48a582e6855f0244145951685435cec37b82a11de908de5538a9d159638c456b40d981b248bc11b8a2b13ee286c6f78a050cee110c7df911905ae15fc4d5866f0df508de06c823700b23cd2133cb8317262db436984f904ce12f211bc0d9245e15a48de87331e1e08dc8dd80d9245e016415788370ad214248de873306450abe8de830501ae115c90240d9846e15ac02c8551161a03645158a1b1bde19dc36991f310ea1fd4299812f037a0abc9ff83710f06035c7694783a0d6363a157ce0b1b1d0366372823700b2036415a858b055d0ad63c18f7c855f01642bf87c317062e4c5478b6c81b308dc02c91bd11f2162c22482af0a2e03647878e37020e52ac1b742afa37a46ec02f8e7b056a0aba47cc237237a46ec37285690ad601643e18837018a1cce328864b1fee1ccc9e048379cf6252c16a94d11af20e840e047c38a12145437b8d712f765344191478399223c3a11bc237095728ac50d86d313ee05942a886771bde1c1c27c887510e61fd440285310afa0fac21f844508862844502973127fe333c4e04237846e016425586599e6a0abc76d44ab846e016425544c997062e4c4058b3089574b944618f35237a24ac3e142b5a706115a11bc56b00b22c3411b817904e60ad49ff9599286215ac58686e50d4e306437985090a26177468b9069073643e48de889f1a4a299215acb0d00b21bdc1af943100be4d9c15a915f2e760abe15791ba856b571ca8b95992bae2f048de8d8e84e744543378387049e5d849ff82910a12144c05b944304e50abe16b8d12846f15ac157805907124ffcbb688c32b3208dc38086a70c8a031211bd3ff2b3215ac58686e500b21bcc28a8513183217740f79069125608dc8de84c8855f0164083866f02320abc37b8f0f056a457cb9d96df237646f4349845785aa35e215ac09105150abe337810702f65b7c0488b0a854334546b04267a4a614ca0f8d5b7055d01669c5800500b21b9c37294192a7a099c0d281f104ce486c07581a52a7a016437386e51fee407c37d85091b81099e90d80eb00ce01e49b894192a7a016437386e504ce16340cc85ab18520a8408982b506e23c3c5638ed2856b48bc37f92db0a2a2b1c70842a185861a4c44682c904a60bac6ff4267a43603ac03394192a7a016437386e504ce044c62b81f1203e1bf415086fa84cf016437386e5283254f413382b5201d099eb6a81f1a37a403a02cc059072e50649c58059074a486c03c93712a7a01640ce8197034a06840b083a102d6115c58681f1203e099c37e80c506e2306c76942679bde46ec6bc82d5018a01ba0f8d21b02c22c3403c807b26e254f48de922f018a07c41b882671da5115e90d807900b206740b583a126e254f40cb81a5034205843758457018a12ac80f87c30cb2132638085090a26498c723878309911f0e68c91bb1af2198c68244ab82c2)) (q (ReplayFast.packedGroup 6 0x19dc1aa80ed04e60e1c39089f7135627541acd2710d662892139c055054e016451580ed143619dc1aa8721117903b650d867706aa4ffca8f899680b303b402a82cb232a01641be92e505de196476d85ab21f241a2076c05501da0dc4b5c805501da0dc413993ff059636c402c85130a2a35c405b80bd0052009c128866f25b60d642d58c27273a42cc5f68e8702fe381a139c05501da0dc49ff82cb00b24d4413994310d4d09ce02a82cb01da0dc49ff935100b214541be80ce81db0154165805901da09cc2d5837d245e0d9477c851523f21be49178c03059636c405b80bd09ba00a40138251184e3c0a1bec0550e4109ce02a805904e50d965df86fb0cde02f21acc5150dee23e46b840ed80aa0b2c02c8721245e300c9a882730b1a16ac0d780ed0df60efc4ac815d221d03b61658721245e4d4460181650a263c8c77c86f906b203b42ee43598e424654153855125ae0d645db8bf10c1e36a21acc6772f1a0f045d8887116b109ce3908f3523761c84153918512ee3412076cc2906ca4e72067ce090312359202ac005019e286c45780ed00aa1634139835902270e5c0894359945619dc3698707135627dc16b887b0f92279c1c7967d076909ce0678a2b143619dc1aa86d300aa163438388730f6a15a42b589f7115e5d84abb89e706e227541c7905d138209cc2d543558afe162c6388a04819f033c5c9816701da01542c680590ad60d54545835905ae16ac1be84570cda11247548f0f05ce39ea22bcb9315160b5c5ad8a492eba252c6bd812d09860b9a1becbe109f22e4c54582d70706059c5af823f16ce0df49ff866d1e1e115c4a58e7b0d260f7a1accbe10afe162c5db84f9097a202440687910eee595c56b930316be2d9c81f43558ad215ac0678b9302ce2f8407680550b1a01642e997612aee0d6478785ab16ce39ec1aa84f905aa1eec56b911b27062d6c2bb45d38ad215ac5c98be10b1a162c2d58bb709f212f44069183119e0d564c48b5f16ce0ddc1aa827315ad0cfe19f969d2d4115c636986d117b914364a586f71ae1033e07680cf06e201542c693ff226a0ede33b83c106ee2d3c2788322819f01542d5856b01da163402c80cf076e162c224866d2ec2008c75482e70cee131428688770e1a1c1c1c886d31595143641a968d1eaa1a8c73d84d30a2e38da262c67717062ad48088a6515e22e348f9823b2d7a48aa1dbc0cf00aa03b42c68397076d12fe5d4965715950ede2369303076d12ae5c18b6d156a299457884f92df259fc25e43b780b215445d38677078212ac5d48acb076e161482644ab8da613e48f9887710ea21cc3cd87f5100a14cc25e812f157e06ec1c880bf230111b61c3930487832e0c5b682678b0a31c2067c0550b5603b42c68059019e162c22493ff07820e8413343c180b215441338d6f2dee04bc236867709560f045a744ab871e5e0c43a887b0fea1f245938a7f0da614ca236cb830cee0f02133c4ab08ae041c1ac8f0f1cf60b5455387311595033e33b80550b1a033c5d3826707165e0c439887b100a1f241918b270989099e2a880550b1a033c5d38267025e03b402c8d6f097d099e2368266897f03b402c80cf174e01542c6855105ce41a4255846d025e06eca6892050a2a115a067c0cf00aa16341d084be898b05bc2b844bf871612acbb7821a86472d3c6ab8b3e84372a9c479880b1595033e083867700aa16ac2b4856b01da163402c85512dd60c8c11b92db0956033c0dd812f07822d3c8708aca819f5bac26284bf019e086c0418343118112ae5c18b3121c62ad2236c67707822ea41548b4e88af0b9c8348e7b18fa3c3a191c6770ad615a402a85ab01da0164b758237020e1b942c68551249e0c8c6b894d1037604bc13383c117522d3c565865d088609149fa43c18da644ac383432380b2154437b8359129639eca6881bb025e099c23182d511e509ce1d0823781ae0c8a076c0ed143622bc02a827318ae16ac27c8a2b0cee1b4c0b2858d0e0e21cc402857d088608dc502427381da279c515867714361b4c0b289f717ae2752127c38f07821c3211bd3ff0b1609ca076c0550b5601640768be1172613e411b8381163d08de5c981af036205942c6823716be05e41278a8b0cbe0b5c22b86390c7e08ec2be8ad7101243e447387e30f2220d43c182252b6a0dbc34f826b8bfe2a2c5ad8bb7149209ac23681d50ba60f442f08bf088af059c0b2858d06fa115c9ff82738cda11241af83610cae4d9c25a95d6849f19bc12792e52ec20e1c370858b0a2622a4a1c82730456539a191c6931bc64b2a11bc3491726059c0b28323151608fc16b823705ce1a4c1be866d2d0d0df65ad837c88af15fc2c5837d8aee5a045db42378692059c11b869315225a1a11bc23717250c8e5c989890ad215ac0b28323059e1e0c6f18ad72d3a19ec1228355231e1ee43188443106a1a8c5db84d306df162c5dc432397265c2c11b40ed81da0c8c5c1838116250c8e0b2867706e24ffc191836f06e24ffc2b88383174e2b64bb0436f8cee2a3459f432386ee15c2076c0550b5615a42b581ab035e06c42c6805901da25c41918b4f18ae0dbc3c1837d11ce378c11295b508ae15fc2c28bb91751115e24b889528622f621becb8303620164173837d15950dbe5c190f92ede2b2a191cb8312e219dc0b2838f20fa1c34565887b0d26) (q (ReplayFast.packedGroup 6 0x48bc9ff858b06b60d841af82a1089242d45fa95c317e2483c01142a1a37a16ac7dc86252a92427486782a084d7000c5f080ed09f2576c317826b176e110c5248b9315160e0c9818b9315160b5c56b82e719b22662135cb9302ca09aa317c0ed00062e4c5f095db15160b5c1c18a49176e110c27c8b5b04d6059431786f72eba57546bd462f97262a2c16b836b15ae0b9c65f899884d72a2c16b8383176e110c32e95e110121f8c3c888352bf218e413594008baf11148739752897f140495543c3897e29fa1e0c12f260d000e1e08b1301da576c53f83850cbe19dc4b8805517060b5c1cb82f7188244ec33085010bae140c6168d9f0cda48bc2c58721241e15c40968acb05ce148c11d839107c60f9c70b8f9325fa2f6c0a68f8f104a5dbc95183c30005175e53f8b8305ae25c45d487ad0176175c98181650c5d198662090668cb30ce4363959e8c5f13dc17595e12b1e20240ea8c628baf29fc5c182d715960b9c1c88d748993112475443c18782124407644bd98b20e6c97791451302493c0ac8d6e89230e5c241c2f7188246e475343c1890619dc3698165078234145788a4f0e0e0e0c32f82d709f25b8c90388730afe16143c58843100a2bfc351857d0cda134c31f843f2bc612421e0c0ed097a416c33b80ed090612f49ff83c1174e0b5c1c2959902f20b9c6608d73072e0294a1c906712aa0baa25ec0ed090601541af835b097a132491787210ae3162c62c817902ee419c907877b05d604b4ac782030a460ca41f393228993120c5d3867707820b5cb6c837102ca13142ce84f923e6481c72288730f16210c9388805256215f40ea9404898b059433b8ad8897b03b4241906906b60d7c1b8817702ca19dc02a8c41097a19b42c5922f0e42419c90784f7025a148c1f38f55098a16748f9920710e61e2c421880510961a8c2be85ff09a618fc21f86ef09220ccc05188552b4a0e4451f44bd81da120c83482e702ca19dc02a8ba72db20f0456c84bd054e1c84b5486b324e22b4225ed59906b60d7c1b88177241e04b48af8193038e4be4198807b066650f46b4974f26d5120eaed80ec88af06eca6891f888130ddc39843b58cba23521bec3ef0cc104ae2b78c9a81db03b402a8b5f1a322d3c36986770e0e21dc439882f100a0c8c9ff837102560e242c58b5f169e041c9c18b4906fa09cc396437daf02319c9f48b5882572d7c598976f154d04861f5827081db048415380ed0e4248bc0958be116ce5ce45db84f92bc22c7c10dc2f30d8e18f2095c1210e4248bc153812b2db60ed410d840907420df2095c1210e4248bc15380ed0cde4b6c37d83710afe19dc1e0812b071e202a1dad6db174e08fc1da8aff163619dcb6c85c110d90ed607682f30d8e19dcb6c816f06ae1ee43db9183105e20d4411887b23e60ed2204c05504e6086e33b8121054e03b410d866d081242d411c84571a0a41ec54e445785e623c4565816f124647ca204d1bd22b221cc402907b07cb2b2c56283b782de2b52139d03d26da42542b7842f231a102210dc67704360e4c479827286fb0edc2c58121054e03b402a837d207a4db484a856f085e49f420491bd0b5613b48ac83cb205a21d4b6088230d8e115a1dbc5c90b16048437986f7174e0df4346903d26da42542b78d93085e46f42d586411f66557444f437d8b1615fc33b821b072609ca1a9c4f92dfd086e09082a701da086a139ca811595086e25e827304350486090837106ee4ffc5c991bb076d08de45e86fe82572c4c33b848282430d4c5c98be11312015458f84c915ae0e842b8812b17ea170436a867516ce13e409085ff06fa035c1f28bf10c3e175c11b85d305f6483a2ebc38915164ffc5338bb68ba70e841258c972ded0f9633a865b2b862fac545884727c65c2a1becbe109f22f4c8de844510c247142be412197ea19d42e084c915ae0e841798b930dde0ccc1a2837d0f5e2fc432d86c917d61cfc39e884723a620bc3d1869f0d3a4f2c2eb911106220b7416d841d024224021bec9892486498c5db8b5b07ca5bfc533844310122a2c71f8237062904ae58f898900aa54849b6837d0ade2fc42ff93cf02562a2a2b8c35300aa2c7c2648ad705e62e4c5f089890ad62fd436a8b6725e613e43db87bb1192446c5f895e10cce2edc9ff858b20c60f9c4b983888ad70e841be856f1fd24f3c1c444c99726527c16a95750f720ccc41a86ef0bfe59d463d862f0cba196c54584d3176e2fc49ff858b20c60f9c4ce435386a648bc264838f0cee0f02264c05506a61bb4199856b07423fa445e83890afe092c26488c50cee15c4901870886a715ac02a837d06a615c45ee8b83162619f4241c16f17ad0d4e02a837d06a60e3c5788b8f05e646ec0b784f918da21cc40287b509050d4e2e9865906a61eec88d870e8cb3341439845e1a8164dea2e9c6d3097a2bc21bec3a126da40f410490950dc60ca42b78e5b0d8249f41be456b80aa15ac5c18acb162655d447883330ae24f9c3778bdb0bfe1f7a2b5c0590da643fc4398805097a1c3c57844bda1fe21cc3da83528907586c2be4457a6da17fc36e851f0666260472d43b592d625bc5ee86072c5658ccaf488412e321b6c109814f083223321bec9810a3d0156002805486cb166c5a4433f8b362de2139cd0520f503b6365848280b30cfc53d405580aa0a9c02c8a2b1436) (ReplayFast.packedGroup 6 0x260484e80772d3d16165a58b2a86a7197c11f816f06a6161422180a50d2d10262ce8408877f0efca188bbe8c5f197c169823b04dd182e32f82d7003257a42ff97948ad7199c320453786ee36b2298d26b2c5513c61bb8dae89b30c4c5c244d789ae38fa255d6f90f26441a139cab104e62aca254d74b2cd10f96122839326850f060e181c10276585a1dbc35316e50d0684a856e861f40f41e092e285cb0b9415292c6819b42ec20740c187de19fc36a85c109f2166c22280cd1012201c3f5882f0fea12a4252898710c214c429b869909b2182cab097892cba1d3c12480c084e713c4066426b85e6214a06ccab316ee4db426b88aa819b166c1db40558d1a0332001c0032af6010450d800300aa0364508859b088a0e7c33c89f70436289c13582a72e02181c47a90f319d6211c2c594012ec226aa06cc0411422286c001805501b2289c36a83a513ee09ac15397010c0e20bc4328b6513a909ae38f87190dd2190c2ff86fb10c215fc1a040d980060e940018689008228444f38a1b00aa46249d0858d0e3e0a9c06c8273040b27dc4e0966b13a903662bf858b2ea60d84502402d805a148a020c0032af60814153800301b20e7c18792e52312447c917826b09da0b9c83480412db233642558fb107ca340467086cf0476175c2b5430f8006036418783c392660c8a1dcc7f32bd10c3e00180d9040a0a9c18783b92ec20e7c1e182e720d201543a082f720ce46e427b85030a02367c20881650cb218bc1f24659a27606ac0cc915528f6494484b915e87cb01045ee8bc315960f9453f462f80821b3c2b584450b3615f46698fa710120fbc56995e7150d15ae53c8bcf1612197c32c44ab8b0a23cc6508bb314e20f9622285c12b910f0e5bc8b83171e2ad45328041088a1704b80823b0cbe42e21dcc39f0dee0d96a1c832284d72de45c18b8f04d656846a688f486470e7c62082f72276419c8dc82ea861f000c06c821b85ee17240899066840b000c06c80550e3e1ba42ff871f073e1c6432186fb0afe192c339871b0b1a462497293f3066a4bdc17b906702ca06ac27b833103e648bc255857710121f8c3c8882f07862c945e78bb3220e2a1a06cc0032af6036400183a5040a25ac5a78bdd178605bc222821b054e0c8c5c183771626181c36685c10d8e0ce41798b65067e569c42f84fb09fa1ed43d28357061e0924123872886470c8c5c1421b969e1c7c88f871b170608dc5898acb0b1a15fc95b949e840b000c06c83a500aa0ee41029603223e1c7c15386cf04361cb41b28b48843705bc1bb84f9054e1b3c2c683e5088a15f4404882f2e02086c58d43e5979e17043038b09067f1b1c9fd420587ca1cb45a4833f0daa081415383658c0e5c04417886506c9081622284f90e3e1ba410285ff2c450f962b582a70c5e2b4c562859b2e0247141f2462f86ee589cb3587b9105e2c6cb808b088ad705bc1bb84f90e3e1ba438d82370bfe16342bf85771012203441791832c4e2b4c4308ac487730ee488f8b3116f22e3c135871f09f205bc22282a70afa4714b8043b996622de45c7826b156a13e4020816f088a0fbc122857d10121fac417965d094a1a6443040d9800603645a7957b00062e0c3448055074a370c38f82a7064615ac5654323acd62c4a06cc0032af6000c1d280d8840b0c8c2ba857f248d03ce2c585c9105611341028c0b021e38e206cc00327421634344805501e60ee406c856bab0240f401783cb24fa147c4c092511cb50ee61b8837716924ffc1918b3f06c30ed440440d9a74216348c4871f054e13e436780d9154e0f940b7821b1539036627c8689274216348c4871f054e03cc06c833915c605bc1c682452c4e463c3dc863105aa20b206cc0d90f8e0b541dc40d98d9e0d84403880d1046460cb138b49076a036459f436189f21b3c1b084450afa0b540b783b906461f1441180d981b20d965b28ae281b317fc30780d886c32d24aba8b0881e72cc45bc84f902de11142be8809101a0ed48c18b6d0b1609cc0798ab52d922bc21acc52b1ce90d068e29752822744ec1cf94fb02260d0417543558bfe450c3774341a742081c0d5833081db0bcc076433f86ca2d3a135c33f170503b60b796c6808319ec33a8ad28007000c0208a1b00aa27546f78a2b0cee1b4c3838877106a576c4d589f7280217fc1bf8873100a13e41aa80ed054e1c841ac40eda27631041cb88af0922419c377816505d61ba4199857d2872411421f84450dea2704baa8a108083000c4f389d505e628ac33b8a1b0da637bc38384f910ea21cc46487b5144a171c4fb87cb293e26ac4e08355046e010492193d3270617fc1a040418006279c515867713aa286c27c86d31bde1c1c43a804113ee21cc1c787b5293e27043e589ab17ae0594b4c82f3119228942e388af00aa15ac51380ed0ba604ec281810f2a0d03b65028a1119d6590a020c0031456286c36989e705e623245128055054e1b1c1aa960f2a3e289c1b8827311e22702011c63d0af9000e076849104d6436c00180ed04d6576c5458b9305ae05e40bb8165163e0e04336898900aa008c2bf870106c20d7c7628041089242d45fa95c317e20f9c61f95c709250106545865f17c213e458f91bd17a6111433c857d10121e4441a869f0bfe490c5f887af0082264456b4023800603b413595db15162e4c16b8b1f0cda)))) (q (q (ReplayFast.packedGroup 6 0x34c413980f3170d03665bb84db0b06164433c8b6b09da19744d68d2310ae45bc4048b870fd620d4ba1906f01b1029602086d7001a03045bb8aef0b22160c26d830106ba48bc5b584ed06162cbc1cf80a525a10d76060800d0dae2ddc2c884db0b060c04002893906ba4de45f284ed068e19b49ff858b06c20e7c1b293a11d3e23dc53943658e821c44927851d0a4630b4238865686c30dc457785910d8e24e4597838905e65d4431e8807108a1e9cb0a84d886bb030400686d716ee164426d85830602001433c835d0cda162c813871106c20d9429183d107ce15145c243659a422604087925122a90d866908b2f2d0e05bc752435d8182003436b8b770b22136c577858306022dac1858b2f073e0d94052cb6b070e298cb5d80a48617160c2c88679088a0decba8863d1012211426b961517090c062d587211a8640b210dcfed204903b626d84e1173d030600180ed0b2a086c0608583088a161440491410fd6204c180871f223e2a5c34384db094a0fbcbbf8af486032bdc2ca835c8183086c00180ed001a030438f922f0e3e1654180839f25ca1c648c48d4d0ce613e422285850d560c2a180ce0d0e3e447c6a68585101220bc18085510dd217fc430977f0e5a2dc455b837b05e632121aec4db2e11030610d800301da165400680c11a9a0d845b988510b0a0d745cd43618aa63834180c595060216d2185cb7114d213544f540c18182086c00180ed0b2a4ffc1c3830b14d619e426d84450b0a197c40487eb106a1294b9583eb07de17fcb3b8b9a8617000c07685830cd5030610d800301da00341858d4d1c1a165406083010b6a154c59b8b7317360edc1aec68906c10c061808814861716549ff83710182160c2228585101220348a087eb106a460c409867909b65c242528b3717360fac3ba40c18616154c59b894301810c2e1f786d50b2a160c757421b800603b410d835d15f10ad6232901a8437003400180ed04360d741f640f38b16041c3378e2b0d1a03ccb438f0f06160ad21f6cb39128e0bcc1bd858502de20348c1846f2d8e08fc55c8a6d279e03045ce421b81da000c00685ab04360d768848873060320142c2421b8b2a160c2c2844510121fac10d8b750b165d8431c867909b60e6c12a84a5094e409c1f780bf0eba19645ce421b8b0a20243f191692bb629b2076c003001a2bb40768b7f0d9e1b1c10d8b2d0a6e0d7210dc003001a03b41f684f916fe2bb44658b690b164ffcbb0837114c2086c1e18b7d06022ac2076c3ed001a2bb4001871f223e2ac427c858f245e2da4922880d23061eb4596853701d91eb638f92e51ada29821f6c00d1702000c2c1867701a62a040b284911659029605283ec8f4705bcba887bd2d8d1dd6b3b846f0bfe18ccb95466b89b63d72258c39309625c9231ec583148116162c1975288cb3c5c335400daaf600321aec58306b90e161c28baf16ae0bcc11f877486bb13e41ae43ed9b421bdc6ce435d85e605bc31e42678e421bf200ad141248a2d12006c015001a1124232800315de164c1338a63070a0d743368ea9165e34c41a08b8686bb00545778465001a000c2c9826714c60e142c182e715660b4c1ae90e1165d0d76336826714c6197c577867708aa125c2c593ff06ba3ee45c3885922de3e9443b94a323a620d482b83d31709099e22496f715de2accaed87a3165d005600a800308ca0034133879287a7490ca118c3e86bb19b4126c5c90d1659041ae40d38b0636da00ac00308ca0034aed85830da6165c27c906d103e041c33884550cee2b9c6db8a81223221dc43a816502d205b456d890d1222244c223882f01a6162c9ff829916661b2446482f105ea005436187bf05d6093485a872d229a4f2c2f483ed07a50a661f39063050e45d2133c5830bce36da006c465000638341338b6b0b26197433b89ad001a45648b786b10d5e2e1cb81834110122acc41a974305325c6a133c4650006099c706867715021612133c4650006368caed80031c1a19dc573887710e61e4441a88051b96197c1c2826710965c6c2ff91190c7e09b491581d521f62dba133c2cf21f2099a3d1c37b21c11e56179823f02de0d5c3de94548bcf0594248446580062e2c2c784f908ca29b46b68b750f464ffc5368b8b09f2163c6b68b750cda112432f858315f20e144a6816707125d5455c82e70bb208ec33d858b06ba2e7442c8fa50f5a0754a1e826d1ec21e542f3979a8f5b418c7a181db17310d7685a835d185a1b0a3d1ca6d09f2163c6b68b750892160c33686391d521e4e1c493fe8c730b9c2ec858b1f711196aed8b3915f20bcc1bd8b8b02ce000c2c184f90b1e05bc4b08a4128aa0e2c4228809101a1f8c8c183572d8e18cc31c863f1572035c9c1970b16ea0b3c27084650d420f442ff9443173218041a08b9c8c7b18f4a2a461f8c3e510c21986ee8f07196c40e473f918634ec0bd813b1aed034e06995148e7b13e472147338796104234bd3ff2b3102f68759167098d02ee05d97590179099e34b868504cd1cc673e8ee5030237e2133c2d304cd1ca6198832b28f2301a29fc53f1f7d1c3e0df89810a190c0630383008d335bdca1c8c0c8d2f2ae45598b4b155d099e5368a6304ce297a180c2d30cf6197c36386cf28121a7c42388452c1e1e3418088c68cd74634208430f85ee0c3a172c3ef05c9196634682c88c83) (q (ReplayFast.packedGroup 6 0x3bbc776811126f90d666ad82cb230a465417683538b06118a185c2a1002a079438f835306160d5627680ed1e450d4e38f82370df60e7c957430b801a0054150871f26e61c7c0f284ed1e46447c1d28f05061621fc1c68aba86171c7c1d2918903ca325483392f70a1214040d5841124cd0c06180938b014a0c2c37b8fcd2eae3f22185cfdd1fb616c47ea4301910e3b7217acd9b23410a86abd8015802a01020b6c0672385059e367816c81ab0ddc06a412187220e3c54a40d38d960ce4179838f0bc103060358069068e34ea00ac00d0182034c6828583002a2c5c1398b05162a2c440798a9f05aa0a84aed801481a700341c080c1002a034c0908acf02ce2ebc2708a292bb62a0a0b3c1670182034c0068015072e560c1008a832b862f9c917858b2486418c1f38721120a18841b14167801a0304069801502422b3c16a8583072e560c150412192f6130c1cd816721f2239c0798121044a2ebc54196bb22e643ac270895282cf160c8de8bcb09b616e440a88052c6e266a069c0c1002a034c17a858302cd09ce2c784e11645059e27c858f02ce0e5c89d95830bb20b9c180867b061635b44af827306a61bdc2ef43539f7e3b6c0cc8490861729d4662865d03210c065608d6d14850bd606980c1002a163c2c183972b061764150c2e70b1609ce2488ed503323ee2069c0c1002a034c2c1858f02ce44ec981816528aa450440985b9196e0c544738203099904861c3869881a70034060801501e646f42d5922f27fe162c1c38583162a3cb453e82d71f720a84a0c84bc8183005400680c11a0a034c33b858301b22c1c0908a9b2ede0e0caed8a4c824343e416780f315fa19740b440fd870e4ffa079c66d099103062c98015018205dc0b280d3001a2fec07980fd157a1dcc1cb9583147903f61cd85830cee560c06c80fd14de29dc32e84e121f20b3c0c840fd8b06036433b82d70cbe1dcc0c88951173e134c473856f03e6080c5d585ed181a0482079c00d17f6030433b80d3002a03cc2c180d9072e560c5618a3d01fa0b9c32f819109a6162c1b795191da903ce06080150736560c17b80f3245d093e16b865f032103ce079872082d313840c840d38182059406940f398b248bc0bc90670ae246e437282eb04062c72060c491002b003400a80c1162e25ec5ab83810cc62b3c0798169070a0ad4541416982ce4e0c3c940f38b0646f45e5863d09b644fa060c015001a19dc079858301822b846828afd135a461a060c583001a0e04060891f167a1cec4d6976f01b245bc5528c87168d03ce00a800d0cee03cc5708d0506ee18f4439918681e7003400a838101821cec2c1976f154a03645a384492dee1e4a06cc4db0b7220544098805263d030600683810cee0bcc2c9816f049d029665991a0802b02940608583002a2ba45828d052e7209ca00ac0a50182160c00a80f3014a0304006838102d20c0406c41698b1e003433183810b0605a417a827389c209ca17ac95f05e905a627685ab062a40b2060c0f3245d0296079800d245e0d5405284090181029600680f3245e0d5411b857f0b2e0e04369835309f241b440985b910fe05a4052416d96824aa494640c18da62b9c43a882316822d0c2c380c081e70034185810701e634140b68ae9162a0ddc2c1816f0c7a2c44a2a8815101a16e48c184e12c4e2c149c18a9e82db3414083835527fe0dc4204976f162a2a549c18ade81e70c2c079816d0b060d6400acd67168a0054270913686b3160c006838105e6163c27c816f0c7a258440a838d0b7232dc270831505eb2b0415ad6f708a2113c08385d318964c9a0b6c0f3001a0e0418586d30b2e0d4c2c184f920da204c2dc887f02d3165c33b976f018244643ff8aa081e70c2c083866f001a1c840b480f31ace24c42c18b15169a4e0c2c593ff155a0a6433d82d516c6196c0c884d32bfa0a0c058816d1f71064675b85b882db1124afe848b050602cc1f183dd1daa305c0d2819f1aed03ce1c0866f0b1603cc2c7858302de18f4a2a8815101a16e43bb84d30322028cafe40f38b5646f42c583810cc6160c58a816f0c7a3cb44b48ac91d562054079819320ca0d6415a4169801a0e0418581070cde1c842c593ff06a60d749c182990892165c1c086d30cee5dbc57388e111b6237c554887510f213e42c18db72232232439785b90b6e05a40b6844705ea134c27284e70aaa1c8cafe848b0e560a0c059828707c6305c7a7435d8b564ffc2c58597020e19dcbb78ae710e621e4402872f0b0a160c88c906512362a8c2dc8f2d087e1544269916b10d202c4143958f1c710d4e204800c861700341c4830b27fe0d545748a51160a5cf41a943558b0610240608adc861700341c493ff07021c8405280d90602359c68e8a5c86030e042c784e10b0609ce2dc863d102903662c18b450f2a29d2052c583014a03062cb89ad15cd02962c183810b2e2b9c43b887910f620d439787c90b6e15442048a5505ae0d5400c400d808203040528b89001a2ddc577858301b21c7c88f8ab304e6298c255922f16d509ce97292db165e0dc417987a281b3003406085ab171603642c18b7709b616440528b890cf224e49ff858b204e2f94139838714c61d747dc82d31566130c1cd812d060214748a285711b3d0c062b4953d27265cea139d3ff06e22ddc2c8893915de2cbc1c482f30962) (ReplayFast.packedGroup 6 0x178cacd882701324c743784183820e294c641417d99c60c042e581b282df1584821874b2a1a28ec86986ef062e17e20a8c4ff2e0a151a091c9810a2a152208ac423022904462d88eee81db13c45228ada817b50e4bb640a5885613ca020d04321a623ea00ac00d2af60e940a096010b4e010400a969e80830e94ab4957b0282169c03d80792442307437290dc802b0e94ab4957b0282169c6ea8c1d176a1b94ae2919c801b0104052801526e600542d4800d01da029405e83a5223e0444782838d02464b940a882e725d5044654d8b15153103b600a80a526e600540f28bb51baa02940cf81a51cf1029600680a506ee0dc40768041017a0054abd95a90245029605280150e3e03b402083a52af6044405281830dee005438f80ed001a01040b783b706a65d9cabd91772c0605f20b7c0a5002a03b41ac40a58082160c00a81c5014a1c7c5da8dd503061bdc07680bd074a55ec0c88afb032626040b78d62838b005407681830dee1c7c5da8dd5074a55ec8bb81910326054c0b78385038d060e00a80bd27fe060c9ff80150e3e03b405e800d176a02941d2957b2c062bec9ba8d4683230e940e74183aaf613b457d8eee82fb4dbc9c3416f81e243f40e38153038903b602080bd002a00342d480ed06e20e0c1bb81232ae605465268b151495048e5708b1515bd03b600a85a9008202f4076858309da2bec0b38199032202f402080150b5203b42768afb0b0600340b38bb517de1c5409186f71ff634841d683011f5a13746b14123832202f402080150b5203b42768afb0b0600340b38bb50e2a1c440b78cf10de60c046a38e271d2e03dc0be95df1b1503b60c880bd02a206649ff80ed0b92171c091879e81db1bdc02081ab033219b400a81910e2254e4b43828b04fe02f400a800d230a03b48b383c314723a120a8c0150e2a4ffc0a886bf0ca6041cbe34151801a005402087110e2a4ffc37b866d0b5205440c1835307be14344c090d52dd65a2c8aa832b07120be44978c0b04f624a20c1c0150e2a5bac37b866d03221c44a3d947906de060c4a5813b06320c7ca5b909f1e8201ca0a8c0150e221c540c893ff0dee19b42d48bb5033e05b48aa832b21aa24bc1c482f9181609e413d8277206e05448b5416f802a16a405e8ef31d322ed40d1819f05ea3f2c6eb8e611fde03840a39155272e05bc26a8adc83231c7c00a41138b420c2c1d6805c817b005408980bd26e503b6a3d94792cf102f60068015017a0644089836500820d8c37b83b7060e0e041d2957b22ee580c32080ed05960aba076c0ed0a46393c2b2936f22fe357c1d68ec8876f51ecabd9177055f0abc4ca438581f24e1a1b2c113002a4dcc1838113002a0e941acd57b038243f43874307802a0e9400a81132742375418380bd22ee44e40a981c701e203e42c59386860f044c0c8800d07020054a3d9479074a55ec38d8003230a2ed427980ec84ff31cc1ac41838dee16a4279850d10421c441d2968b1cd252ac964824b2b8211e43158306822702f49178113002a02f413f8183035616a438893ff06ca427403b866d0b160abc5f28d0f2d0e4b14288848c86cb19b42c5805f06b34554b434113802a02f40c8835904fe060c0d581af0b5251eca3c9185215e044c8c4840f24b213cc78c9267083639447048dbb1e4649d4070821e8227005405e819106b209fc0c190af230a1d2ca3c947b0b521c449ff866d0b160abc28e953909e645146ae96870786044c145925905ce3c1c34d915e84ff1c549174183817a48bc1b28359002a01042d480bd001a1c440c189812d164ffc336858b04fe39a4a5592c9020e0a0c23a8f0f08c63654a14427f9252112c2268ece830709fc336850d0b161cc402f83df1cf600141d681831ca509fe1c08c83075625946b88187045609fc6fe848886cb064405e836f06ca48ba1b7d47b1302056c866872886cb00543888191230a51ec1ac80bd0e960d8c336850d0b1601cc23c852286c74ffc05e4359832202f40cf81a506b10d867118e9302fa361a150c2a11d390d665da938b06aa0c041ac435d9f920eb47f343598656162c8a243558c8a1944003892107a24aca185ce151ae605f4745430182b2493a0c8c0150e3e0642150cd911c59064691780bd817a01020c1d4b711f903b6076894502cd03b62698d5b0dee3bd42d88ef0817b003400a82a1061602f42c1819109da03b41aa8bb51fb20ce45e48bad074a19e42c8865d03063ffa0c8c0bd0b060c2c150800d0702005427680ed02ce2ed40c8858d033e16e440a880517de0ce45e4975122aa2d520c8c0ed09da0c0419c8bc9175a0e9433c85910cba3ff40c1c3ad0321059e78e86f71ddd02f618582a1001a005405e84ed03062ed42c193730b1a06940b38ba51fb23ffc1d6911f26ea3ec20c1c4ed1e462e9419c85531dd6461479540bd86160a840068381002a13b40c1858d0e2a0d640cf938b176a160c0b380bd174a1bdc10d8d471cbe14ac9ba8ce31fd6396c20740bd976a4e2c276838102ce2e9410d8fd51ff639bc29583ad202a3eb49ba8ce3017a4f3c207435989da0e04002835d0dee3bbc1ac8ef086bb160c2768f1d1e4a0d662a98ba483070a8400a830b001a0e040888bb509da0e041d2960326ea160c180818306721bdc5d28d468307163c0c14111802a13b400683a52c060d6437b95a91dea))) (q (ReplayFast.packedGroup 6 0x24c0dd41b39cd638cc8048fff028a04040d94187830e3ec20e7c5c90601071628a87b2830f3ea46e78fa30eaa3a3a0c2c6e50b45059e9168656824713fc091413d8b663b8a04dc54b0136146a08ac1d12cc10446078827b125e577a086c4ff0a4103be09e903526a5032e4c091908177230c28a909d021642bcb69807f02f60cbc205809d219102b64c08515286e497c2a6409181c21fc202ecef102223bd200ad0552d0d002e0f3805d02b204b4086800d09fe002c00a87210ac23332047c5b1022901ce2468c0b2185017600a800d01220174039907113021d2404780ef067655645f2812d0a0e152a047c981037a16945f2924e80e7005400690710122002c02e894b01ea061c0068073009a0ceca55808f29a209ec144828708ea041c05680a52a761b0461093ad03a502963fd854680e70244005805d1296061c00a800d00e61694b1040738e421bd407a84ed14e6029423a86ef02821d240dd83a10636032c039405d8122002c02e8701038a191433686a71966493a02ec00d002a1c84048800b0dea15840f38981215e1d2427f805d232102460058167012202ec0c2409182ce02440058701038a191433786a70c4a493a0b3c0910016005400687210ac2059c0e7850d130213fc8c887410a36152c2d2924f21a6056c97893e70dde157446e41cf801a005439085610dea002c0f38981215e13fc8c8874100bb017428d418f90fe0c541c78d4c82cf0a0c41082332eb50246005800d0122059c3538981030a50c4857909d039e13fc8c885670b4a146c37793ff1475061665a818f0309059e00a800d20e2079c005800d09fe146c1e880070fd2073c005800d09fe146c1e8800703ce26042a591910b4a434c4a780910dde4f9c51d861d021e1b0c9af816704161bd4ad14091801609dc04880bb830e4ffcabb80ba84ef005400690710016005400687210dea079c4c084ff23221d0428d854b0b4a493c21483c521a601dc0ad93e70dde0fa42f7847900e5079e00a87210016256c0064091801602440e2c7010cde19b4acc4091801a024482a81c4839f005439041c585160e220d9c4251ef10646077833a82fb12047ef948d0aca32cc013812d1c5105be0b78f1b083e3c220b7c423083a3c2a0b3d1510ce222c471e8d07091d02be1e2809b28ce079c8ab9081015e00ca005c0150e4200340059078824318642ee41138b92193a076ca5301d903a60a0931b21e9032e2fd8694816f03bc8554093835606c42d29055065e20fcb699687118617d4205405d835606c42d29055065e5b4cb4380598bea434a021cb19065e0ae4b69400b801a16942c686f70016010c0b281b1033206ac02c8515215e427427f93ff1966152c57d8ee107d62bb45788aeb133649044694059808600340cc81b10016005439086f70b4a16342bf80cb15f613b4049805902cd010e005800d002a1c8437985a50afe010c0db81a501962bec27684ff0ac201742a580e90176041c087924f24a201fc03b86ef016e577c01585ef081503a60c8816681971bdc9ff40438016003437b85a50afe010c4c0851509fe4ffc2a58afb09da05f40dd94d100bb3eec0b34043801a005439085a50282010c27f8561129e410c5e2854b0e964864065864d02dd010e0069055001600542d2858d0afe010c02cc05d06ee5ac457480d915bd010e0068141002a1bcc37b87210b4a010c28681bb1906121423d94ab01d2023ca2f82b1275a092c431912f04ee1d32021c455001a41540a0800b002a1c8436b86f30dee16942c6857f02da375467181a300b2017402180f126e2529c2428481233a1bbc907832f1a8e1b042a581b31d06555447785cf07760a5c0e281cf1d2a389472e8fc302060874a84405d95f22bb406c8af08087044c02180f9182d01661aa8ce31baa05b40a09375105243ac15988dd04960adc497404380ba0c2c08986e50dc6305c021812126da0b0c86980592da504860908ae922e22a7a021d2b30086125459082c9147109de3719263289907166e28e8b1f0639547cf81c4839f0d741d684231d2239647e28dd1038b10f41ea41b38dc217ccb6941839186102c21590d3191a181471d405984060a14610400b8dee15fc02c81b3072e003400a838b27fe16942c681c5001a0054390856109fe06dc2a581a503724ffc2d283a103061bbc6a08bff0d86050c9788321001507161c0837b165a2ce45988b2b135a206a005c4ed1b9236cc7268ec300163b2a0c1c183299906ce00680150e42158427f8059036e152c2d286f727fe410c3a58a3b299a1bba0c8ce8102fe380202cc00d20aa0162049c369129e15849ff84ff2086047c2de8093078a342208fc56109fe133c0bc8c34812711b4049850c80b3003400a8721129e158437b93ff09fe1bcc2d2858d0afe0504b6981910332230c0d9864b124e024402c90af0dde5554197405989fe1584b6985252086340c51d90d30dde1a341a2834300b2047c1c0837b16720364596411f89da37ec7268ef11e52047c2a141b38ac205bcb4390af17fe1bba0c8c00d09fe2f140a0894f0ac24ffc2d281910c9a192c36182fb0196410c180924f24a206ec03b832f05820262065c2fb085228ec86983c521821bbc61e90fb0686305c94080af0196544a0c8c00d09fe2f140a0856127fe16940b7851902fa06ec0c1924f00ee0d143778e83065e) (q (ReplayFast.packedGroup 6 0x171c04f4117822602ec373817d0dca000400383d10ca2171c32285c90b9a172c2b0818f2c9a045c5168cbd224a572ca5d97672aa2123c5d18d2a822f001c8f08cae822702ec37385c90b96045c2b0964d0a0a10dc0be8163002e32ec37280010b8e044c0d0c459009e22d445980572b6618343f78c50822702ec3738117034205f400383d10ca6171c3228112831f1b9c0be86e50002063a0d0c6bd2911045e2e485cb01761584b2686e70dca05f4000800707a2171c0bf8821022e32f4bcb8a2c831f001c1e885c72f2e28920bfc0bb0dce1b9489240bb8e96063c0bf80ba831f1d040bf818f0e96260441f418f831e320c32986bf06da00046d2817f031e1bbc329864528b20a320c7c17f0dee1bb20c4cc792f264824468417f8e9642bc0bf40c1a09e001c2e380c082ff1d04a3a8001000e0f4432986bf0b8e325437197930dee0db464189e913f20dd408388d082fb001c1e886bd0b8e08b47234179800e171c60a8c9f167633ea0b7c39f0b5505ae2e68a5a82cf194c322828d1b49056e64580e718f9051e827800707a21944322848f0b8e435c64f8a07139e076c4d2411780a252ec18f8c1e82270a3c64c4111a37a3242077c6e1192903a611797a4819f467403d944a818331e46418c0918ca324a05dc6ef21064272056cc8318d605fc621409faf2e2a4c468409d80da01ac1e3409998fe051c6294091a5fe30e202ccc0919060624621403b896a031a017c21d042e3d2a013c0450009005685d840a801b101c2a54001801a005483c8000801716f40bc8032800300045da803b0016009c1df800d002a0004013800b005d00ee0138515001a002c82a814100020054013802f09fe47e40488389020e0a2ca66977a805f05042b0947b245e53447864027801a41dc00ac00d20aa005407680270332002c1c48ef8804f003482a803b002a002c01383890131009e00680270002002c0ad8d4127a1009e056803b001647e40069055002a0034005800109fe49440178021004e0e2437e8645124d00ee00096b3001a415400580cf002b003400580150b4a00ec00090af013d005605d800d000200ec82a8059020e19bc461947b28f206c406085a50516005404e8c2f01d208c41768113056e102c07740e98076066400081b100b2002c00685a720aa19bc05d828b013a3c142d2828f045a03a41a340ef899e1b0489740e9a45e366c08b40bb8016000401d90af0332024402cc03b000251ec005922f26a100ee00685a50002002c01d80bb233a31d402c40df8d82308408a912e80b315841808058817700ec056cbb50001027e2b080598dd213fc9179043008728ecb69403b801a050401d81070002002c27f922f299a115a01dc00102b6121a000c00d0282000402c8dd502da00ec0cb804307fa2a244774043801a00040a080590076065c87a86c10a9e03a4a9e937128322294baf8ce30016414c82a852511861cfc2059555013e027491782370a2602548648d49008619bc37c818f01da3fca01dc00d028201646ea816b02da002c82990550002488c01d83fd151223bc0d0816d09fe52a42a4840126e254f4493901f1a720e24133403b801a050402c8dd502d6338c005905320aa000429284ff245e08dc2a486c305ea00eca0c937124360584289892d00de0d8460d80db01d634dc6a4821d2d6e0c8407789070a7a052c08088490fe21da420e87511bbe3a8a02cc00d0002050405680bb0016415427f8549118607c402c804525b502ee27f94310a9102b6006800b028200040de8305001600345df812323f1026607682a080b3002c02c8697012101661ad83888077073c0564001801a002c0008dd5033e066482a816b060200ec1c480ed054248fc980404383663e6a01dc00d001600040d290f51baa067c0b58301114a41540cc85a50b4e4b6c91782f5007624b40c781f4807719bc360816d26e20444b6980590a3d000604c800b001a415401d80cf001a06c4452822521ea1b0482a873f013e5db40d78141107e169400585250cde4b6c00a86fb04fa0adc2f880bb11de3bac5fc85f505da4dbc78c841b1ca249d484d80db000100ee00690550016033c04c800d028220fc2d2800b0a4a19bc0b38bbf23f23bac06f84ff038a3be4b69827d215a043c927922f008614640a18d9b03720c847608e891ca23c8c0b781050075059e337800b05061bf208bc18f1e45037eb7d8e88819f0e240768ef88133003482a8117019e00340058389020e050404c88c1037206c46da91f909fe074a04cc00d0282033c1c4866f04ba045c2d2800b0a4a02640d881af0e7e43d44528db5013e0274360828f0df6088c05d8edb1dd62fe410e80df052e0b7c3d08767026a394206fc8ef21920114b694099801a05040678389020e19bc08b85a5001647e427f81c50d86493cb69807f00ee050c06f81bb114a026416082bf1cb6059a06fc1b90642037a08bc00d20aa033c006817d0362045a0bec0cf07120a1c00685a5001607447588eeb02fa3c8c7048ebf061248bc57d41d1819e0e24083800d0b4a002c0e888c10372350c6e488c109fe260408381d38d86493c190814305390746005800d0b4a350c27f8981245e0c146a686c303760c846fb40cf801a41540058ef925b603b2049d6dd06cd02460678ef8807739446dd803b0121010e0a0883f0b4a04b4787807f0086) (ReplayFast.packedGroup 6 0x1f9210bc44501d9082e4c181d5256107ee12883ae83eb0524080936083e31b541be41efa0aa278a003c0072d2d07ae0038300818b001c06241e7800e0ea20f1c00707b5074e003968683a3001c49741cf800e5b7a05cc007017107260038940838b001c9ad41bd800e0f7a0dcc007124d06de00395388367001c9c14013800e004a0d0c007296d063e00382b08233001c08c4189800e53320bfc0072431043e003810e82fb001c86a4179800e42b20bbc0070cad05ae00386c282cf415400141638e0e45bc3698a1e801750e4005415b8d9a181c1dc8680825314c436681288247048c90f4157800e1fa20a3c007249d04a633a96e6823f1b2cbc54117800e5352089c3910726277a088c177023d034e1b980d2820f160413940ed8b3a1cf2074c68507c9033e34284b0819b40ec066409988c2026204ac3a101290156171805481830dcc30840bb81da3692056cc3f02ad02ae32e86b4813f18dc960409d885e25f204cc0e509d1025612588c4810334ec7d0407591e63512038c41907ed017e10c8de680b300e40e440178daa0a02003c05900be001c00b86450e0201149c5405f802e01d4649898f00be160c038405f80ea017c649407580b2089c64a4071800e323a02fc01703f501663a0800780b2001c033919d23550166003806900ce01b400b807100be15b42c580010b4a13bc02c405f800e000402f4071802e02740298051009e1af42e490411b62317c68d897480bf313400b809d00a6013c2e385c9114e22ec45988b50c0602aa02cc04d00a637c400b809d0b8e172445d88b3116a228c3018274800f001c02c949700be001c0838c95002e015e71082e6800f001c32286fd00be005ca40400780b2001c37b899300ad001e64a86f7020e01d403885cd000e07a4040807928e101d603a807100be005ca4181fb192501d628a805980b20cf404a4059813202b403a8dbf00b2041c9d8809f03c6005c060409f8c8a027c37e40ad813236fc0839549015a194c35f836d1b4a320a03ac01728e61d2a02fc05f00ea067c8cf883e80eb01d403880bb00bd03064c7899f19f632b41348c248177041c9d880c1020e4ffcaec409f830a1d2a02fc64500e2025404c815900be1bf400b8b031baa071c6719491033203ac6308c30813301c402f80170b8e172400394752f762e5464940078ca61914146800707a2171c0c4409580ea041c00b85c70b92188c04a85c70b9a07ba04ac0170ca619141468001131e335c67d8cad2622098c4cf407580e2017e00086f700bd01c600b945a80bf005ca3e4057802e171c2e486232249005e02b816d002d015e00b805f2a7a015a02fc05f00ae1bbc5ea807d2342005a02fc0172346015e02b805f022d015e02b80172832017c02b80170002194c2e386450b9a4dc46ea829103d6051c28a807480af01c402b86ee80e301c400b86e300be000400386530b8e19148ce919f01d603c4148816b181e05e40f280951ebe167c69e8c2318ca32aa04ac05f0002194c35f80931b4901d602f80170002194c35f8c4506ce059a038c6e9019e005a02fc01700be54f4038405f80e201d404a86eb0dee005c9b88e3b0b92172c2b0964d0002192c329921b2832375407597b718520b1c75d805f08ba28246dc97b8812b01d403886e502fa005c9b89419013d01d603885c70b925e946ea801680e3015c37486f70e81017e6688cb9053e30ea02bd647002f005c4c0805701d220fa00bc00707a2015c074933d002e078c05d805f0dc200042e3979313ad017e02b80e92f59015e074800707a2044c22a80bb0b92172c03886e1012a017c4c0856100ae026403a964d191101c600b80e92f76044c00383d100e23b6472480f50176191400086530dd651641468de502ba354a02fc07100bd03a605d86e5192901c608980e90902005c3298645052202ec03886e10b9a171c0f780c080e3005c08886530c8a044c0748481052202ec2e385cd0dd6363428a86452f76194c14881e300e2291a088c0170ca6191408980e909020a4405d86e50dce0442074c113002e02ec000800707a2171c2e485cd0b96056c71d8515208659340bf80e90dc202540b181e303de485475c8bf3025203fc78940e9802e02ec28a817f2f7600046f285c70b9203a437541638002249464941138226005c08bc6450e01044e05d8017022610dc2e385cd022e07bc9378d10822f02ec64a86e5002e1454bdd80011bc9044e05d85150176325437080170dca00045a889cf13aa24942708d26822305ac04f40178176001c1e8864b0ca2194c32285c90b961584b2680170226058c0ae81111db23924a16843705063ad4b3194ab04625cbc17384d1059a06dc41f41118b92172c05d85612c9a044c328811711c6041c38f82e704e20442089c163000e0f4400b818f022602ec21b8df509d605740838d52831f02ec0898437192a1b8400383d10b8e1734a528fdf00f2041c0f48c988227044c00383d10b8e17340c7810703de32620c7c0bb022e005c00383d11db21584a688c290e3e04462d5811082c7005c02f41178c8a005c37d4113802e02ec32286e10df5005e05d8515002d03be0008dee802f005c07786f70dd503be07780ba802f02ec00085c70b92172c37281630dce05f40898117086e005c2b08cbb2c9a14140d095410dce05f4372809f8ca61914147800707a2))))) (q (q (q (ReplayFast.packedGroup 6 0x395c0828149052a01bc29280f11cae14ac7d4807f1f7e066474781a305661d440488ce3034a023c1d185aa8123373c24b84af265a3cbc7d8408f8062081c206406f80fe3efc0cc8e8f01e2395c082808f1f6e223c3b487510346373c0378fb11e5e022c09384db018501be03f8fbf03323a3c047806f1f6d023e0788e5700fe3efc0cc8e8f020a06947cd81a31b9e0acc2a881610152023c26980f90106138c7b282c3054a23b4474843d026e16ec3ab8d3b225e41543b5881706660bc4296800111b21e1c3d3834d26c62ef4186408f80fe3efc0cc81a301523a3c0788e5705663ec404780530a7653bc6c080911f46117c9178250812314ec15085170e9e0bf470d408f80fe3efc0d18fb11e5e03c472b81991b9e3ea40c382b9082e087c048407f81e2395c159807f1f6e05840478e8f020a02646e7804d01d631745e880831f623ea4219852f1f46533c3ee876d026d026604c85250b1e000a04cc0bf011e01fc7db8099015310dc219842d030d02660788e57011e3a3c03f8fb702c20acc04c808329de54f406d8d811f62127499694f90e9e3ef43b388490301026604780f11cae3a3c082805300ce3ea425180990ed20afc8ce8f7e81331d443e894d72962156c1588d80811f01fc7db8161056606546e7808f1f6212740548e1b0a2a3ef428b81f50b5e3e8c001841d0a4a157c04c94a31b023ea402994a6815306546e7808f1f621274797807f1f6e03c472b82b3028a04044bc8fa900a610b4a778d812652535a047c1971f3606546e7807f1f6e05842c680f11cae0acc07c843717a2138c0418fa91eca0b0c29782a50f3a23a203fc0f11cae14a40c68e8f032a373c04781591c36212418187650ed23ec43a18751015201fc6c040a9810e0374a6b84971b36115400080a8811f338c0b6818d1d1e03c472b85290292011c159812d026a071ca53899301b636047d88035011d06360788e570a5209fc7d8806f81e2395c082888f0eca1d640b28ce3132601bc0c6427f8a5216c4093413580c603c472b8529029204b409a876d1002264c9c28558825b065c7cd81951b9e03c472b85290aa216341598e1b02020c0c7d880f9025a020c271827f1eca0b0c15288e8857f03c45fe8e5685733ea47b9849903463efa159cdd51db50ac67d885651f45060628a8e1a80df3a3c70d818100de49bc7de412d9c36104c21b843108563edc7d18fa9029a0ef4251852707e21f643ac810980020492078c19b1b9e054c0e381091c36064c747819f1f7e036c07880f91b0201bc7d8849d17be53649968fbd1f461d3c289875b1f6e05349aa41098212054c09642af887234ca0fac45508c207d2015c02b07922e5a150c4c124fa373c7979532853f062c9ab950483eb537c6c0418da6c6386a08ec4af24f9024628b8e1a80ff01fc9378fbd0afe057c7bf81531cae04742a88077053e02442958fa9095e3734291409183ea02440c0818d06123a3c7c6923d1e910a7e2bf85511f7e16b49568002853b08ec169882c851b044c4f78393071a27fa145c5610ddd0a263488718850f043c6974285a53a2d92048c091109109fe027922684f309e49b940e3871a383c07142798b4e000a13ac5a504f209dc2c6827f002200044fb40118002289400080110d922752008c65b0b7e0e3cbc188730f6a21dc41a87eb23a60a9c5e3812905e209d4b888a110cb619dc008828119d6162c4ad9277021e0f449288ccb0ba90a0632d84a52e320fac2ff92830ba109fe000827b93aa19dc13d978310ee21cc3da89f71a1618fc1538bc704fe256c93b8273021e49441f38a3b0ddd09fe2bf858b140a33ac71f427b871e27da105c65f05ae1e4441a820a84ef169c13b800113aa034c4fb42798b4e09de0008a2a84eb18fc221844506a25dcc5d042698a4a000a131cea1287a08acb5a40d58b260352128c0011405091e38f92e4825313fc0b54075937200464db801513920e3c0088129138200544e483ff2236164c91789bb00ea46fa094c129137e00444db801513920e3c4e083ff2236164c444888502e205cc0a082510d621ae427d870b136a21cc91783730f6a09a41a889bd048e16943938e770ed204da128c01513922704b8182508023098c4de8011138e04a44df84ff0ac2169483a4129802a27244e08593136e0e3c094978280230054008426384d219b49ff858b06e2098a139c4ff0ac2256c4c0854a84c726dc00a89c9071e270413189bf09fe164c40d887b0f9221cc3da83b3066609cc4e3856102d61bbcb5384db0bfe18cc44c4273802a27244db80d3136909a600a89c9138226dc1c783ff0e5e26ec03a907e84cf0fac2a896d284c726dc00a89c9071e27042c9881b025321cc35484f90da638144da401593821b7c4458263002a55ec4de85a7137e1c7c4e388cb000a235c4dd89c327fe162c1f38c6907110056b4181290afe098c38f89c7138201d49ff8027097e19b426d8591088a125c1d29177274219344e2801511ea44b44df412984c61c7c4e389c109b626e43548f5d137e26d419c83a5028255a409494a884c7414c4e089b70d5226fc00284f904c6271c4da86e905e617fc91789bb0cba49144048807106a583c6e1972b2a4d098e4e088cb04a348bc4dd412987d604a44e2423389fe4ffc2c58027109e1472113c5811455088e36991f30b3a13e486f42198cf2) (q (ReplayFast.packedGroup 6 0x50419e8183062619bc0dd80b7016602c4a2f824b022a4ffcbe180b52b1e05ec052816b0372064418b83fb28664ee4869802b24ba1bdc1e74115828222940e8832a816f0c4c22a8021030616ac0a081bb067a0334000801102f20454452832b03e62bcc3609553014a28544fd80b7067504560bc831308aa00840c185ab028206ec19e866f022a02940b58bc5016e434c17d806d091d04560a086c106622bcc08a95cb01a2037a0bcc31308aa00840c185ab028206ec19e80cd00024ffc88195830cde02dc2a08179080a2f1417d827f054e034437b807502263c120c1c3132b061154010866f118616ac0d5833d06862294767832b016206dc36096d30bea060a1a1d0af27fe436c91786f712b50cf602293fe8677136ca1443138002115401080cd01fa0e2c2cf978327fe0dc418983a100e90a2e396838f13f50336010800121b619bc2c580cd025215844ad827324ee0bec17c84bf24a2434c0fd806d051617bc0bb40cda7fe0e1c4f789dd245e162c50c90db0022136c4ff866f1446165406693cf2522272451882d5293e196cba5824e819b288c50c8a35019a0fbc36a85ab088a076419d837d0aa2593a19dcfd10dc6490c456901c804300840d9833b00020cf4aed81c6867b00044ee81b3139219ec4ff82d527fe0e1c4f7949f071a09143dc879b21e207cc19e8a350d1620b4ae8865b14610cf60d989c9070e27bca4f87b9106a2634518858b05310cee01080fd0042000419d81b300ea00442c98cda867706cc03a89df139a0bcc00885932ee6033a196c13513fa527c4f643218f62449c519431390e621ec3da87c92c76277c82e89cc838f27fc4e489ef146e59ac4ee40218002273c4f8831306360acc4dd8391004227842c982c680430e1cbb08661038e15fc27b802086370004008431380022832186c0832ded0c2ea17884c860f13f43b843058cee164c270930a860320d43f1865d08d61a8c05182cf25990bf621f96f72b410236b8184fd09f6110c2bc8683025a20ec3f187eb011a4214121c78f242d0236046824504861dc217ac71f03ca3c8a00cc67700310b062c0844309c238fa0e8c2c103a10bc60a0962481c7038c3cc86b710710bae38f86fe85c7165c8b6931722dd0b7e1408074859317fc9b68074803f007c03a42c785e60dcc06742bf80d605aa048d24524ae412200fc01f012107ee00f81fa8017007c00542b9803e242a15ac01f1ee9037e00f80de80e7007c03942b3803e0ad2158c01f1c710aa600f8de2854f007cad141d1803e07420eec01f03b904ae00f812a8543007c600429d803e0c4a14ac01f29dd002600f8008850b007c62a41b9803e06e2140c01f07f909fe00f8c4a84f7007c38b4279803e529a13bc01f160109d600f8c2c838f007c6154181803e45820bdc01f184105b600f83cc8193007c60b4083803e3032036c01f181501ae00f82ea8067007c0194069803e020a033c65f0539007e000801e80a719dc7b540518cb65ca2026c4db205d0096421971a804305942bd4019a93a210c00c401f80d2019c0e3804d112e0084457801f11360e5c1d0889300ea0604448401f8b16225c033801f004a01ac03687012a3e55dc3368883212e0bbc44d83e909ea3902027c72125b501360b6889300420e8403a8245074a22fc3428371112e0e2c0298051009a013c16a934707620ccc19682f1267e033c369858d0192229a0b6c397004309d4010801f02da05ecb7542758ef61982127c6792e39087e2c891c0815302a410ec71f0dd9081e38f86e8840b0b9c2ec806e837f35440df41f589be01d20d0cfad1f5e16b47d5418d93e227f446589f4830f0a14a4f41818cba1384254949e82d319745b294072c25059e26d8679049d054632e867b05aa05a209fc7b910ee45f209bc593101221dc4b38574826b00044ed4127843a088434f41218342223204dc4ff01350046008800280870b9c0374011802209e402182a7145627dc09084ff028241542a489e713aa1544060412184ee049a021c011245e13fc2b0922327a2055c82190790b4a010a078c3332ae90046008800301e228ac0b3812905e2048403a89e70b3e033cb4c89f68023000c0788a2b02ce048403a89e7048a0e4c00893ff140a13fc22187ed144e1974825412181e228ac0088121144e19f43688135142204dc1b581650b3e1114bbc887710e61fac41a88052ade4ffc2bf8ceb2a3e0a04512413781e228ac0908a270da2279c09b89f7071e43fc43b87eb000609d409a8a110cfa00449ff88fb140a33ac2cf83eb284d04de0788720826b000c45783fc824327dc00180f11456048471589ab026a28141548126826b00449ff412181e21c84457800311ca167c5158a110d061a3400886470caa1c042bf812d106a0ed450284770242289432d9654825b202443b885681e31c7c153800301e2049e82a89e681e3000cb0082048023000c82a89f70712279c37b80030022193413a9177000609d439080c38196256a008c9e713aa004433180748023000cb7b96010b3e28ac39086d704f6004205fd28f288e0542054c561000902661c78e02812345ec104903d0d1a4fac12b8405189e312c09f92e280ff539452d406f9db601fc7df81a3034a373c7cd806f1eca0b0c152808f800201d2037c06f1f6e05840788e57028e00046b5406f80fe3efc0cc8e8f01e2) (ReplayFast.packedGroup 6 0x18bc11c80750d2605da04cc09913c10066052800315ce21dc3cd87910cbe0b5c369859700a6138426d8677003201d41c8823b23024d34137837106fe4ffc4e74019814a000c32f82d70da6165c02984d3003217fc12e818321f2239c11282ef00f61a4c06b84c30736098cac782f726da48e415a4183814a000c573865f05ae1b4c2cb805309b621dc00c85ff0cee36e4336858b0df61c041b8936d260628540b2860101da284c31f820a82d302644f14163814a1f04437816315ce000a0b1c1e7014b058c43d87c902d20264052907920aa27b2052c16310f61f2404c80a50b4a07ba0b1c0a502c601d40c1838f0375060e0b18075014a149416b8191030608fc1ba86770c5106461408a1082c7029400c85ff02d20e449698163043200441c8865f254616bc2d88190843300642ff80a507220dd410c92d903dd064612e829701420b9c16b85611f0d058e50b92d90641029605280750022197c16b8599049e441496940a5803217fc32f82d70cee4db482a80110b32136c127805310861b44a4e872c8033197c16b884b108621bc0c8816304a2211c3ea801902d241544f689cb25aa27a4a908011014a1cb2128d10903cd058e0c8865f05ae212c421886f003206ec0b196e1141d058e33b83411afe058a0c1c18303770a040f741918cbe0b5c4258191108621bc03a83912d5a21ac0f987970cee08ec15592d30d5e555c25080190376086689390550e590646421886f032201d210bc183143506ee89181ee82d306ec00c816883771b5c12e85ff042e0dc40dd909104b6028210bc6d704ba1c0c10b87210141085e2ff86d704b6181c2ff86cb0cbe0b5c33b90fb03aa085c0c5870910ee1e4441a826d047e182a10bc5ff21f6181c12e839526064db40b2905504c6086410b8a1483771b5cbcf418ba6da0a2a0b4c65f05ae212c365884710462d944e5865f05ae1b2c425884310de5b9482a859d051d056e33a940881e317fc9b6965080db062c9b1406783ce288c0338a210e3e447c021c9f500ea0b54078804280cf079c51189e513ea001436b80671352056c22d82192d12283c9e7893302d209442c5806d089a043c1584169943e1b340b489d282f705ec0dd41db8c1e076c3c1421d868201d205bca1b016e074451140b79436136c34389f501e226a432f823b2d5e210c05b961f143d03c64fa829702b603c44e9415b80ea28844e9966b25362792078c005048e087407889e4816f26a4344815b13ca02dc1618a20816f02dc4d4415b85ae00140338a210152081c199861913a61ea450e40678542019a005c3690015019e03a8245071a09741ba82e70142056c1628a1f00ce20c2162c3750cbe0b54b3795e882b7197c16a867b0d1e1a243898711141e287c6618f970c0e056c24f9556851f0a3c0f38a22851f0b5c32f82c30d12287c303828f2bd10b0e16182a100290b0e11d867b2262163416b865f143616a416185bf0b8202ac50e8a1f04a25aac92183230a0255fc16242c38b52283c089c24f0226210a150c65f2c06086416194010542211435786cd143e2e444f2823f107216a42228a0e858719e4abd8a0e85430864a00828f908e208c5b289d2843317fc303936d143d079e50d81d1830621dc0e8817b00e907460c18877106a1e6c3c8867703a227941cb95831352197c169971b049e27d41c89181269a18bc1bf89d283a327d40c1887b0f9221dc41a86770e060b5404c971b135200ac12841838e06060c6f797828307060c03a839113e9060e33b8d7f0306058a0ddc6770e0621dc0dd8075030637bc0b141bb90ee27d40c8c7031bde4b4a0c1c09506824db481e89a9141e56042ff845307962884330952113a627944fa8785143905ee0c18a1f106a19dc38181d10bfe180450e926321b227d40bd8251005626a40c881bb2d5d074641a882f0cee1c0c9f7884104a20fac01589a90cbe064434e81bb941e134c2248270832319dc26d96af13e9060e3f586770e0637bc1a0903d141e05f61f5941a82f720d433b865d09c25abc4d4824b2caa20d4270865d0cee287cb9482c1143905e615193e10b02287c33c8a210c0e136c32e869d109a1cbc2c885b882bf451c4c092ac822b527c4f74113888a086206fc99f067226c2066c50305fe05aa05bc3350e3e028205ac2c1026d02ce3909090814b136c368859927e1028616b80428057115406680210626560c00080110056167c9ff80a119c6031c05287210dee07ac0598ffd200616cc80094190dc2255a059c011022601d405a838f13e6136c222895b279e02cc4fa40b5822601d44f184db088a256c9e789e501674a2414540a5a00e40b426d80a513c502862c580a0814b0e3c4f940a18002004401580b308aa033401083132b06029408980750cde356c9bc8be5028e092c29183e707c611fc13d82a901420a3a059c00108aa033401083132b06029408980750056167c86d95830cde1bec37086e502fa06fc09c80b31b1e0a0c29c82a8816704e49bc82a118ba0b0c96583c1064a19340f340a588aa008418980010056167c780402b8306115401080cd0002004418995830b56050419e802b19c6031c0d19515014a229419581f30d820bec17c81eb2aa65b4c61e8a150516136c71740a59baa338c0a0866f02be467c8ce81eb04f2037ca8396d3178a06e403683c5256500ae22a80210b56))) (q (ReplayFast.packedGroup 6 0x4209fc59f0b5640b2021c0110dee15fc1b8802726e6086c2a9805325ca07dc02182a11351014e2d38066801f007c053867902d2115402984ed0022003c09f802702ce058cbb0858108aa13b40b490230aa6019c2d3815e82c704fc013801102c6408c75e92ad021e494406f8fd482cf19e409f80270022097416b81671ab6375487581a082cf00442c6816702c71604008413f827e1c8437d92710cde28c44d9854505ae0f440c5413f8e06006402a872110ee40a4ac2813e801f014c00f800f146e1c8400c86fb0cde26c2007c05300221154276801f014e05a4007834902c6091411f801513621a4422d866f179a48c40e78ea5074e0d3c7fd416380221154276801f014e19e40b4865d179a347c2eb85911442169c813400f80220dc422a89ed2ec204d44d882d7155621143f0878d02c648ac4c18a2f03aa59b41e88bcd001d058e4d88aab10861f9c42287e1100a27b433c865d048208ec11e80150d220e7438e88b9116e110422a858d094a2f34a9785750af20ef4183413f8df649c433788d0822349dc869910281d319e430985572e56211c422882310721abc36d4053803e029c0b4845501d2014c27682190021014e1b8805308aa00442d3818c81d3029c2c889f680a727fc81089fd13fe1b2c220865d16c2014c43b80e9106a5c642ff860726da27ea00fc0a702d21154088801f0df61c7c27680110b3e04fc4ff8e0d025a347c0c140e983ea01d4bb080e913bd04fe053801f02221bec38f80110b3e19e409f805510ee21cc3f58835100a5c54a4383eb00ea09cc922817a827f04fc0b14183888219e432e87e30fd620d441d846b242e0a6c12741638222007c37d871f08aa13b40b482271e3904fe053801f02221bec38f845509da00442cf84410cf205a432e822701b2409c68f85b92ec206940cc881913de3fecb228ea4803f007c2bf80a7088219e40b4865d0022058c2a88183027e16d440c87e30fd620d42359217194e1e3a0c1c1830b3d058e0c1859f0022060c00f857f014e110433c81690cba04fc0b1801900aa21dc3f187eb048611aa0b1c0110afe058c3f192e682c701d4008857f0cba54bc1e88163146207942ff8601146a1a3437783b510124914511921f1aaa04a20f2c65d06165caa0b1c57f0882004433c8e3f25cd04fe00f857f02a2004200fc9f70afe044405384410cf205a422a84ed003e27e409f89ff1c7e04da09fc71f03ca1bf40138207127a17fc30c89fb122e169c4fa401f88aa13b42bf8111014e110433c81690cba007c38f81e50dfa009c103893d0bfe163409f88090fc61fac41a846b242e1a8414d90ec827f169c7ac401f8afe044405384410cf205a44ff902b003e277c105823f048a092409f8163069634b2105c57f21da04da09fc9ff088219744ef80e900ea08e411f824902c621dc09f910922de0e2c4fa809913f5058e220865d0fc620d423593ef27be093a00fc5bf088219e432e81370fc620d4876801f08d6093c1c3825f1345007e00f89a3088219e43f58835060241bc03a401f803e08ec7254111814e19bc3338163134627e42df820b13fe40ac00f823f0476277c03a81110df2416a088c1630cde268c053866713f216fc10589ff2056007c11f89df08aa05a427682510b5604a42b08491022237ca00fc4410cf21974afa883910ee2114884978322de26144fa838b003e27ea128c9f7205a1bcc10cce0d204d082e38f866f041624fc10bc1f500dd082e38f938e82c705a422a816309da0bd20b1c1630df21bcc333866f0c86029c220867902d2197422a84ed002234a47f9819105ae2aac03788452bb220e41308da0832326cc2cc8190837718041be41918cf226cc02a88770fd620d4252971907d617fc2fb8c108317115460295d91f61058e337845509da00440b180d9814e167c2c080d902ce26ca0b1c71f03ca0bac0138d96814f058c50b80a71432060e0f2871f02d211542768f22814f27cc0b4865d0cee015443b8835014e032450a40a782d2197433b89f300aa21dc41a869d0bfe1a8c167966900ea1f8c00c89a70cde5ca450985dd07a2060c1c389e3071e27cc00c89a702d2015443b87e30cba20d4b3480750cee1a8c167869d0bfe19bcb948a130bba0f440c1838713c60dc44e8860905ba0b6c43d87c910e61ed4450889d1a1618fc1248469014e1d1439c83370765060e3378701259a15fc233416382d219740c58a190322278c0b1807507261ec443b88352cd227ca0b1c18b143205a432e818302c65c620c5c18b0323415450788cb0021062e4f9818b00ea278cb3589d083172844b0088cb141d060e2ff860726da28520b1c163108505a622a8db882c721bc02a89f281a30a042cf40c98d3a59a416440998d1a082481e82f1059a1014068827e80ab026402a96e100cd015633b805502c61c34064858d1511058e1c882de819303248938593144d015602a80c902c6449cbc38a1482c70e3c382977913c50326bc180a5a2de0a2a02ac0190bca0294b7292d32f0601d41c5838f031626844f6861b00aa05040648e5a814b1c0c2cf40998cee47cc82a82168033029400180a503a2058c00c80a50006197c16b86d30b2e014c2708ae710ee1e4404c84db02d2134c0c180a3245d060e05280030cbe0b5c369859700a613849ff8098814719b4224865f06e21bdc5dc80a304de) (q (ReplayFast.packedGroup 6 0x33bc0098ce9005e312428c8c8119de00bc624800918b6012c0828060809733bc67a85b30846002462d826928810126070801319d2002462d804700b617142e1872500be1d9424b849b026633b4292927c805f004c674800918b6011c01b8101009233dc02585250a5600bc6768c3324fa038424b805f01160664637405f8b8a170c5fb404b809233dc0048c5b020200dc211801319d2011c2e285c310921d943b687251002021402585b319ea538c6098087011230cc0d78c6e8097016c2ac404980120c0c62d402f802633a40048c5b0a4a14ac2608cec8027170c2df8013005e328c679402f8026170c2df83d7009633bc21b8c8102c203e4034820d009231242108415005e33e4676878105724a643bc8cdd013a3272025c0130b8616fc30a40498026170c2df804919f210841eb40498026170c2df83d7087605742e285bf00c6107420a8cef19da09dc65f8c81005e03e43c0806925321de464e81df04ba099408d8c128027004c64040318b8a17040ae8d33016500be2e0841f083a108420a8cf319de33e4676816101f20abc94c8cb1041e3272009c7bf0ec2002462d8013189200049b140138f9a1d8c0048c5b00b650dc07f8130801300bc658803102aa012c6748009041a08541088cf9197e060407b8c808013004c6248037009633a4018802f196201240048cf300b617142e081f90f0e017c116806b197e020467784230e6e0384640819b1865020621880fb05d101ae018805f045a17142e0802f196207e43bf8013189200dc0258ce900920024679805b275e33bc2188c371901017e2e285c1005e32c40fc87810ef2012c674803102aa002467985bf193a2a1412e805f0846109c6778cf904ee08d465f86a504ca304a02fc5c50b8200bc65881f90f021de42df8c9d150a00c4009878910221e1c6248037009633a40aa804900b61cdc06d81dd19f2185c36b82d92cb232fa009c04b19d200c418c8012809700c418e8ce502aa00bc658800919e617142e185c10b7e107c0358215042233e465f83d70fa61f343c387d703fa0a946198d59085e33b41fa8527036a33da018c02f1962002467985c50b82337410981f90f021f3c018804b19d100c666e802f1962084c2e285c103f21e043ac800919e61e24408805f19f226046248779013a3274aa780310052016c00081250102040c0d48c6e813b17142df830903c101ae2e285c1005e32c40fc87810f9e0024679804b8b8616fc651402f93020c9c672831f19ba0c940048cf300b6312401787ab1066012c674805f19f208a421a9713193a0c2442d8cbf1902054c07b806880bf17042df86d90442109c30b404b80120c7c192802f0fb2312401b8cdd19e617142e185c10b7e0f4420f83d70fa61f343df877d0ec2017c64e81cb1d7205ac90f806b013a0214676804b07ea1c8c293810319ee06ac637402f9892337467985c30b7e1d643bc87cf00be3274868816b005e328c674402f8a1e547a004cc811302312402d85c50b7e036467c8009197e03c43df80cd19d2142c06a81c5022e32740178cdd19ca0c240f0978510b503c64c081091891036606c8981189203c467480cd0f7e04263b08109032631ba084c05b02060422078c5c50b82142c0e28cdd044207e4658832502d503664c08c4900b61e043ac87cf019a33a42898cf5032631bc081954c81ab10cc004954f0bb608bc01881cd052a39cca5a40cd8b8616fc1eb83d90c2a104c22a953719dd016e640805b19e605340a48c491302316a02dc05b18b60514624814301890186baf8c6e80b7016c03085c50b82064c0ce819b18de3394619808b019a32c40fc8753296503360a1831f19ba052c0628c48816707e465840a79302256a049c4ff0ac2256c93b80cd028e260492883e707c601f400686270ddd014e0658d0c809b160c06a401fa45e162c1f389490e41003e00f80a702d2010c008804d11ae183c007857f00a605e42c681e480a7004402686792c2a2134397854507a2014c2d38122802b580400a40538afe15442c885b4801f007c05381690086013433c854507a2003c93b810d0ac60312007c00f0e0219240218169003e029c0088679009a15141e888d7000a05e40338df30125013600888cb002216042c8804d13f22874b00815100e9013600886790582206400885910b0216e200fc043003e003c05384410cf205a4008804d145e547c2bf8e3f101220642c8821f248a16d427b8a210aa2169c83a404d93fa19e432e85cf009a20d434e96690bfe24ec9b68014809b004422a8bcd13fa2024026960100ea16440a8404da48a2882021c00f003e010c4fe8a3700321c8496d89b08087003c00f80b3014e007c0078043002201342cf80a70022235cb0a884310de114c51184ff0cba11040b487e70cf2183c3fe8267094901364c58a30808715fcb5c400f8086003c37b857f003e029c0b4845509da004402693731a52169c2c680a702d2288492281831011013651b8d2902c627f2021c00f0dee029c0b48455008613b4026845509da05a40088d290afe029c4ff902b02be114a026c0110dee15fc1b880270436154c4fa8591205a07dc0294043801e1bdc37c857f003e029c0b4845509da00446948043027e011406c92e502c627740e384ff0672092c7ec818901e25b4c04c8f3f0099058e02a859902bf060c43b40d981b2) (ReplayFast.packedGroup 6 0x1f6cb56845325d245bc03a838b0086278c50a84f9061d010e000801100361b2c824885d10de5ab403a8341051602440798a08803700044ff86d721b6283400d85ff000200440488a23044e110c82a89ef008628d4100804b00ea527c0c387bb0d62446c9054043800241544f783390d8e1704366833f0dba061c27e84fb10ca217c03a882f100a1e9406882810af247ac50c81730cfe01642f5401b800227fc00886d721b628340488a2309fe41540948bc513de0bec06c80db003601d418680428037000451a86cd13fe0ce436b86c70036061c0ea90fb2ce5036e0008a2320aa4db40e340d9800227fc0088091144641544f78227067226cc1bf8665071208fcb3d800900ea012c1408a351432496c33f84d514625ccc41e40d5a8421b6c9f489f881431b3405040cd813a003c77389f080630e2405d803081930bcc4b040c58722023a05ac00f014d02ce00789f0814f28344f8801913490286303815a813b003c505409986e255dc05d40938cf25aba045c69121ed0226276936f08e6063a043c581088619dc05a40858b4a434a040cdd31b560c246de407193460e3c4d04065a7a204a42b08a3b02ae4792031c02b0f25012e02582f1207a094c12b82fb18790156221858109c2597c09b402d9dfe3c042d78efa804f00040104013802626cc0088055134e19e426d802d11a2009c1e88545166a26c2013c9a70022004c4d9858b245e4ffc38f8027136249dc46b89a8805b015400989b30b160f9c8318063089a4ffc016807717ca427c246402d87ce19a4a1a906327fe009c0164063a4860f9c3349149092610e49c940558026018a022d12100b5004e00985930021004e00988d10102162c91793ff002601147aa88d10cee21f4440845500aa26c4b72895d0c1e5e3499b887707a2053c20f883524ee1a7434f812713523af40738ae500ca203c2c48b5280ab4ffc336801113463d54381858b071201544d4809312b609cc4d38071021e494437785ef088a136c0c8405580aa21dc41a91d31eaa23442c58085135e304463393cb00a2269c1e884d322c5021602a8877106a19dc12680c909b6269a022c8d10aa20114bc68011135226c457386d30dca21d43fa8533025e0e241cb92f881031b240104013802626bc94889b101021b1c0104081802626bc94889b1248617fc99b80df1345004e92185ff20c60f9c917858b0bca004c70f89a724ee319c4d44079825e4552038c0a70221018eabd89b280bf19dc82a848316ba0742010c021001e273c9ff805f00c601b6015838880bf01b42c5805e80db008400789ce804301b44e7858b004101b6010857f00c6277403889d308864464342867d00d901c62d2801100c627742c980210afe050454489d922de21e439792490b6d008601089cb00bf018c4ee89cd00325d844cf402180c6277400889cd00320e3c4cf805f0042018e03c80630e3e04d2031c01100e200144e98553010215fcabd89d1001e136c46b89cf13ae12fc83183e70a36148c0ec8503028e27645f2868900c602b40e58072810301c44e9957b0cd6274203cc0792af6274203cc011092e003c4e7807113a6136c2ca83a52312276422286d503e206ec2ff924313ad01c62d3957b001e08cc4e7406d843a2762014c299005101ae12280e32631018e2fe957f0bf1018688f805a80bf1604182405b85ce085a025c3a1013101260db8120808f166c1724037850204aa01ac6f7255900c600080351c5a00c46238e66806b07ac77c40319df205040c98e9d006e00c47fc819b1bb6011c0008e2d02063fd40a6808b024a1d5c3b78175069200d2023c0311ff200dc7fa80030b62264c7f94037828200c40c98153006e03147164037a6e23a7489a8ff91b2200d6008858f00cd00c60cf8ef8805f097405040298b16004e33483e70892124c8b180f5212e00a4acd40098012316c01b8c49020201246798031111e1d940098ce9005e10c42e08035092e01c4676804b03ae304a01ac5c30b8a002462d80371892040401a80470e4a1d640098ce9005e10c46e68c1300da021c67a8c3308fa54c2024c05b009230cc0098ce9123a00ba02dc02f009230cc02d8ced0012316c01b8c490b86170424b84b719ee14bc1fc87dd0eda2122024c5c30b8a002462d80371892040401a80470092304c04387250eca522a02dc049182600bc0258de11901012e0048c5b006e31240808035005e011c24b84b318660374043805e8093004c6748565005d00de0098ce90a2e33cc64080371826018401880350012316c02385c50b86041404487250eca223a01bc01319d200d401784310012316c02385c50b8616fc23f8e7118de041464081591bba09e4a7b9301193a0834042825d2c1900c6292802f002633a4004803118b500d6017801319d200dc01c8035189232746098ddd190100c6294852b19ee0474676402f9902004c674802f19e610cc677800918b6011c02d85c50b8605840258c6f020a018c609803501121c8c3ab8049186603ac034803126aa3122024c00918b6041402440318b8617140048c5b009631bc0828063182600d402380890e4a1e0467780e5002633a40178cf30866016c03c820d0e6a00c42128cf880c700bc9b88cf2809700bc679804b26e2304a025c02f19e6004c674851319ea002462d851718920404677805b053e0654619402f9902)))) (q (q (ReplayFast.packedGroup 6 0x4944717921f078a434c05781fb001a0a4403a80c5059e1ab44f74043807e01949114041807e13b42c58035807e19bc37d95770ac201045f281470069010601f81290d821584b6982fb05f205043378041054e01cc05883c503710106088895b013649449f3403f8b4a41e482a803d004e001c00a8001002228dc4f68593058e0b7a01ec5a720aa009c003801505460004b008075004e198c4f6403990fe0c546a6804d1b7100be50c8a3507de288a014c3750cf2136c16b93692d5d009633a95230049008e38f8007223e00ba00dd17300dd00361a0804b0b55001e00a8023000e0004006858b016500360038001003627fc2bf86770022162c4f88f51010e110c32e805513f204dc88c83d1106a27d482180510ac213fc4c0800d13f5001e000801b13fe004401c8e0d0cda4ffc01e976109220d7c4d18165025227d490380ed103e10fc222800713e61a2c01489fb199227e201ed3ff003601b201cc0390002004400d89ff0b2619dc69a803d13be0bcc01f80c313ea1b4c27c911920da027c318844310861b244f883d313f100fe4ff867713e602cc222812d00565c3c4d1403d8002004400d89ff072e017a01cc039007a12440008011003627fc2c989df05e600fc4d18a530712033c380951f00ea190c32489f9074256747ab403f802227fc2c986772aee0dc40678075005602cc17e85a5223227d201ec0390002004400d8e0d0922018a01cc001003627fc0088165007238349ff837100da5d841af89a3025227d42d580ed240e03cc014863f0f1607d491589f8807327fc6db89f50b4a02cc336870120aa01b200dc01b00721c7c11b857f050e00044ef82f327e624fc4f98075048a00f401f8809101a1fac417918306a20e2c8c4969b13f6011c033403fa7e627ccba989f50b4e384c020403d86e24b6c05d4039802a008e00089fc8037005400089fd0e3e091c02240158d8e000400d801500460c6c4ef957b13e602cc2c88445092205949ff835f025227d4367855327da495c06a4023803600e4abd80230672005400086d7063600f40f78a0f000a154c2c7803f176a4a6c4d3916706fe0b5c0278f86807f006c18d80390d9e41242a9885d0fb601e4299403d8636164401c905505ee006c18d839f06720004363803f065600f409780430d9e41242a9885d0fb614ca021c1f3016e569c03a8209143d00fe01c905500364a6c1cf80010dae459c01f80b700ea1244b0181af011500fe18d80392092217c40284450bce4fb201cc01500020c6c01c80672092154c433872f00b2278c26d85950b7500e600a8001003600e4abd89e28073580404785a700021b5c24b803e8047005400d802300020c6c9b980310b52169c33789e300ce1bec2bf866a804700049728060802b0004008800100360d24abd801500d2008c03386c713e6154c93689fa8047010c32f8069002a006c12e957b06f208fc17986c70bca1a240118b83126a24dc5bb867909b6164422281db01d22e14ba085ff2e56211442187b510721f9c1ab85c30b8a12940b981712dd20fd2011c0010022154c367801b0d12179403480050086197c00a825d2af60de417986c70b1e13e404286c50c76170c2e28635004605cc0b88091266a14d41f596770bfa17fca1e916d194a219401c88350e4a5cac34e87d909ca0fca048c7f70fb61fac42e86db0bfe17dcba083eb2e1a2dea042c4f90aa61b3c17986c70d761fe499a83eb2cee17fc135406980360d2436b80012af6169cb008075007f08cc066401580360054344969106920c6c000803f0aa6019a01fc6d70036010c12e83392cf60054abd8001007e021403a403f8dae006c021825d067259ec00a86892af60244165919524f65cbc03482ef2702057404783a705124eec1d586f703d21bd482f9279015a00fc05c83e081230d24021825d06720de4b4740858ad65652027c57f009e51e4a3d916709e63a12027cf77027a1d747e94015802a0ce4021831b2cf6006c12e957b00021b1c36b82d70cbe1acc050804f2092219441a824f1429013e5f18acd0cce013a00ac339008659ec00080150035013e1d286912c0624cc14295ab211e07fca1f84c680870004008804f00860d2400089a300ce154c36782f306920004363805913e602cc46b858b01aa27e404c885f0f4a0a7202cd57b0035013e00d80430002169c119957b0165010e1b9833905e6006c00086c700861b3c2a9904910be21743da87a50fb6527c18880752c06311c2c6853280870d2400d800100ce5804b35807480370004008801b0d96010c82a8141009e016443b88750fd6208c5b290470bfe1544042804b25b201d42cf82c70d0a278c0be9102810b000400d86cb009e010c02c88751046411c2a88b650bfe050482a80910c06034c4f484ff2206498c04285488123034c3964059a0aa1b2cb56807501a2012c05292e8809f010c00d8001002213fc2c986cb0d8e013c4fd867d22de21dc43a882f104601642f482670db50166000804f0c0e27ea027c01b0086415436b800113be1b2c025807511e20dc402780ba80871b5c000801100361b1c077804313ea01644fd809113e62d4c86d8e0c8123154c36583410d1601d434293db044621d41f5926880b3154c63682e30c0621e42ff89f9278e490c706404381de000400d81e70002004400d86cb0aa64124060885d10de) (q (ReplayFast.packedGroup 6 0x1d2006c58f0021002629280090036001c008838b0e42000c31290cf003a00d41738def0042051c1c480bb004e35bc015800d00ba09ec0c2822b0959003609d802100061894867803505ce0e2c2d5800d04c6563c041827124720c644b2402b80064ffc8b9402780061c8431290cf003a02ec1c48147006a0b9c461976d023200ccab28257012e009c2d5800d0d2655e4024840d044a56d44ac402780060b9c01b84ad0eba1b9402e401d80060b9c17b905b0cc2095498186f50dee007419483310dca5eac0d58d5a803b0adc101816d02ed002600d80070716000c38f82e700ae002417b930322ce57b2004c00300361c7c008957b007a26c44f68a170cbe0dd411f84450cf2136c049884510720e24004401b800e0e2c00d8719000600749179172803b000c1738525003a001c00d80270716035c26586552af2000c10182b5098600c2013cdef003a009c00182e7071612ec01c8403005600b40d59303006100e601a800305ce0d0420640358006557a016c01d00060b9c1a090d90c4a433c263832f1ade0bbcbad82ad00f605dc206866d1186007c82d86f9180900ae0018625219e0b9c11882ef00f610341e5802b1ade1984461402b800606ac18c92ef0061009e0018625219e3cd200ecdef000616ac3ae902d245e36e200dc0030c4a433c17380070716004429286910d1a1a4caaf82bd0b561d74207880303824ddc2628a18800f001c292803f00360074014802b0e3e00440018005005a3af42c582d7004e3e542d98ecd1f22338cabd80c6804f4ffc336800305ce189486780271ca500b6001802d1f260b5c005402d800618948678efc8057006c00e871f008200a60838010803b004400e8107003f000c053401d803a00fc00180190025007600d803f0022163c0038525000626cc16b801d0cda1c8400193ff00523e5c7c985ab0dc2007c7cc8a310c0228d4126838880534ffc001858b0cda00441738625219e00a401685ab0d2606f4afe402980060b9c9ff866d004f009c3ae401d800626cc01f82d70cda1154008858f000e14942a8858b27fe00741738625219e393c2d5802789920e2200ec0031f2e3e542d585b3092e3b347c88ce30332068c01d81e31d1a371c9df8d74803748bc00b8003014e00fc00b80070022000c922911b07fe26cc27082d700363ffa00bc00300c1001e01f8011000e0ffc88d92450006002c00c80068017004c4d24007800e0e944ff800313660e8403a82d1047600442c7800b05ce19ec32f80ab072e27bcba48029002e334c7c486f71f7215cc4cc934d00d5005e16881a51d96000c1c4400b80060812003c3a50022001c2c08a0d27fe002c4f7835b0921002e0088581141a4ffc1b88003136627fc95090890f82581a003c4f90022163c0018577101a460c00383a513fe26cc95089ee800f0e5403a84f90022163c2bb8809106a1e442928003052e19ec0fa82e7000e0e644ff89b302a2016cb5780a709a6028c9ff4007800605bc7dc858b073e02d2001d5db006a0074001800b02ca010c07780270002001c0338075051a005c2c0802b0089005e27c825913de0dcc064400b8742002c1c380168017011c005824b003a00e433787010dfa02f408c86e321ca585c96682931652467c0df831902fe01fa005c01d008600d4026804b0b5606c4b7b844f0016013a025c027003a01341d080bd00a2069c01c804b049619bc00383ab05c2560c1e0813905260aa430f81ec80a301341d0866f0e02012c021803503865b348de80270002001c1d580891e3e4ffc6dc404d852e007402180350cde09741c380ef004e0004026828304fa013c02881ad0576073c085805480a30e1c026804f04fa0a0c0008027008600d4077804b052e097402882bd0386260402acd4b0f1e0202028c01d0cde074a027c01d008600d433785ab0d26074a026c01d0496010c01a866f009a16ac0e481b12e15013601a8027000e010c077804b07423492025c017003a065cac140178002009c0258016803b0004013801d0097010c015401d800e00d40218def0006233c033801700ea0a340229245101a446c8c183ff0229005e01a806700060254025801713c21cb4221858114b1005e01a8003000e025427c8373071e007450482b3002e2802025c035012a019c0018043141a28d442882b31431011e0218035056616aa022ca0d058e2782021c00100721c7c9178039048e1c7c11b8021000e00442bf80a926e60ccc2c68043127e01d2021d57502a22782020c03d141500e60008011007200d401080151442041c505403f800e273201cc001007200f600a8020807300e451b80350b165d844f68005097e00f403a845b089a24cc13f82be807b008433189fc807300d451080110b1e27f401c8a17036601d496988730f6a03f41964039806a047c0088703144213e44fe8b53221215fc43a9761245e00844f68beb071e28bc00b93d3146500d612e8001004e004400a800720aa00f401f859f006a28dc4f68a1706e60e3c4389341103621cc3da8d0b0c66436c45c88b714162f3404640358ac200d42c58041007e04a4360803d2da600d482a8027000e000400880430dee00e402286ef1476410c0f581471dc2432c03e807707420bb2022c03d20aa0004008803f02521b04b698043007200d437b804105f6050483c8027000e19bc1998189068a) (ReplayFast.packedGroup 4 0x28d2003c019007d001601f800d000e0e2c29280030012001400b805b00de007487c85ab00363cd200ec2d7004d006e001805b052e004429f96b3233a369c07c80eb205a37a4270862c802f005c002c0050012003400380110a4a006c1468075004e0b5c00c89ef047e00741a08a350cea00a4055801e8053000c3c94027800601c44d9401b800a00240068007071600442928003003601d40fa83910cc226cc32f823b0cf602ac506866d003a112401386a309a600a4830910b12da05dc37b93872bae545c01590d92b2100ae0cc850b1d0900a613a8660804f14940068009000a000c00d81f5000e01d41c889b304760074008867b01562834330838b108a1e340138275089219b48308177096a028a013c8450f1a004403a867b001a000c0fa89b3047602ac5068525003a112424b866d000e0e2c330827520c205dc1b880a309721d1cad2401d800626cc32f80110b5628646698112803700243af80050a4a002487c85ab00360034003838b0022000c17b86612606483c3998165213a007401786772dc6160400c800a803b38d46238f15032639b200dc721000b003401e800700221494001871f1362001401484f90cbe0b5c505957b142e093c26d8679088a211442188050fce15d42be84a50afe05941f784bf092228cc4f69581071a))) (q (ReplayFast.packedGroup 2 0xc4d94007800a008400a80070012003403385a7002e55ec04e40178ac21c7c06580be801b001c0108015000a41540118a208013008400a800500064ffc91783890e3e41545104007800e0014511800920aa27ba004c007000a288c27f8011007e000c1a4823f07124ffc50684430cca0b5c05a80250fda) (q (ReplayFast.packedGroup 1 0x2e0038003002500160038005000626a2004c007000a000c4d48009000e000c01e89b0801300440048003000e004c005800f010e16940294009800e) (ReplayFast.packedGroup 0 0x1000e000c01080151362002c0028009000e000c475800f1349)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39335 : (runProg 6 (evenMask 217) (s39335,get4 s39335 0) p39335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h45 h56 h64 h78 h79 h90 h91 h96 h106 h109 h112 h120 h123 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u126 (R u121 (R u106 Z2978 106) 121) 126)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39335 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,Z7788,(R u1 Z5 1)⟩,⟨(R u91 Z952 91),(R Z4838 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1802,Z5954,Z1802,Z1802⟩,⟨(R u56 Z2667 56),(R Z7076 u16 16),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3979 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1115,Z5159,Z1115,Z1115⟩,⟨Z1965,(R Z6309 u16 16),Z1965,Z1965⟩,⟨(R u53 Z2819 53),(R Z7301 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4286 u90 90) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1290,(R Z5357 u90 90),Z1290,Z1290⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6594,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 (R (R Z3209 u122 122) u125 125) 126),(R Z7458 u16 16),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨Z659,(R Z4656 u112 112),Z659,Z659⟩,⟨Z1512,(R Z5607 u96 96),Z1512,Z1512⟩,⟨(R u45 Z2350 45),(R Z6828 u64 64),(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨Z3500,Z7643,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R Z7832 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z4873 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z6014,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2707,Z7126,Z2707,Z2707⟩⟩,⟨⟨Z225,(R Z4007 u78 78),Z225,Z225⟩,⟨Z1137,Z5223,Z1137,Z1137⟩,⟨Z1992,Z6370,Z1992,Z1992⟩,⟨(R u56 Z2882 56),(R Z7369 u64 64),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z452,(R Z4393 u112 112),Z452,Z452⟩,⟨(R u91 Z1378 91),(R Z5403 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6658,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7477 u16 16),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4754 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5656 u112 112),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2418,(R Z6873 u64 64),Z2418,Z2418⟩,⟨Z3547,Z7663,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),Z5067,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1874 53),(R Z6098 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7170,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z302 u15 15),Z4122,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1174,Z5257,Z1174,Z1174⟩,⟨Z2021,Z6454,Z2021,Z2021⟩,⟨(R u121 Z2944 121),(R Z7412 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4446 u96 96),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1420,Z5527,Z1420,Z1420⟩,⟨Z2226,(R Z6710 u64 64),Z2226,Z2226⟩,⟨Z3372,Z7506,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4777 u78 78) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u1 Z1668 1),Z5701,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6964,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3614,(R Z7687 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3860,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1084,(R Z5116 u96 96),Z1084,Z1084⟩,⟨Z1939,Z6210,Z1939,Z1939⟩,⟨(R u53 Z2759 53),Z7253,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4200,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1209,(R Z5331 u90 90),Z1209,Z1209⟩,⟨(R u56 Z2044 56),Z6502,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3095,(R Z7438 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z590 68),Z4520,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,Z5572,Z1481,Z1481⟩,⟨(R u106 Z2271 106),(R Z6790 u16 16),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3420,Z7574,Z3420,Z3420⟩⟩,⟨⟨Z888,(R Z4814 u78 78),Z888,Z888⟩,⟨(R u106 Z1746 106),(R Z5801 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2610 u122 122),(R Z7021 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3672,(R Z7731 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R Z7796 u64 64),(R u1 Z11 1)⟩,⟨(R u91 Z961 91),(R Z4844 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1813,(R Z5970 u16 16),Z1813,Z1813⟩,⟨(R u56 Z2672 56),(R (R Z7081 u16 16) u64 64),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3983 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1122,(R Z5175 u112 112),Z1122,Z1122⟩,⟨Z1970,(R Z6322 u16 16),Z1970,Z1970⟩,⟨(R u117 Z2843 117),(R (R Z7306 u16 16) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4303 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R (R Z5366 u90 90) u112 112),Z1302,Z1302⟩,⟨(R u106 Z2163 106),Z6610,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7462 u16 16),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z669,(R Z4672 u112 112),Z669,Z669⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5622 u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2374 u42 42) u62 62),Z6839,(R (R Z2374 u42 42) u62 62),(R (R Z2374 u42 42) u62 62)⟩,⟨Z3506,Z7649,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7839 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R Z4886 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z6030,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2716,Z7134,Z2716,Z2716⟩⟩,⟨⟨Z250,(R (R Z4021 u78 78) u112 112),Z250,Z250⟩,⟨Z1152,Z5229,Z1152,Z1152⟩,⟨Z2003,Z6386,Z2003,Z2003⟩,⟨(R u57 Z2914 57),(R Z7387 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4398,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5411 u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2196,(R Z6669 u64 64),Z2196,Z2196⟩,⟨Z3325,(R Z7481 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R Z4759 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1607,(R Z5673 u112 112),Z1607,Z1607⟩,⟨(R u79 Z2447 79),(R Z6883 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3568,(R Z7672 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3829,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5076 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),Z6129,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),(R Z7190 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z307 u15 15),Z4146,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1179,Z5267,Z1179,Z1179⟩,⟨Z2025,Z6469,Z2025,Z2025⟩,⟨(R u57 Z2955 57),(R Z7423 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4466 u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R Z5535 u112 112),Z1447,Z1447⟩,⟨(R Z2238 u123 123),Z6740,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3380,(R Z7511 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),(R Z4783 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5722,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6976,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3619,Z7692,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R Z5122 u96 96),Z1093,Z1093⟩,⟨Z1947,Z6226,Z1947,Z1947⟩,⟨(R u117 Z2785 117),Z7259,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4220,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1231 u120 120),(R Z5339 u90 90),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2052,Z6537,Z2052,Z2052⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z7442 u16 16),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R u45 Z606 45),Z4552,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R Z1496 u125 125),(R Z5587 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u106 Z2282 106),Z6796,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3427,Z7594,Z3427,Z3427⟩⟩,⟨⟨(R Z911 u90 90),(R Z4820 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1761,Z5808,Z1761,Z1761⟩,⟨Z2634,(R Z7035 u64 64),Z2634,Z2634⟩,⟨Z3683,(R Z7740 u64 64),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7814 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z4852 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,Z5986,Z1817,Z1817⟩,⟨(R u56 Z2679 56),(R Z7106 u64 64),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3988 u78 78) u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1126,Z5182,Z1126,Z1126⟩,⟨Z1974,(R Z6338 u16 16),Z1974,Z1974⟩,⟨(R u117 Z2847 117),Z7343,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4371 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R Z5372 u90 90),Z1311,Z1311⟩,⟨(R u106 Z2171 106),(R Z6626 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3245,(R (R Z7467 u16 16) u64 64),Z3245,Z3245⟩⟩,⟨⟨(R Z676 u16 16),Z4690,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1562,(R (R Z5635 u96 96) u112 112),Z1562,Z1562⟩,⟨(R u45 Z2403 45),(R Z6847 u64 64),(R u45 Z2403 45),(R u45 Z2403 45)⟩,⟨Z3531,Z7654,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3791,Z7843,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4893 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),Z6054,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z7142,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z264,(R Z4026 u78 78),Z264,Z264⟩,⟨Z1158,(R Z5236 u96 96),Z1158,Z1158⟩,⟨Z2009,Z6409,Z2009,Z2009⟩,⟨(R u57 Z2921 57),(R Z7399 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4420,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5514 u96 96) u112 112),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2210,Z6682,Z2210,Z2210⟩,⟨Z3339,(R (R Z7485 u16 16) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z747 79),(R Z4765 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1628 u64 64),(R Z5687 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2459,(R Z6934 u16 16),Z2459,Z2459⟩,⟨Z3587,(R Z7677 u64 64),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5087 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),Z6162,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),(R (R Z7201 u16 16) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4168,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1184,(R Z5292 u112 112),Z1184,Z1184⟩,⟨Z2029,Z6478,Z2029,Z2029⟩,⟨(R u57 Z3010 57),(R Z7428 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4480,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1469 u61 61),Z5553,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2242,(R Z6779 u16 16),Z2242,Z2242⟩,⟨Z3386,Z7520,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4788 u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5735 u112 112),Z1712,Z1712⟩,⟨Z2575,Z6982,Z2575,Z2575⟩,⟨Z3635,Z7715,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,(R Z5131 u112 112),Z1101,Z1101⟩,⟨Z1951,Z6262,Z1951,Z1951⟩,⟨(R u117 Z2789 117),Z7281,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4242,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1235,Z1235⟩,⟨(R (R Z2080 u112 112) u120 120),Z6546,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3103 u123 123),(R Z7448 u16 16),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R u45 Z618 45),(R Z4596 u112 112),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1500,(R Z5593 u96 96),Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R Z6805 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3446,(R Z7622 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R Z916 u90 90),(R (R Z4826 u78 78) u96 96),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1787,(R Z5842 u112 112),Z1787,Z1787⟩,⟨Z2646,Z7058,Z2646,Z2646⟩,⟨Z3696,Z7756,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R Z7822 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4858 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z5998,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,Z7115,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z213 65),(R Z4002 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1131,(R Z5197 u90 90),Z1131,Z1131⟩,⟨Z1982,Z6354,Z1982,Z1982⟩,⟨(R u56 Z2871 56),Z7358,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4378,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1370 91),(R (R Z5397 u90 90) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2180 106),Z6646,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3259 u123 123) u125 125),(R (R Z7473 u16 16) u64 64),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u79 Z735 79),Z4726,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u91 Z1592 91),(R Z5642 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2409,Z6860,Z2409,Z2409⟩,⟨Z3538,Z7658,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z5057 u90 90),Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z6078,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z7160,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z277,(R Z4039 u78 78),Z277,Z277⟩,⟨Z1163,(R Z5246 u96 96),Z1163,Z1163⟩,⟨Z2013,Z6434,Z2013,Z2013⟩,⟨(R u57 Z2928 57),(R Z7405 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4436 u96 96),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1407,(R Z5520 u96 96),Z1407,Z1407⟩,⟨Z2217,Z6694,Z2217,Z2217⟩,⟨Z3353,(R Z7500 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4771 u78 78) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5693,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6944 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3594,Z7682,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3840,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),Z5109,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,Z6186,Z1928,Z1928⟩,⟨Z2753,Z7238,Z2753,Z2753⟩⟩,⟨⟨Z330,(R Z4192 u90 90),Z330,Z330⟩,⟨(R u56 Z1198 56),Z5306,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u56 Z2036 56),(R Z6489 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3072,(R Z7432 u16 16),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z583 68),Z4494,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1474,(R Z5566 u112 112),Z1474,Z1474⟩,⟨(R Z2264 u42 42),(R Z6784 u16 16),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3413,Z7528,Z3413,Z3413⟩⟩,⟨⟨Z877,(R (R Z4794 u78 78) u90 90),Z877,Z877⟩,⟨(R Z1737 u42 42),Z5746,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2585,Z6998,Z2585,Z2585⟩,⟨Z3644,(R Z7722 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1107,(R Z5141 u112 112),Z1107,Z1107⟩,⟨Z1957,(R Z6294 u16 16),Z1957,Z1957⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z7292 u64 64),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4260 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5351 u90 90) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6561,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u126 Z3204 126),(R (R Z7452 u16 16) u64 64),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u79 Z639 79),Z4618,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1505,(R (R Z5601 u96 96) u112 112),Z1505,Z1505⟩,⟨(R (R u45 Z2319 45) u61 61),Z6823,(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,⟨Z3489,Z7639,Z3489,Z3489⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4832 u78 78) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1791,Z5854,Z1791,Z1791⟩,⟨(R Z2661 u123 123),(R Z7071 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3722,(R Z7767 u64 64),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,Z7791,(R u1 Z7 1)⟩,⟨(R u91 Z954 91),(R Z4840 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1803,Z5958,Z1803,Z1803⟩,⟨Z2668,(R Z7078 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),(R Z3980 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1116,Z5164,Z1116,Z1116⟩,⟨Z1966,(R Z6310 u16 16),Z1966,Z1966⟩,⟨(R u53 Z2820 53),(R Z7303 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4290 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R Z5358 u90 90),Z1296,Z1296⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6598 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3211,(R Z7459 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z660,(R Z4662 u112 112),Z660,Z660⟩,⟨Z1514,(R (R Z5618 u96 96) u112 112),Z1514,Z1514⟩,⟨(R u45 Z2352 45),Z6829,(R u45 Z2352 45),(R u45 Z2352 45)⟩,⟨Z3501,Z7644,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,Z7833,(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4875 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z6018,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2713 u120 120),(R Z7127 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z228,(R Z4008 u78 78),Z228,Z228⟩,⟨Z1143,Z5224,Z1143,Z1143⟩,⟨Z1995,Z6374,Z1995,Z1995⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7376 u64 64),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z461,(R Z4394 u112 112),Z461,Z461⟩,⟨(R u91 Z1379 91),(R Z5405 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6661,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3317,(R (R Z7478 u16 16) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4755 u78 78) u96 96),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u91 Z1597 91),Z5657,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2444,Z6878,Z2444,Z2444⟩,⟨Z3563,(R Z7666 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3826,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),Z5072,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z6110 u16 16),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2737 117),(R Z7171 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4126 u90 90),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1176,Z5259,Z1176,Z1176⟩,⟨Z2022,Z6457,Z2022,Z2022⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z7413 u16 16),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z546,(R Z4457 u96 96),Z546,Z546⟩,⟨(R u91 Z1429 91),Z5529,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2230,(R Z6716 u16 16),Z2230,Z2230⟩,⟨Z3373,Z7508,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z756 79),(R Z4778 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u1 Z1672 1),(R Z5718 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3615,Z7688,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,(R Z5118 u96 96),Z1087,Z1087⟩,⟨Z1942,Z6214,Z1942,Z1942⟩,⟨(R u53 Z2760 53),Z7254,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4202 u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1211,(R (R Z5333 u90 90) u112 112),Z1211,Z1211⟩,⟨(R u56 Z2046 56),(R Z6530 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3096,(R Z7439 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z592 68),(R Z4526 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,Z5576,Z1485,Z1485⟩,⟨(R u106 Z2272 106),(R Z6791 u16 16),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3422,Z7576,Z3422,Z3422⟩⟩,⟨⟨Z890,(R Z4815 u78 78),Z890,Z890⟩,⟨(R u106 Z1749 106),Z5802,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2611 u122 122),Z7024,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3675,Z7733,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7805,(R u1 Z12 1)⟩,⟨Z966,(R Z4846 u78 78),Z966,Z966⟩,⟨Z1814,Z5974,Z1814,Z1814⟩,⟨(R u56 Z2673 56),Z7083,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3984 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,(R Z5177 u112 112),Z1123,Z1123⟩,⟨Z1971,(R Z6326 u16 16),Z1971,Z1971⟩,⟨(R u117 Z2844 117),Z7333,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4310 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,(R Z5367 u90 90),Z1305,Z1305⟩,⟨(R u106 Z2164 106),Z6614,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7463 u16 16),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z670,Z4674,Z670,Z670⟩,⟨Z1553,(R Z5624 u96 96),Z1553,Z1553⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6842,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3527,Z7650,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7840,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z6034,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2717 u120 120),Z7135,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z253,(R (R Z4022 u78 78) u112 112),Z253,Z253⟩,⟨Z1153,Z5230,Z1153,Z1153⟩,⟨Z2004,Z6390,Z2004,Z2004⟩,⟨(R u57 Z2917 57),Z7392,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4400,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5509 u96 96),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2198,(R Z6670 u64 64),Z2198,Z2198⟩,⟨Z3327,(R (R Z7482 u16 16) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4761 u78 78) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1608,Z5675,Z1608,Z1608⟩,⟨(R (R Z2448 u109 109) u112 112),Z6898,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3582,Z7673,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5077 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),Z6130,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),(R Z7191 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z309 79),Z4154,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1180,(R Z5278 u112 112),Z1180,Z1180⟩,⟨Z2026,Z6470,Z2026,Z2026⟩,⟨(R u57 Z3000 57),(R Z7424 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4467 u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1449,Z5537,Z1449,Z1449⟩,⟨(R Z2239 u123 123),Z6745,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3382,Z7512,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4785 u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5724,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6979,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,Z7693,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1097,(R Z5124 u96 96),Z1097,Z1097⟩,⟨Z1948,(R Z6234 u16 16),Z1948,Z1948⟩,⟨(R u117 Z2786 117),(R Z7264 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4226 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5340 u90 90) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2060,Z6538,Z2060,Z2060⟩,⟨(R (R Z3100 u122 122) u123 123),(R (R Z7443 u16 16) u64 64),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z607,(R Z4593 u112 112),Z607,Z607⟩,⟨(R Z1497 u125 125),(R Z5589 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u106 Z2284 106),Z6800,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3428,(R Z7604 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z913,(R Z4821 u78 78),Z913,Z913⟩,⟨Z1765,Z5810,Z1765,Z1765⟩,⟨Z2635,(R Z7036 u64 64),Z2635,Z2635⟩,⟨Z3684,Z7748,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R Z7817 u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4853 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,Z5989,Z1818,Z1818⟩,⟨(R u56 Z2683 56),Z7107,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3996 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,Z5186,Z1127,Z1127⟩,⟨Z1975,(R Z6342 u16 16),Z1975,Z1975⟩,⟨(R u117 Z2848 117),(R Z7352 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4372 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,(R (R Z5383 u90 90) u112 112),Z1313,Z1313⟩,⟨(R u106 Z2173 106),Z6630,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3246,(R Z7468 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u79 Z732 79),Z4692,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1568,(R (R Z5637 u96 96) u112 112),Z1568,Z1568⟩,⟨(R u45 Z2404 45),Z6852,(R u45 Z2404 45),(R u45 Z2404 45)⟩,⟨Z3533,Z7655,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7849,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z4895 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z6061,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z7144 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z270,(R Z4028 u78 78),Z270,Z270⟩,⟨Z1160,(R Z5238 u96 96),Z1160,Z1160⟩,⟨Z2010,Z6418,Z2010,Z2010⟩,⟨(R u57 Z2922 57),(R Z7400 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4422 u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1394,(R Z5515 u96 96),Z1394,Z1394⟩,⟨Z2212,(R Z6686 u64 64),Z2212,Z2212⟩,⟨Z3341,(R Z7486 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z748 79),(R Z4767 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5688 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2465,(R Z6936 u16 16),Z2465,Z2465⟩,⟨Z3589,Z7678,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5102 u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u109 109),(R Z6174 u16 16),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2748 117),(R Z7226 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z322 79),Z4178,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u56 Z1186 56),(R Z5293 u112 112),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2030,Z6481,Z2030,Z2030⟩,⟨(R u57 Z3011 57),(R Z7429 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4486 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1470 u61 61),Z5554,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2248,(R Z6781 u16 16),Z2248,Z2248⟩,⟨Z3388,Z7522,Z3388,Z3388⟩⟩,⟨⟨Z859,(R (R Z4790 u78 78) u90 90),Z859,Z859⟩,⟨(R Z1734 u42 42),(R Z5737 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2576,Z6989,Z2576,Z2576⟩,⟨Z3639,Z7718,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1102,Z5132,Z1102,Z1102⟩,⟨Z1952,Z6278,Z1952,Z1952⟩,⟨Z2806,(R Z7282 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),Z4243,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R (R Z5346 u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6549,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u126 Z3198 126),(R Z7449 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u45 Z619 45),Z4598,(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z1501,(R Z5595 u96 96),Z1501,Z1501⟩,⟨(R u45 Z2304 45),Z6819,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3451,(R Z7632 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z917,(R (R Z4827 u78 78) u96 96),Z917,Z917⟩,⟨Z1788,(R Z5844 u112 112),Z1788,Z1788⟩,⟨Z2649,Z7065,Z2649,Z2649⟩,⟨Z3716,(R Z7758 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7827,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R (R Z4869 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),Z6002,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,(R Z7117 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z214 65),(R Z4004 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1132,(R Z5199 u90 90),Z1132,Z1132⟩,⟨Z1984,Z6358,Z1984,Z1984⟩,⟨(R u56 Z2878 56),Z7360,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z436,Z4380,Z436,Z436⟩,⟨(R u91 Z1372 91),(R (R Z5398 u90 90) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6650 u64 64),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7474 u16 16),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u79 Z736 79),Z4727,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u79 Z1593 79),(R Z5644 u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u45 Z2412 45),(R Z6862 u64 64),(R u45 Z2412 45),(R u45 Z2412 45)⟩,⟨Z3540,(R Z7659 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),Z5061,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z6086,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z7161,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4040 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1164,Z5247,Z1164,Z1164⟩,⟨Z2014,Z6442,Z2014,Z2014⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7407 u16 16),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4441 u96 96) u112 112),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1415 u27 27),Z5521,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2220,(R Z6698 u64 64),Z2220,Z2220⟩,⟨Z3355,Z7501,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z752 79),(R Z4772 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1659,Z5695,Z1659,Z1659⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6945 u16 16) u64 64),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3595,Z7683,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z5110,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,Z6193,Z1931,Z1931⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7247 u64 64),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z334,Z4197,Z334,Z334⟩,⟨(R u56 Z1200 56),(R (R Z5327 u90 90) u96 96),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u56 Z2038 56),(R Z6490 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3073 u64 64),(R (R Z7433 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4502,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,(R Z5567 u112 112),Z1476,Z1476⟩,⟨(R Z2266 u42 42),(R Z6785 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3415,Z7529,Z3415,Z3415⟩⟩,⟨⟨Z882,(R (R Z4796 u78 78) u90 90),Z882,Z882⟩,⟨(R Z1738 u42 42),(R Z5796 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2602,(R Z7000 u64 64),Z2602,Z2602⟩,⟨Z3647,Z7723,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3886,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,Z5142,Z1110,Z1110⟩,⟨Z1959,(R Z6298 u16 16),Z1959,Z1959⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7295 u16 16),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4262 u90 90) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5352 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6562,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u126 (R (R Z3205 u122 122) u125 125) 126),(R Z7455 u16 16),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4620,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1506,(R Z5602 u96 96),Z1506,Z1506⟩,⟨(R (R u45 Z2320 45) u61 61),Z6825,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨Z3493,Z7640,Z3493,Z3493⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4833 u78 78) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1793,Z5856,Z1793,Z1793⟩,⟨(R Z2663 u123 123),(R Z7072 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3725,Z7783,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,Z7794,(R u1 Z8 1)⟩,⟨Z956,(R (R Z4842 u78 78) u112 112),Z956,Z956⟩,⟨Z1805,Z5962,Z1805,Z1805⟩,⟨Z2670,(R Z7079 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z175,(R Z3981 u78 78),Z175,Z175⟩,⟨Z1117,(R Z5172 u112 112),Z1117,Z1117⟩,⟨Z1968,(R Z6314 u16 16),Z1968,Z1968⟩,⟨(R u53 Z2821 53),(R Z7304 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4291 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,(R Z5362 u90 90),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z6602,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3230,(R (R Z7460 u16 16) u64 64),Z3230,Z3230⟩⟩,⟨⟨Z661,(R Z4664 u112 112),Z661,Z661⟩,⟨Z1517,(R Z5619 u96 96),Z1517,Z1517⟩,⟨(R u45 Z2357 45),Z6836,(R u45 Z2357 45),(R u45 Z2357 45)⟩,⟨Z3503,Z7646,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R Z7836 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z6022,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2714 u120 120),Z7128,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z248,(R Z4014 u78 78),Z248,Z248⟩,⟨Z1146,Z5226,Z1146,Z1146⟩,⟨Z1998,Z6381,Z1998,Z1998⟩,⟨(R (R u56 Z2884 56) u64 64),Z7384,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4395 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1381 91),(R Z5407 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,Z6662,Z2189,Z2189⟩,⟨Z3319,(R Z7479 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z741 79),(R Z4756 u78 78),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5660,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u79 Z2445 79),(R Z6880 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3564,Z7669,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3827,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5074 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6114,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2738 117),(R Z7172 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z304,Z4134,Z304,Z304⟩,⟨Z1177,(R Z5261 u112 112),Z1177,Z1177⟩,⟨Z2023,Z6462,Z2023,Z2023⟩,⟨(R u57 Z2948 57),(R Z7417 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4458 u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1430 91),Z5531,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2233,(R Z6733 u16 16),Z2233,Z2233⟩,⟨Z3375,Z7509,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),(R Z4779 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u65 Z1689 65),Z5719,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6972,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3616,Z7689,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3862,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R (R Z5120 u96 96) u112 112),Z1088,Z1088⟩,⟨Z1945,Z6218,Z1945,Z1945⟩,⟨(R u53 Z2763 53),Z7255,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4206,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1229 u96 96),(R Z5334 u90 90),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u56 Z2047 56),Z6533,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3097,(R Z7440 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z599,(R Z4528 u112 112),Z599,Z599⟩,⟨Z1490,Z5578,Z1490,Z1490⟩,⟨Z2276,(R (R Z6792 u16 16) u64 64),Z2276,Z2276⟩,⟨Z3424,(R Z7577 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z897,(R Z4817 u78 78),Z897,Z897⟩,⟨(R u106 Z1752 106),Z5804,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2613,(R Z7026 u64 64),Z2613,Z2613⟩,⟨Z3677,Z7735,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R Z7807 u64 64),(R u1 Z13 1)⟩,⟨Z970,(R Z4848 u78 78),Z970,Z970⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨Z2675,Z7087,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z3986 u78 78) u90 90),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1124,Z5178,Z1124,Z1124⟩,⟨Z1972,(R Z6330 u16 16),Z1972,Z1972⟩,⟨(R u117 Z2845 117),Z7334,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4369 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1309,(R Z5368 u90 90),Z1309,Z1309⟩,⟨(R u106 Z2166 106),Z6618,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7464 u16 16),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z671,Z4682,Z671,Z671⟩,⟨Z1555,(R (R Z5632 u96 96) u112 112),Z1555,Z1555⟩,⟨Z2401,Z6844,Z2401,Z2401⟩,⟨Z3528,(R Z7651 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7841 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z4889 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z6038,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2718 u120 120),(R Z7136 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z254,(R (R Z4023 u78 78) u112 112),Z254,Z254⟩,⟨Z1156,Z5234,Z1156,Z1156⟩,⟨Z2007,Z6394,Z2007,Z2007⟩,⟨(R u57 Z2918 57),(R Z7396 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4412,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5510 u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2204,Z6674,Z2204,Z2204⟩,⟨Z3331,(R Z7483 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z745 79),(R Z4762 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1611,Z5677,Z1611,Z1611⟩,⟨Z2455,(R Z6900 u64 64),Z2455,Z2455⟩,⟨Z3585,Z7674,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3831,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5079 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z6138,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),(R Z7192 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4162 u112 112),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1181,Z5280,Z1181,Z1181⟩,⟨Z2027,Z6474,Z2027,Z2027⟩,⟨(R u57 Z3001 57),(R Z7425 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4468 u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1450,Z5541,Z1450,Z1450⟩,⟨(R Z2240 u123 123),(R Z6764 u16 16),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3384,Z7516,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4786 u78 78) u90 90) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5732 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6980,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3632,Z7694,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R Z5126 u96 96),Z1098,Z1098⟩,⟨Z1949,Z6246,Z1949,Z1949⟩,⟨(R u126 (R u117 Z2787 117) 126),Z7275,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4228 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5341 u90 90) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6541,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7444 u16 16),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R u45 Z608 45),(R Z4594 u112 112),(R u45 Z608 45),(R u45 Z608 45)⟩,⟨(R Z1498 u125 125),(R (R Z5591 u96 96) u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2293 u112 112),Z6803,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3430,(R Z7611 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z914 u90 90),(R Z4823 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1773,(R Z5838 u112 112),Z1773,Z1773⟩,⟨Z2639,(R Z7038 u16 16),Z2639,Z2639⟩,⟨Z3686,Z7754,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7819,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z4854 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z5990,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 Z2684 56),Z7108,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3998 u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,(R Z5194 u90 90),Z1128,Z1128⟩,⟨Z1976,(R (R Z6346 u16 16) u64 64),Z1976,Z1976⟩,⟨(R Z2857 u120 120),Z7353,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4374,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1368 91),(R Z5387 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2175 106),Z6634,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3247,(R Z7471 u16 16),Z3247,Z3247⟩⟩,⟨⟨(R u79 Z733 79),Z4706,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 Z1590 91),(R Z5638 u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2406,Z6853,Z2406,Z2406⟩,⟨Z3534,Z7656,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3800,(R Z7851 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4897 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z6070,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z7155,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4032 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1161,(R (R Z5240 u96 96) u112 112),Z1161,Z1161⟩,⟨Z2011,Z6422,Z2011,Z2011⟩,⟨(R u57 Z2926 57),(R Z7401 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4433 u96 96),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1405,(R Z5516 u96 96),Z1405,Z1405⟩,⟨Z2213,Z6689,Z2213,Z2213⟩,⟨Z3351,(R (R Z7487 u16 16) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4768 u78 78) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5690 u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2475 u64 64),(R Z6940 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3591,Z7679,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),Z5103,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨(R u117 Z2751 117),Z7228,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z323,Z4186,Z323,Z323⟩,⟨(R u56 Z1191 56),(R Z5295 u112 112),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2032,Z6482,Z2032,Z2032⟩,⟨(R u57 Z3013 57),(R Z7430 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4488 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1471 u61 61),Z5556,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2249,(R Z6782 u16 16),Z2249,Z2249⟩,⟨Z3390,Z7525,Z3390,Z3390⟩⟩,⟨⟨Z864,(R (R (R Z4792 u78 78) u90 90) u112 112),Z864,Z864⟩,⟨Z1735,Z5742,Z1735,Z1735⟩,⟨Z2581,(R Z6991 u64 64),Z2581,Z2581⟩,⟨Z3641,Z7719,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1103,Z5137,Z1103,Z1103⟩,⟨Z1954,Z6286,Z1954,Z1954⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7287,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u68 Z373 68),Z4250,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),(R (R Z5347 u90 90) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6553,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u126 Z3199 126),(R Z7450 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z620 u15 15),Z4604,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1502,(R Z5597 u96 96),Z1502,Z1502⟩,⟨(R (R u45 Z2316 45) u61 61),Z6820,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,⟨Z3456,Z7633,Z3456,Z3456⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4829 u78 78) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1789,(R Z5846 u112 112),Z1789,Z1789⟩,⟨Z2658,(R Z7068 u16 16),Z2658,Z2658⟩,⟨Z3719,(R Z7762 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7830,(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z4870 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z6006,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,Z7118,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z218 65),(R Z4005 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1134,(R (R Z5201 u90 90) u112 112),Z1134,Z1134⟩,⟨Z1986,Z6361,Z1986,Z1986⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7361 u64 64),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z440,Z4386,Z440,Z440⟩,⟨(R u91 Z1373 91),(R (R Z5400 u90 90) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6654,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7475 u16 16),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4751 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1594,(R Z5646 u96 96),Z1594,Z1594⟩,⟨(R u45 Z2413 45),Z6870,(R u45 Z2413 45),(R u45 Z2413 45)⟩,⟨Z3543,Z7661,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3808,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),Z5064,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1865,Z6090,Z1865,Z1865⟩,⟨(R u53 Z2732 53),(R Z7162 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4046 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1165,Z5249,Z1165,Z1165⟩,⟨Z2016,(R Z6446 u64 64),Z2016,Z2016⟩,⟨(R u121 Z2942 121),(R Z7409 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4442 u96 96) u112 112),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1418 u27 27),Z5523,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2222,Z6702,Z2222,Z2222⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R Z4773 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u1 Z1663 1),Z5697,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6956,Z2507,Z2507⟩,⟨Z3596,(R Z7684 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3858,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,Z5114,Z1076,Z1076⟩,⟨Z1935,Z6202,Z1935,Z1935⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7248,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u4 Z335 4),Z4198,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u56 Z1202 56),(R Z5328 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2040 56),Z6493,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z3074 u64 64),(R Z7434 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4510,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1478,(R Z5569 u112 112),Z1478,Z1478⟩,⟨(R Z2268 u42 42),(R Z6787 u16 16),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3417,(R Z7530 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z885,(R (R Z4798 u78 78) u90 90),Z885,Z885⟩,⟨(R u106 Z1743 106),(R Z5797 u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2607 u122 122),(R Z7008 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3651,Z7727,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3977 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,Z5147,Z1113,Z1113⟩,⟨Z1961,(R Z6302 u16 16),Z1961,Z1961⟩,⟨(R u53 Z2817 53),(R Z7296 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,(R Z4266 u90 90),Z384,Z384⟩,⟨(R u121 Z1279 121),(R Z5354 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6570,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u126 (R (R Z3206 u122 122) u125 125) 126),(R Z7456 u16 16),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨Z657,(R Z4650 u112 112),Z657,Z657⟩,⟨Z1508,(R Z5603 u96 96),Z1508,Z1508⟩,⟨(R (R u45 Z2321 45) u61 61),Z6826,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3495,Z7641,Z3495,Z3495⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4835 u78 78) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1796,Z5861,Z1796,Z1796⟩,⟨(R Z2665 u123 123),(R Z7073 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3727,Z7784,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R Z7795 u64 64),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),(R Z4843 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1808,Z5966,Z1808,Z1808⟩,⟨(R u56 Z2671 56),(R Z7080 u16 16),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3982 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R Z5173 u112 112),Z1119,Z1119⟩,⟨Z1969,(R Z6318 u16 16),Z1969,Z1969⟩,⟨(R u53 Z2822 53),(R Z7305 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4302 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1300,(R Z5364 u90 90),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z6606,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7461 u16 16),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z662,(R Z4670 u112 112),Z662,Z662⟩,⟨(R u126 Z1535 126),(R Z5620 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2363,(R Z6838 u64 64),Z2363,Z2363⟩,⟨Z3505,Z7647,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,Z7837,(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),(R Z6026 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2715 u120 120),Z7131,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z249,(R Z4016 u78 78),Z249,Z249⟩,⟨Z1151,(R Z5228 u112 112),Z1151,Z1151⟩,⟨Z2001,Z6382,Z2001,Z2001⟩,⟨(R (R u56 Z2885 56) u64 64),Z7385,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4396 u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1384 91),(R Z5409 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2194,Z6666,Z2194,Z2194⟩,⟨Z3323,(R Z7480 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z742 79),(R Z4757 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u79 Z1599 79),Z5662,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u79 Z2446 79),(R Z6882 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3566,Z7670,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5075 u90 90) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6126,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2740 117),(R Z7189 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4138 u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1178,Z5263,Z1178,Z1178⟩,⟨Z2024,Z6466,Z2024,Z2024⟩,⟨(R u57 Z2950 57),(R (R Z7422 u16 16) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4465 u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5533,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2236 u123 123),Z6738,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3376,Z7510,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4781 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1692 65),Z5720,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6973,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3617,Z7691,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3863,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R Z5121 u96 96),Z1090,Z1090⟩,⟨Z1946,Z6222,Z1946,Z1946⟩,⟨(R u126 (R u117 Z2784 117) 126),(R Z7256 u64 64),(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨(R u4 Z353 4),Z4218,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5335 u90 90),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u56 Z2050 56),Z6534,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3098,(R Z7441 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z605,Z4550,Z605,Z605⟩,⟨(R Z1495 u125 125),Z5580,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2278,Z6794,Z2278,Z2278⟩,⟨Z3425,Z7586,Z3425,Z3425⟩⟩,⟨⟨Z903,(R (R Z4819 u78 78) u112 112),Z903,Z903⟩,⟨(R u106 Z1755 106),Z5806,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2623,(R Z7030 u64 64),Z2623,Z2623⟩,⟨Z3680,Z7736,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3746,Z7812,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z4850 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,Z5982,Z1816,Z1816⟩,⟨(R u56 Z2677 56),Z7089,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3987 u78 78) u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,Z5180,Z1125,Z1125⟩,⟨Z1973,(R Z6334 u16 16),Z1973,Z1973⟩,⟨(R u117 Z2846 117),(R Z7342 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4370 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1310,(R Z5370 u90 90),Z1310,Z1310⟩,⟨(R u106 Z2167 106),Z6622,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3237 u61 61),(R Z7466 u16 16),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z672,Z4683,Z672,Z672⟩,⟨Z1557,(R (R Z5633 u96 96) u112 112),Z1557,Z1557⟩,⟨(R u45 Z2402 45),Z6845,(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3530,Z7653,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7842 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4891 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),(R Z6042 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z7139,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z257,(R (R Z4024 u78 78) u112 112),Z257,Z257⟩,⟨Z1157,(R Z5235 u96 96),Z1157,Z1157⟩,⟨Z2008,(R Z6398 u64 64),Z2008,Z2008⟩,⟨(R u57 Z2920 57),(R Z7397 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,Z4418,Z493,Z493⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5512 u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2207,Z6678,Z2207,Z2207⟩,⟨Z3337,(R Z7484 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z746 79),(R Z4763 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1617,Z5679,Z1617,Z1617⟩,⟨Z2456,(R Z6916 u64 64),Z2456,Z2456⟩,⟨Z3586,Z7675,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3832,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5081 u90 90) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),Z6158,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),(R Z7198 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z316 79),Z4166,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1182,Z5284,Z1182,Z1182⟩,⟨Z2028,Z6477,Z2028,Z2028⟩,⟨(R u57 Z3002 57),(R Z7427 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4478,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1461,(R Z5552 u112 112),Z1461,Z1461⟩,⟨(R Z2241 u123 123),Z6776,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3385,Z7518,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4787 u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5733 u112 112),Z1706,Z1706⟩,⟨Z2560,(R Z6981 u64 64),Z2560,Z2560⟩,⟨Z3633,Z7695,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1100,Z5129,Z1100,Z1100⟩,⟨Z1950,Z6253,Z1950,Z1950⟩,⟨(R u126 (R u117 Z2788 117) 126),Z7279,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨(R u68 Z367 68),Z4230,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5343 u90 90) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2078 u112 112),Z6545,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z7447 u16 16),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4595 u112 112),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R Z1499 u125 125),(R Z5592 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u45 Z2297 45),Z6804,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3441,Z7620,Z3441,Z3441⟩⟩,⟨⟨(R Z915 u90 90),(R Z4825 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1782,(R Z5840 u112 112),Z1782,Z1782⟩,⟨Z2645,(R Z7053 u16 16),Z2645,Z2645⟩,⟨Z3689,Z7755,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7820,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4856 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z5994,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z7109,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4000 u78 78) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,(R (R Z5195 u90 90) u96 96),Z1129,Z1129⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨(R u56 Z2869 56),Z7356,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4376,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1369 91),(R Z5389 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2177 106),Z6642,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7472 u16 16),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u79 Z734 79),Z4708,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5640 u96 96),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2407,(R Z6855 u64 64),Z2407,Z2407⟩,⟨Z3536,Z7657,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R Z7852 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1018,(R Z4902 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1862 68),Z6074,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z7159,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4037 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1162,(R Z5242 u96 96),Z1162,Z1162⟩,⟨Z2012,Z6426,Z2012,Z2012⟩,⟨(R u57 Z2927 57),(R Z7403 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4435 u96 96),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1406,(R Z5518 u96 96),Z1406,Z1406⟩,⟨Z2215,Z6690,Z2215,Z2215⟩,⟨Z3352,(R (R Z7488 u16 16) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),(R Z4770 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5692 u112 112),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6942 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3593,(R Z7681 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3839,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),(R Z5108 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1925,Z6182,Z1925,Z1925⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7237 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4190 u90 90),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u56 Z1197 56),(R Z5297 u112 112),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2033 56),Z6486,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3052,(R Z7431 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z581 68),Z4490,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1472 u61 61),Z5558,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2259,(R Z6783 u16 16),Z2259,Z2259⟩,⟨Z3412,Z7527,Z3412,Z3412⟩⟩,⟨⟨Z873,(R (R Z4793 u78 78) u90 90),Z873,Z873⟩,⟨(R Z1736 u42 42),Z5744,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2582,Z6997,Z2582,Z2582⟩,⟨Z3642,Z7720,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1104,Z5139,Z1104,Z1104⟩,⟨Z1955,(R Z6290 u64 64),Z1955,Z1955⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7291 u64 64),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4258 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5349 u90 90) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,Z6557,Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z7451 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u79 Z637 79),Z4610,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1503,(R Z5599 u96 96),Z1503,Z1503⟩,⟨(R (R u45 Z2318 45) u61 61),Z6821,(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,⟨Z3458,Z7638,Z3458,Z3458⟩⟩,⟨⟨Z940,(R (R (R Z4831 u78 78) u96 96) u112 112),Z940,Z940⟩,⟨Z1790,(R Z5851 u112 112),Z1790,Z1790⟩,⟨(R Z2660 u123 123),(R Z7070 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3721,Z7766,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R Z7831 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R Z4871 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z6010,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2706,Z7122,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z219 65),(R Z4006 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,(R Z5207 u90 90),Z1135,Z1135⟩,⟨Z1988,Z6362,Z1988,Z1988⟩,⟨(R (R u56 Z2881 56) u64 64),Z7367,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z446,Z4388,Z446,Z446⟩,⟨(R u91 Z1375 91),(R (R Z5402 u90 90) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6657,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u126 Z3291 126),(R Z7476 u16 16),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4752 u78 78) u90 90),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u79 Z1595 79),Z5654,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u45 Z2415 45),Z6871,(R u45 Z2415 45),(R u45 Z2415 45)⟩,⟨Z3546,Z7662,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3809,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5066 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z7167,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,(R Z4048 u78 78),Z281,Z281⟩,⟨Z1167,(R Z5251 u112 112),Z1167,Z1167⟩,⟨Z2018,Z6453,Z2018,Z2018⟩,⟨(R u121 Z2943 121),(R (R Z7410 u16 16) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4443 u96 96) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1419 u27 27),(R Z5525 u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2224,(R Z6706 u64 64),Z2224,Z2224⟩,⟨Z3359,Z7504,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),(R Z4775 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u1 Z1666 1),Z5699,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,(R Z7686 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3859,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1079,(R Z5115 u96 96),Z1079,Z1079⟩,⟨Z1937,Z6206,Z1937,Z1937⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7251,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u4 Z340 4),Z4199,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1203,(R Z5329 u90 90),Z1203,Z1203⟩,⟨(R u56 Z2042 56),Z6494,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3075 u64 64),(R Z7435 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4512,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,(R Z5571 u112 112),Z1479,Z1479⟩,⟨(R u106 Z2270 106),(R Z6789 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3418,Z7567,Z3418,Z3418⟩⟩,⟨⟨Z887,(R (R Z4813 u78 78) u96 96),Z887,Z887⟩,⟨Z1744,(R Z5799 u112 112),Z1744,Z1744⟩,⟨(R Z2608 u122 122),(R Z7015 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3671,Z7730,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3978 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R Z5158 u112 112),Z1114,Z1114⟩,⟨Z1963,(R Z6306 u16 16),Z1963,Z1963⟩,⟨(R u53 Z2818 53),(R Z7297 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4278 u90 90),Z387,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5356 u90 90) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6586,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 (R (R Z3207 u122 122) u125 125) 126),(R Z7457 u16 16),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩⟩,⟨⟨Z658,(R Z4654 u112 112),Z658,Z658⟩,⟨Z1511,(R Z5605 u96 96),Z1511,Z1511⟩,⟨Z2348,Z6827,Z2348,Z2348⟩,⟨Z3498,(R Z7642 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4837 u78 78) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1797,Z5867,Z1797,Z1797⟩,⟨Z2666,(R Z7074 u16 16),Z2666,Z2666⟩,⟨Z3729,(R Z7786 u64 64),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39335 ok39335)
