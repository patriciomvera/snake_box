import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s34687 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 17181229094) (lf 90117)) (node (lf 99517413531813) (lf 7896017207143898185774) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459221259681832964) (lf 124807320944660) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 909355) (lf 693636807732150292) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 10604290078) (lf 114362497499206) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 9298122882434240004148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906611409) (lf 1022431476434206768) (lf 15906611409) (lf 15906611409)) (node (lf 974931) (lf 13959299092) (lf 974931) (lf 974931))) (node (node (lf 84022336846697872777953286) (lf 15435874309) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318457409680) (lf 1026922977138868282) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426915254343) (lf 882782497342128140) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007675) (lf 1153009475872096282) (lf 1007675) (lf 1007675))) (node (node (lf 6241296397) (lf 7600896314765679738910) (lf 6241296397) (lf 6241296397)) (node (lf 105016045559979) (lf 1144031961552781398) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859683) (lf 693632409685622798) (lf 1859683) (lf 1859683)) (node (lf 3162391) (lf 7010609512704666730528) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3424613) (lf 114361021104176) (lf 1204363)) (node (lf 1035920284480454790) (lf 117659421818926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023109831) (lf 140754333909014) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056395) (lf 140747823333396) (lf 2056395) (lf 2056395))) (node (node (lf 96217938927759) (lf 810743599498428462) (lf 127558113624156) (lf 96217938927759)) (node (lf 130304812884109) (lf 9372080995515052818484) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920481182758518798) (lf 1022425979681292348) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1126035161941164210) (lf 6493974572352735019030) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3825475609) (lf 17046757502) (lf 3825475609) (lf 3825475609)) (node (lf 33538930286629) (lf 126458199326806) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068054) (lf 6051252709085342334988) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609606910140) (lf 103364428267546) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10551816850933027127318) (lf 963857188119035934) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570860085) (lf 126451354222688) (lf 68723570860085) (lf 68723570860085)) (node (lf 1062977070778040484) (lf 5903651735997144842254) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227943) (lf 7674737335355692335136) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3482023) (lf 114361557975096) (lf 319495)) (node (lf 12416524455) (lf 9298122879135705120814) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1022413883174158368) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 11006148628) (lf 1941677) (lf 1941677))) (node (node (lf 5435957263) (lf 119855693643830) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155307) (lf 113256140750902) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434513) (lf 15235334214) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 1153018271696814102) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107127819) (lf 1135024762768031830) (lf 6107127819) (lf 6107127819)) (node (lf 31339772796967) (lf 16912449632) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117012018962432152) (lf 90169349013516) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1148555360443678910) (lf 1153042461221421082) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 855771350710796430) (lf 7896017206044386557996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138551150149804) (lf 1144052852273938544) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076870068535266394278) (lf 7674566188674247294990) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 6789194542823244169252) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646725) (lf 3416479) (lf 17181409340) (lf 1646725)) (node (lf 11611234467) (lf 837768493180338228) (lf 11611234467) (lf 11611234467)) (node (lf 1663171) (lf 1022420480512458788) (lf 1663171) (lf 1663171)) (node (lf 17114718383) (lf 1044936275599491092) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 14362001413) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 125356808634426) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 2097403) (lf 14430134467) (lf 14430134467)) (node (lf 141303956299961) (lf 118757322850326) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214813709) (lf 94568603549726) (lf 2214813709) (lf 2214813709)) (node (lf 11511308765289750265880) (lf 139654889193596) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321755) (lf 1153024868095590412) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 1153012774809681952) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 126455380754476) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 1022401787338113038) (lf 139650796044462) (lf 139650796044462)) (node (lf 136904835916005) (lf 103363622961166) (lf 136904835916005) (lf 136904835916005)) (node (lf 3350935) (lf 1153018272770555942) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 8117396151526836600880) (lf 155659)) (node (lf 8412526037914533249156) (lf 837765192095285294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646789) (lf 124809334456340) (lf 1646789) (lf 1646789)) (node (lf 109412288176133264657432618) (lf 972859988789870612) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 963857190736281630) (lf 17181491270) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 1026919677798645812) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906414733) (lf 140752723509296) (lf 15906414733) (lf 15906414733)) (node (lf 679987) (lf 1044956066809085972) (lf 679987) (lf 679987))) (node (node (lf 711652314142883974) (lf 917509) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691421747) (lf 117661569302606) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788950) (lf 1044912086343385100) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056379) (lf 8560036932408750424090) (lf 2056379) (lf 2056379))) (node (node (lf 10478164998020239884300) (lf 117658348077086) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 103916399583387) (lf 1035947767908532314) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 855761998686879758) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 8560136014899087638560) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3424615) (lf 1153040263674527792) (lf 1597587)) (node (lf 2751782949) (lf 126455514972206) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 792718203456716826) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 828750296124751892) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 963865986695086126) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488486540) (lf 1116994970222805046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 1044959920737026108) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566565) (lf 7969714098252183502870) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 1035941173053407310) (lf 12416393367) (lf 12416393367)) (node (lf 93091568025198314593337380) (lf 139652339056726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 6936696424625011425292) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884832141422) (lf 104463939911706) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88521357582479) (lf 1026907583170740254) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094074925) (lf 139646433362016) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 7010456380421731205134) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 8117504229121800667168) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3473779) (lf 120958627840056) (lf 1368199)) (node (lf 15637749925) (lf 1035923578652721198) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 1022424878290599968) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 1044926379994693652) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 136348368306230) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155279) (lf 1117012562409111606) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716473473078722576) (lf 1044959922079203408) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16712130775) (lf 101165136543766) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407194820755) (lf 1135026961791287386) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772698647) (lf 136354743648356) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388745191309338) (lf 7674638245168773726220) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304291885304) (lf 6493992592248802672672) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6509830161) (lf 837764092583657516) (lf 6509830161) (lf 6509830161)) (node (lf 69823216705591) (lf 1022401787203895308) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454243941) (lf 1153009475066789902) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473719) (lf 7674674287159932289060) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384601) (lf 3539325) (lf 1153035866567475262) (lf 1384601)) (node (lf 12550791339) (lf 117659824472116) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 140752723410980) (lf 14698537163) (lf 14698537163)) (node (lf 62129722695729) (lf 936852081955274772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1812111379) (lf 14630469637) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688721) (lf 138550948364346) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832836819) (lf 6124958620587021942796) (lf 14832836819) (lf 14832836819)) (node (lf 141303956185305) (lf 17181098006) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4093861909) (lf 810734797969588254) (lf 4093861909) (lf 4093861909)) (node (lf 101716906541208) (lf 981897974907617358) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353243) (lf 1153029266142167052) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 139649520484396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1022413881966198798) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899561) (lf 1153025967741452302) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342661) (lf 1153024869840420902) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 103365904662576) (lf 548883)) (node (lf 56628003282983) (lf 1135002771930923054) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687948871) (lf 17181925396) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 792718200033984532) (lf 1941707) (lf 1941707))) (node (node (lf 11610988683) (lf 1116979578067157022) (lf 120960238452816) (lf 11610988683)) (node (lf 97318390243469) (lf 8486529193584326639668) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963874826322060) (lf 1022431476971077688) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635))) (node (node (lf 963857191810515078) (lf 16643981317) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691405347) (lf 126457662455886) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748119) (lf 1153003977374351372) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 96767358402586) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636831121435) (lf 126454441230366) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029098) (lf 1026940569324912730) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 64328477483077) (lf 140747017977870) (lf 64328477483077) (lf 64328477483077)) (node (lf 3522851) (lf 1153025968949411872) (lf 3522851) (lf 3522851)))) (node (node (node (lf 172037) (lf 3359083) (lf 1153049059767681072) (lf 172037)) (node (lf 3288670245) (lf 139649654702126) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1022431474957811738) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 972865486348091412) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600770206283894702214) (lf 12080685108) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189349391) (lf 786486) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 15235268670) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523817079) (lf 1153009475603660822) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 981902375437156438) (lf 14564139161) (lf 14564139161)) (node (lf 101716973740197) (lf 14630649946) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769369) (lf 7674566187574735667212) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529086) (lf 1153030366593335322) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014032031895) (lf 9150611968144450551838) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399665325) (lf 1135032458745348196) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563297027211302) (lf 1153006176531857422) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 118757993938976) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760605869320014184452) (lf 3408249) (lf 108864268189756) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 1035923579323858990) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 1022438072430329888) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 855780690384781332) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715087) (lf 12482723847) (lf 10805715087) (lf 10805715087)) (node (lf 105015105904783) (lf 138546787385398) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 140752723837016) (lf 1728595) (lf 1728595)) (node (lf 1144050661371723990) (lf 7674701301061115166742) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 120409073868939) (lf 1035953267681312868) (lf 120409073868939) (lf 120409073868939)) (node (lf 93696104703966975552176150) (lf 136354877866086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510733373595) (lf 6936804511016068513804) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 90170691190816) (lf 3162371) (lf 3162371))) (node (node (lf 10805821584) (lf 102266124582956) (lf 10805821584) (lf 10805821584)) (node (lf 34638307647519) (lf 1022418279878557708) (lf 34638307647519) (lf 34638307647519)) (node (lf 66528037642343) (lf 1153012773601722382) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277113) (lf 1153040262869221412) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1153049060707205182) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 126455917625396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832771275) (lf 1022420480646676518) (lf 14832771275) (lf 14832771275)) (node (lf 13577312605488510795824) (lf 140750105313300) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 786437) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 963872582355566650) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120960776290500) (lf 78074720927756) (lf 120960776290500) (lf 120960776290500)) (node (lf 1153058410315186392) (lf 6936696432321592819738) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6241624091) (lf 810734800788160542) (lf 6241624091) (lf 6241624091)) (node (lf 1116994424494424216) (lf 113257214640206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555800609) (lf 114358605185036) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162383) (lf 6936804522011184791584) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 94565516967980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 1022438071222370318) (lf 13624713411) (lf 13624713411)) (node (lf 9150634525732254580904) (lf 114358739402766) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 104464745218086) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1153025970023153712) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 837765194645454894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 1022420479572934678) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958091) (lf 936833390257324052) (lf 1958091) (lf 1958091))) (node (node (lf 43433863667727) (lf 11543814188) (lf 120960775323736) (lf 43433863667727)) (node (lf 130304007577741) (lf 9150620987438333214772) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 15235219512) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 84672461881366) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 16912539772) (lf 5972893719) (lf 5972893719)) (node (lf 12550824099) (lf 139651802185806) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 6936669403027247153164) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653533) (lf 101165404979226) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 17044242358287) (lf 139648580960286) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227823600260169882) (lf 9372063002007264231514) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598382910851810972958756) (lf 7010438366023221690382) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260709) (lf 8117450185926272122912) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1153024871048380472) (lf 1351813)) (node (lf 7046832169) (lf 9298086850338686091310) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 140752723329050) (lf 7047028805) (lf 7047028805)) (node (lf 1941733) (lf 140748226035732) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 1089590) (lf 1187857) (lf 1187857)) (node (lf 34637770711055) (lf 16643981366) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 15235317828) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 8560036930209727168534) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107160603) (lf 1035945571099918422) (lf 6107160603) (lf 6107160603)) (node (lf 103366442524850) (lf 15301640288) (lf 103366442524850) (lf 103366442524850)) (node (lf 14564384921) (lf 8560009903114404757516) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619886) (lf 1153035864151556122) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 720663361889681550) (lf 6862972516317008347180) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 103916332548268) (lf 1135033558256975974) (lf 103916332548268) (lf 103916332548268)) (node (lf 135805324288167) (lf 6789122473134578204686) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211569) (lf 1153042461624074272) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646727) (lf 3187075) (lf 120958896275516) (lf 1646727)) (node (lf 3154468899) (lf 12080037940) (lf 3154468899) (lf 3154468899)) (node (lf 5302214667) (lf 140752723378208) (lf 5302214667) (lf 5302214667)) (node (lf 17114718439) (lf 846777889042399252) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1135009369605242938) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 113262180548666) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794259) (lf 140752723869788) (lf 1794259) (lf 1794259)) (node (lf 13872496543863466164280) (lf 108861718052886) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 981886983952621706) (lf 1117019160351539302) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 31339772813337) (lf 16912449648) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224362949183415074970) (lf 7674692288364302270476) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 7010510433512864399392) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 117659287601196) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 15234859020) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454227529) (lf 1153018271159943182) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440955) (lf 6936768496512700645414) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10403029131) (lf 783713205641134110) (lf 118760409858116) (lf 10403029131)) (node (lf 33538393350157) (lf 139650057355316) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832722061) (lf 1044959919260631078) (lf 14832722061) (lf 14832722061)) (node (lf 958563) (lf 990899676335603732) (lf 958563) (lf 958563))) (node (node (lf 3556974613) (lf 15301640197) (lf 3556974613) (lf 3556974613)) (node (lf 97318524526737) (lf 1026922976333529146) (lf 97318524526737) (lf 97318524526737)) (node (lf 14765719748) (lf 792710503452540940) (lf 14765719748) (lf 14765719748)) (node (lf 1153058409375531192) (lf 7969714100451206758426) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 4093911053) (lf 1026907583170396190) (lf 4093911053) (lf 4093911053)) (node (lf 94905178124558541550600218) (lf 9298140915524447191126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401323098144) (lf 8560280119092047478796) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326223) (lf 8117396142730743578656) (lf 3326223) (lf 3326223))) (node (node (lf 95119098552483) (lf 810743594062610478) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 124805575901204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 120955809267726) (lf 893027) (lf 893027)) (node (lf 3457359) (lf 8560226090190170095654) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 6936804530807277813808) (lf 155653)) (node (lf 125906229502117) (lf 8043591159733843034158) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 138001863180308) (lf 1614019) (lf 1614019)) (node (lf 811083) (lf 720658405899026452) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 10603446279) (lf 1153035867104346182) (lf 13624270987)) (node (lf 97318390292645) (lf 981883681256456244) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832771213) (lf 1022438073504071728) (lf 14832771213) (lf 14832771213)) (node (lf 974899) (lf 140751447654420) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 15436128358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457376912) (lf 1135009369001164858) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106488855) (lf 936825693675880460) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 6936714446720102334490) (lf 2072827) (lf 2072827))) (node (node (lf 6241624085) (lf 837756398552432670) (lf 6241624085) (lf 6241624085)) (node (lf 105016045559963) (lf 9298194958719975735382) (lf 105016045559963) (lf 105016045559963)) (node (lf 827491) (lf 720654007852498958) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 7674692299359418548256) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3457381) (lf 1153035865627951152) (lf 1335435)) (node (lf 1035923583082487942) (lf 119858445107246) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 1022405086678351898) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 738678302235164692) (lf 2056363) (lf 2056363))) (node (node (lf 113810124972175) (lf 11677319173) (lf 17181671516) (lf 113810124972175)) (node (lf 6936768500368374268044) (lf 12482723894) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920480632667160590) (lf 1022431477239513148) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389599349) (lf 6789122477532624715798) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 963883579015348302) (lf 5972959257) (lf 5972959257)) (node (lf 33538930286613) (lf 14362214486) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270018969750) (lf 6125039685380314759180) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606779068) (lf 8560136011600552755226) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 88521357615255) (lf 981871586628550686) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094124077) (lf 1135033558256894048) (lf 4094124077) (lf 4094124077)) (node (lf 8707908163813707907236) (lf 6125012664882062114830) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260711) (lf 108862389141536) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3359091) (lf 1153035866164822072) (lf 581639)) (node (lf 15637749927) (lf 981880382721572910) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 1022418281220735008) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 140748494503956) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 8926265398) (lf 2214731789) (lf 2214731789)) (node (lf 97318524510351) (lf 1117005965339246646) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 140752723689542) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 7010591492808599076886) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 1026940570734198874) (lf 6107389979) (lf 6107389979)) (node (lf 31339772796951) (lf 17046683744) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 7010510422517748121612) (lf 1794139) (lf 1794139)) (node (lf 141304359002361) (lf 17181130778) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1318945) (lf 8043591158634331406380) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 124805710831654) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 8117288046444081840142) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 6936768495413189017636) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253521) (lf 3441021) (lf 1153049060572987452) (lf 1253521)) (node (lf 12550774955) (lf 837768494254080052) (lf 12550774955) (lf 12550774955)) (node (lf 1794251) (lf 1022421580024102948) (lf 1794251) (lf 1794251)) (node (lf 16040714415) (lf 140749836845076) (lf 16040714415) (lf 16040714415))) (node (node (lf 7674638256168252850316) (lf 14362386518) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 140753059471464) (lf 14430134419) (lf 14430134419)) (node (lf 136905775456473) (lf 1153040261929697302) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4093911067) (lf 6641611579735509680158) (lf 4093911067) (lf 4093911067)) (node (lf 11511308765289616048152) (lf 8043744299713359953998) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389369947) (lf 104463000387596) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 6789194540624220913696) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 11543642156) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044446) (lf 1022405085873045518) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108608659657) (lf 1153024868229808142) (lf 128108608659657) (lf 128108608659657)) (node (lf 3547567) (lf 7674674288259443916838) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 101166881374256) (lf 286731)) (node (lf 8412526040113556504708) (lf 11677384750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576645) (lf 1859604) (lf 15369576645) (lf 15369576645)) (node (lf 1958125) (lf 10066509844) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 981871589245796382) (lf 1153049061244076102) (lf 1155085)) (node (lf 95119232770189) (lf 98963563479092) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611341) (lf 140754334122032) (lf 15906611341) (lf 15906611341)) (node (lf 111830139851395718072385586) (lf 140752253059092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 1089648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 119860592590926) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713690646) (lf 140746883760140) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2072701) (lf 6936768489915630878746) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 119857371365406) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 119854284406874) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859779) (lf 936826793187508238) (lf 1859779) (lf 1859779)) (node (lf 3490077) (lf 1153024869437767712) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3457383) (lf 120958090969136) (lf 1597603)) (node (lf 3288670247) (lf 11677859886) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1022418280818081818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 846764694902669332) (lf 7584194661) (lf 7584194661))) (node (node (lf 113811198697611) (lf 1026916381478387758) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709974640019669132) (lf 13825065014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 140752723607612) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566517) (lf 8117288050842128351254) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 113258758275150) (lf 14563877015) (lf 14563877015)) (node (lf 93091568025198314593337364) (lf 14630518874) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 7010483400919983849484) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 1153025968546758682) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282391) (lf 1035914782559698974) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570810925) (lf 1144052852273938528) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 8117261024846317568014) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 114359947362336) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3506547) (lf 17181376568) (lf 1630343)) (node (lf 12416589993) (lf 95665028595758) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1022425977802244128) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 140748628738068) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 138547391594550) (lf 5436088337) (lf 5436088337)) (node (lf 131404458762415) (lf 125351037239350) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448521) (lf 140752723771472) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 8117414151631694954518) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008776331) (lf 125353251864672) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638307680279) (lf 138553766936676) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584816600607743361050) (lf 8117360102938608271372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249059068) (lf 6789140497428692369440) (lf 17249059068) (lf 17249059068))) (node (node (lf 88521290481808) (lf 11543167020) (lf 88521290481808) (lf 88521290481808)) (node (lf 34638576082975) (lf 1022405085738827788) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500755045) (lf 8117315068041846112270) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522871) (lf 7674692301558441803812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646745) (lf 3359103) (lf 120959030493246) (lf 1646745)) (node (lf 11745452171) (lf 119858847760436) (lf 11745452171) (lf 11745452171)) (node (lf 13893197963) (lf 140754334023716) (lf 13893197963) (lf 13893197963)) (node (lf 62129454063665) (lf 990895278289027092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 14630821978) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 139650460008506) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564352197) (lf 6493893502061884063756) (lf 14564352197) (lf 14564352197)) (node (lf 141303956185273) (lf 1153049058022850582) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241345557) (lf 98966650126366) (lf 6241345557) (lf 6241345557)) (node (lf 136351858458792) (lf 981897975981359182) (lf 136351858458792) (lf 136351858458792)) (node (lf 16980353243) (lf 108861046964236) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 8117360113933724549152) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 927836087681400876) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 1022418280012775438) (lf 5570601027) (lf 5570601027)) (node (lf 1117020816129425608) (lf 107761669537806) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 7674701309857208188966) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 1153024870511509552) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 102266258800686) (lf 56628003266595) (lf 56628003266595)) (node (lf 98530627489893313900199942) (lf 1022401787874983958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 828746997589819412) (lf 1941675) (lf 1941675))) (node (node (lf 11611021453) (lf 1134993976442454046) (lf 1153042464845299792) (lf 11611021453)) (node (lf 130304007577765) (lf 1026919678603984948) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472298791052) (lf 1022435875017654328) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 2023603) (lf 6493947550754970746902) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 16912449541) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 13825343566) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 5903651734897633214476) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675216444) (lf 1153018271965249562) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 18144022421519) (lf 10604118046) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 1035947768579670106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 5682272792713718054926) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 7305793446681575456800) (lf 3178789) (lf 3178789)))) (node (node (node (lf 303109) (lf 3391851) (lf 7674692312553558081592) (lf 303109)) (node (lf 3825541157) (lf 8043708253324154880046) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1022438072027676698) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 990879885126008852) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 981883683739484212) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994343) (lf 15301640246) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416656526) (lf 16845881406) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121147495) (lf 7305658333195195957270) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320454294) (lf 117656670437462) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 103915996995749) (lf 136354072559706) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691900403601495359512) (lf 7969714092754625363980) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358953199) (lf 8117504225823265783834) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 105014032031887) (lf 9298185920734395400222) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 1144039658134306916) (lf 139100906021045) (lf 139100906021045)) (node (lf 135805726957799) (lf 6051252710184853962766) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457327) (lf 1153040262600785952) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3424633) (lf 114361826410556) (lf 1187975)) (node (lf 1400875) (lf 9298194936729743179822) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 15235022880) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 990888681219162132) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456911) (lf 12483354682) (lf 11879456911) (lf 11879456911)) (node (lf 131404458746023) (lf 139646433230902) (lf 131404458746023) (lf 131404458746023)) (node (lf 6107619411) (lf 140754334449752) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 104463671476246) (lf 2039929) (lf 2039929))) (node (node (lf 837756402512576650) (lf 125353251962980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730988573316399126) (lf 138553901154406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020867820241098) (lf 8117396131735627300876) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195139) (lf 8560027928508030550048) (lf 3195139) (lf 3195139))) (node (node (lf 88521290481808) (lf 837764095133827116) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216672815) (lf 1022420478901846028) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243913) (lf 7674638246268285353998) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309881) (lf 120957285662756) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1812045835) (lf 3473791) (lf 8560181070686570725444) (lf 1812045835)) (node (lf 1417261) (lf 12080513076) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 1022421580158320678) (lf 14027415693) (lf 14027415693)) (node (lf 13577312605488242360368) (lf 990896377800671252) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 1089632) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795094032) (lf 981886979791339578) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14765719762) (lf 693631310173995020) (lf 14765719762) (lf 14765719762)) (node (lf 1153058410315186360) (lf 7010483408616565243930) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214764557) (lf 10603642910) (lf 2214764557) (lf 2214764557)) (node (lf 1531963) (lf 1135020364117311566) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 1153035863212032012) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244303) (lf 7010591498306157215776) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 1135001672419639340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 15234875406) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129196200) (lf 1153035863346249742) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359055) (lf 1153025969352065062) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1153029268558086192) (lf 1138823)) (node (lf 127005338427555) (lf 8412553062806469427246) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393151171) (lf 1022425977131155478) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 990876586591076372) (lf 1958059) (lf 1958059))) (node (node (lf 81604190059559036492267526) (lf 1026915281966759980) (lf 1153042465382170712) (lf 81604190059559036492267526)) (node (lf 103915460010125) (lf 9298194940028278063156) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 1044959920468590648) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 1153006177068728342) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 17046683653) (lf 2214797333) (lf 2214797333)) (node (lf 12550824083) (lf 119861129461846) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 8117261023746805940236) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 1153022670011826202) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 34636696870935) (lf 8412643126002923978782) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548349) (lf 9372081016405773746266) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 7305586271203111387150) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 107762877497376) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3408241) (lf 7674701319752812838968) (lf 1613957)) (node (lf 7046897705) (lf 9371873826633658515502) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 140754333941786) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 792723697592205332) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 113258757996598) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 16912449590) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434569) (lf 1044959921273897028) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800663) (lf 1153012774138593302) (lf 8523800663) (lf 8523800663))) (node (node (lf 3959644179) (lf 117656670568534) (lf 3959644179) (lf 3959644179)) (node (lf 101167217918116) (lf 15435874400) (lf 101167217918116) (lf 101167217918116)) (node (lf 136903762043033) (lf 1153009474932572172) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445881521099734106302) (lf 1153040262198132762) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 855771900802187414) (lf 95669054717996) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 138551150198964) (lf 1144040757645934694) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108608413863) (lf 6936696425724523053070) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244337) (lf 127554087092256) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3219847) (lf 8560280145480326545468) (lf 1187973)) (node (lf 3959808043) (lf 1144013269854765108) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 140754333990944) (lf 6107521091) (lf 6107521091)) (node (lf 16040911055) (lf 936849882931986452) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 13825064965) (lf 14026940557) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 117660227125306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 15571116136) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466033208) (lf 1153030366324899862) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 981886983751221386) (lf 1135033558861054054) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279136309) (lf 17046683760) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 8117414146134136815628) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 7674593220167616217120) (lf 3514795) (lf 3514795))) (node (node (lf 87650737709102135901454371) (lf 119858310889516) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140200551866527) (lf 140752723214348) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454227497) (lf 7010591488410552565774) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473723) (lf 8117360117232259432486) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11476770955) (lf 86870478733342) (lf 1153040265016705092) (lf 11476770955)) (node (lf 33538124849165) (lf 927840485727911988) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832771269) (lf 140752723427366) (lf 14832771269) (lf 14832771269)) (node (lf 958547) (lf 140750642249748) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 15301910628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 797232803100295312) (lf 102262098362426) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 828739301008375820) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 8117288053041151606810) (lf 1024123) (lf 1024123))) (node (node (lf 6241394701) (lf 1035914782559354910) (lf 6241394701) (lf 6241394701)) (node (lf 94905178115550791936065562) (lf 1035945568885276758) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401323032608) (lf 1153042460281896972) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195157) (lf 101165807632416) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499043) (lf 6862999539014284247086) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 124806381305876) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 127552879132686) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 1153035864956862502) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 7231952435987167510576) (lf 90119)) (node (lf 6641602578041397330052) (lf 8412526041208705155118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369543875) (lf 124807857881108) (lf 15369543875) (lf 15369543875)) (node (lf 811051) (lf 828744798566531092) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 10604306462) (lf 118760544075846) (lf 11476885643)) (node (lf 103915728511147) (lf 981883682330198068) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906513037) (lf 15235153968) (lf 15906513037) (lf 15906513037)) (node (lf 811091) (lf 140751984590868) (lf 811091) (lf 811091))) (node (node (lf 118208171548823) (lf 15435874311) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318323159184) (lf 9372062984415078187066) (lf 97318323159184) (lf 97318323159184)) (node (lf 47834326425623) (lf 990868890009632780) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089211) (lf 7010510430214329516058) (lf 2089211) (lf 2089211))) (node (node (lf 6241624077) (lf 837756399626174494) (lf 6241624077) (lf 6241624077)) (node (lf 103916399648939) (lf 1135024762163953750) (lf 103916399648939) (lf 103916399648939)) (node (lf 843875) (lf 747675606019375118) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 8117414157129253093408) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3359079) (lf 8117540266714912718896) (lf 1597579)) (node (lf 1035923583015338118) (lf 11677728814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 1022407285701640218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 747685501624123412) (lf 1663147) (lf 1663147))) (node (node (lf 113811198713999) (lf 11678031918) (lf 1153049062720471132) (lf 113811198713999)) (node (lf 8707709976289488486564) (lf 981886979388424246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 12617277500) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121131109) (lf 7010483406417541988374) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 113258758144078) (lf 5973155865) (lf 5973155865)) (node (lf 31339638464533) (lf 136353804124246) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 6493974566855176880140) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548160517701820) (lf 1153024869035114522) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88521357615247) (lf 8412697169198452523038) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860077) (lf 1144040757645852768) (lf 68723570860077) (lf 68723570860077)) (node (lf 1044961022799544484) (lf 6493947546356924235790) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309863) (lf 8560181050895361425440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3391859) (lf 8117540271112959230008) (lf 1171591)) (node (lf 11879653541) (lf 8412697177994545545262) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1022420480244023328) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 792724797103849492) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 126452897726518) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155303) (lf 117654187327542) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192721) (lf 140754334302278) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114800375) (lf 7674674279463350894614) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738740763) (lf 119855693824090) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930791) (lf 126459138850916) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696388745191374922) (lf 6936768482219049484300) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304291885304) (lf 1153049058291286042) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6509830175) (lf 8486313016404165951532) (lf 6509830175) (lf 6509830175)) (node (lf 34638576148527) (lf 124803965157388) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870067985174806694) (lf 87970459942926) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359031) (lf 7010555471708161441828) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384593) (lf 3473789) (lf 108864402407486) (lf 1384593)) (node (lf 11611234443) (lf 9371783757939645825076) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 1022431475628900388) (lf 1663115) (lf 1663115)) (node (lf 1144045712428351662) (lf 855787287454646292) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1204243) (lf 14362001415) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 12483166266) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 639588114242846732) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456441) (lf 120956346138646) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6241394715) (lf 95668115193886) (lf 6241394715) (lf 6241394715)) (node (lf 136901614280873) (lf 9298122896727891165262) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389402717) (lf 1153025967607234572) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 6936768493214165762080) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 136350985551916) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196232862) (lf 1022407284896333838) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 136904835915977) (lf 8117423154432903200782) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 8560118003799113007142) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 8560118009296671146032) (lf 548875)) (node (lf 8412526040113757855876) (lf 95663954509870) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1876165) (lf 127558583386132) (lf 1876165) (lf 1876165)) (node (lf 1941731) (lf 140747554865172) (lf 1941731) (lf 1941731))) (node (node (lf 9887652990688889487364) (lf 1035914784774340638) (lf 118761215164496) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 1135006070466150452) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472298791108) (lf 1022420481854636088) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 2056439) (lf 2097172) (lf 2056439) (lf 2056439))) (node (node (lf 963853893275631750) (lf 917511) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557187619) (lf 13825212494) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419007622332438) (lf 5903633720499123699724) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727329366109) (lf 7674638252865355120666) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022454295) (lf 10603986974) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911276699) (lf 1135026961187078234) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 990869989521260558) (lf 1859747) (lf 1859747)) (node (lf 3522845) (lf 8117423164328507850784) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 1153042462697816112) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 136351119769646) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1022420479841370138) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 855771894291628052) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198828687) (lf 1116988374025961518) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709976289488437388) (lf 14362001462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416656582) (lf 140754334220348) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852564533) (lf 87970996813846) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416458905) (lf 1117005966212005966) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025196665124454420) (lf 125358956118106) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348761) (lf 7231844329804901122060) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884832141374) (lf 1153029267081691162) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 105014166282383) (lf 1144001175227203614) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389107765) (lf 9298194966416557129828) (lf 8389107765) (lf 8389107765)) (node (lf 108203214782563847118798918) (lf 84671925010446) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359023) (lf 8560226086891635212320) (lf 3359023) (lf 3359023)))) (node (node (node (lf 204817) (lf 3252619) (lf 104466221613116) (lf 204817)) (node (lf 15637815465) (lf 1135002771931267118) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1022431475360464928) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 828759092217905172) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 12482723845) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221903) (lf 126450683084854) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 140754334384208) (lf 14027448465) (lf 14027448465)) (node (lf 17114783959) (lf 103364159832086) (lf 17114783959) (lf 17114783959))) (node (node (lf 120407194820747) (lf 125353386082400) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 96766418878476) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249059064) (lf 6936714450018637217824) (lf 17249059064) (lf 17249059064))) (node (node (lf 88521290481808) (lf 1035922479140749356) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216705583) (lf 1022408384273760268) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498697) (lf 91268994875406) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211577) (lf 8560136017098110894116) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646761) (lf 3383707) (lf 127556100358206) (lf 1646761)) (node (lf 12550758563) (lf 12080382004) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1022413883576811558) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992464) (lf 12616957972) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 14630469639) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 7896134307331279798330) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832787653) (lf 7010402336126691033100) (lf 14832787653) (lf 14832787653)) (node (lf 141303956054201) (lf 6493974574551758274586) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4093861901) (lf 7600869293167915466782) (lf 4093861901) (lf 4093861901)) (node (lf 136351858458776) (lf 9298140911126400680014) (lf 136351858458776) (lf 136351858458776)) (node (lf 2072797) (lf 1153030365653811212) (lf 2072797) (lf 2072797)) (node (lf 3195149) (lf 96767761055776) (lf 3195149) (lf 3195149))) (node (node (lf 55528894275619) (lf 981879283209945132) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570617411) (lf 1022421578547707918) (lf 5570617411) (lf 5570617411)) (node (lf 1117020816129425576) (lf 1153029266276384782) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211591) (lf 7969849215037097885734) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 8117423173124600873008) (lf 1138821)) (node (lf 56628540203047) (lf 7896044228741662457902) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 1022405086409916438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 846761396367736852) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 1134993976576671774) (lf 127557308317776) (lf 774698310208405636)) (node (lf 103915728511117) (lf 9150611980239078457396) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970471896088716) (lf 1022438074040942648) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2056419) (lf 7010456384819777716246) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 16912523388) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 136353267253326) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 6493947545257412608012) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 6936804518712649908250) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 34636831121431) (lf 136350046027806) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150619963546) (lf 1135026961187209306) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280644) (lf 5903633721598635327502) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 7674728328156437577760) (lf 3195173) (lf 3195173)))) (node (node (node (lf 565253) (lf 3457387) (lf 103366441533496) (lf 565253)) (node (lf 7046766629) (lf 8486430111093989425198) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 15234973722) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 10737680404) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574581174406) (lf 1026919680013271092) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189316623) (lf 15435874358) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416623758) (lf 1044959920871243838) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121147479) (lf 7674593214670058078230) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1026938371710943318) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 138553095848026) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 8117288045344570212364) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953151) (lf 114359544709146) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014031999119) (lf 9150620975343705309214) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021037) (lf 9298276031209849946212) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777095) (lf 6125039686479826386958) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522863) (lf 120957017227296) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253511) (lf 3449251) (lf 1153035866433257532) (lf 1253511)) (node (lf 3154485291) (lf 9372080992216517935150) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 16845635616) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 11811553300) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940559) (lf 102263641866298) (lf 14026940559) (lf 14026940559)) (node (lf 131404458745999) (lf 1135043453861691446) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107586627) (lf 15235514460) (lf 6107586627) (lf 6107586627)) (node (lf 66527500640313) (lf 1153025968278323222) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 981871590588432522) (lf 1117018060839911524) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241050) (lf 101164465455116) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260675) (lf 1153011675298037792) (lf 3260675) (lf 3260675))) (node (node (lf 10805772432) (lf 837764096207568940) (lf 10805772432) (lf 10805772432)) (node (lf 69823216672799) (lf 1022425976460066828) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129454243881) (lf 8117360104038119899150) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 17181212708) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1812062219) (lf 3506559) (lf 1153030369411907652) (lf 1812062219)) (node (lf 33538393350181) (lf 136351522422836) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832722117) (lf 1022425978204897318) (lf 14832722117) (lf 14832722117)) (node (lf 13577312604388730732592) (lf 12751192084) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161240211) (lf 786439) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914660876304) (lf 981886980865081402) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14497235140) (lf 720652908340871180) (lf 14497235140) (lf 14497235140)) (node (lf 1153058410315055288) (lf 7231844337501482516506) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4093911061) (lf 963857187447685150) (lf 4093911061) (lf 4093911061)) (node (lf 94905178124558541550665770) (lf 981902372954128470) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 1153040261258608652) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 7674674284960909033504) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414891845003001860) (lf 1026915280557473836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 124804904730644) (lf 14161600707) (lf 14161600707)) (node (lf 1117020815994978472) (lf 118756785979406) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3408207) (lf 1153029267886997542) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1153030368069730352) (lf 1204359)) (node (lf 783718705347707014) (lf 8486340039101441851438) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127007486173379) (lf 1022431474689376278) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 10334978068) (lf 1859787) (lf 1859787))) (node (node (lf 81605370651179753903570950) (lf 94565516541959) (lf 17181638744) (lf 81605370651179753903570950)) (node (lf 130304812884133) (lf 1116991671688364084) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920481182758551622) (lf 140752723574840) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1859763) (lf 6051252714582900473878) (lf 1859763) (lf 1859763))) (node (node (lf 3825410069) (lf 17046741118) (lf 3825410069) (lf 3825410069)) (node (lf 837768498751226002) (lf 14362083414) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068102) (lf 84671790792716) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224522429) (lf 7674692296060883664922) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 34636696870927) (lf 8486430102297896402974) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504365) (lf 1035953265466703968) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474179749) (lf 82472901722126) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326245) (lf 8560172043696106668064) (lf 3326245) (lf 3326245)))) (node (node (node (lf 122887) (lf 3441009) (lf 1153025970560024632) (lf 122887)) (node (lf 11342766245) (lf 963865984212058158) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1022407286104293408) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 846766893925957652) (lf 2072813) (lf 2072813))) (node (node (lf 2214731791) (lf 117653515976709) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943850287122169870) (lf 17046683702) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 140752723673156) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800631) (lf 6936768487716607623190) (lf 8523800631) (lf 8523800631))) (node (node (lf 6107127827) (lf 1117010364258517078) (lf 6107127827) (lf 6107127827)) (node (lf 103366241173668) (lf 917600) (lf 103366241173668) (lf 103366241173668)) (node (lf 16711885001) (lf 6936714439023520940044) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118619838) (lf 120956614574106) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 855771900802187406) (lf 98967589650476) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 138551150198956) (lf 9298276032309361573990) (lf 138551150198956) (lf 138551150198956)) (node (lf 131407143297191) (lf 7010483402019495477262) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 17181179936) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3375485) (lf 1153042463503122492) (lf 1253509)) (node (lf 3959775243) (lf 102266661453876) (lf 3959775243) (lf 3959775243)) (node (lf 6107521035) (lf 1022408385884373028) (lf 6107521035) (lf 6107521035)) (node (lf 16040911023) (lf 990893079265738772) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 13825515598) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 119859250413626) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728659) (lf 2097251) (lf 1728659) (lf 1728659)) (node (lf 141303956300009) (lf 114359276273686) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043618172539877081226) (lf 138547391594608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11511025036863824265240) (lf 138555109113976) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 103363488743436) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 91270202834976) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 11543511084) (lf 11208532131) (lf 11208532131)) (node (lf 140200551768223) (lf 140754333827084) (lf 140200551768223) (lf 140200551768223)) (node (lf 108807456308923179341512744) (lf 101164599672846) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506491) (lf 96768163708966) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624254603) (lf 837756401169678366) (lf 17181474884) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 9298086853637220974644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906513093) (lf 1022418282294476848) (lf 15906513093) (lf 15906513093)) (node (lf 958515) (lf 140750776483860) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 15301640199) (lf 1237015) (lf 1237015)) (node (lf 97318457409704) (lf 1135009369001033786) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106587207) (lf 846753699786293260) (lf 48934106587207) (lf 48934106587207)) (node (lf 1040507) (lf 87971265249306) (lf 1040507) (lf 1040507))) (node (node (lf 6241624097) (lf 1116979577059983390) (lf 6241624097) (lf 6241624097)) (node (lf 94905178124557991190806554) (lf 117655261151318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401054597152) (lf 17181016076) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277077) (lf 8560118000500578123808) (lf 3277077) (lf 3277077))) (node (node (lf 125905692565667) (lf 98967723868206) (lf 125905692565667) (lf 125905692565667)) (node (lf 1459205866317692932) (lf 124806918242324) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 892971) (lf 17181032462) (lf 892971) (lf 892971)) (node (lf 3359063) (lf 118758396592166) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548871) (lf 3391835) (lf 7969822198936891752496) (lf 548871)) (node (lf 8412490009117514285188) (lf 8486313017503677579310) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369543875) (lf 124808529051668) (lf 15369543875) (lf 15369543875)) (node (lf 614443) (lf 936831191234035732) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 927828393717252126) (lf 1153040265150922822) (lf 13624369291)) (node (lf 97318390292621) (lf 9298140896832749518900) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832672909) (lf 1044959919931719728) (lf 14832672909) (lf 14832672909)) (node (lf 811059) (lf 14764703764) (lf 811059) (lf 811059))) (node (node (lf 118208171532435) (lf 15436144742) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466419) (lf 9372080998813587701818) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 9395404812) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056411) (lf 91269800181786) (lf 2056411) (lf 2056411))) (node (node (lf 10478164998020239933452) (lf 113260301500446) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 103916399648923) (lf 1026940568519573594) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 792711602964168718) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 103364830920736) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3408231) (lf 118759067680816) (lf 1335443)) (node (lf 1384489) (lf 125356003328046) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1022408385213284378) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 792721498568917012) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96217938911371) (lf 11677319175) (lf 17181769832) (lf 96217938911371)) (node (lf 8707655931444491223180) (lf 102261024309302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 15235252284) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121131061) (lf 7674566193072293806102) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 1026933973664432206) (lf 10805780631) (lf 10805780631)) (node (lf 33538661720085) (lf 138552827412566) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 6789122472035066576908) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8117423161029972967450) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282395) (lf 981871587702292510) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389107771) (lf 138546787516512) (lf 8389107771) (lf 8389107771)) (node (lf 1062975421309026468) (lf 6936669404126758780942) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375405) (lf 1153030366995988512) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3424627) (lf 118759604551736) (lf 1237127)) (node (lf 12416524453) (lf 981880383795314734) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1022421579755667488) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 855775192826560532) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957261) (lf 8926396470) (lf 5435957261) (lf 5435957261)) (node (lf 97318524477583) (lf 119853210615862) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226540187664) (lf 15235416144) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130791) (lf 7969822184643240591382) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008776339) (lf 1117012563281772634) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 15301738596) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388745191374874) (lf 7010555458514021908492) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304291885304) (lf 6125057710773940551712) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6509830169) (lf 810742498443296812) (lf 6509830169) (lf 6509830169)) (node (lf 34638576148511) (lf 1022399588180606988) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 8560009904213916385294) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 1153018272636338212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646737) (lf 3506557) (lf 114361960628286) (lf 1646737)) (node (lf 11745452195) (lf 113261777895476) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 1044959919126413348) (lf 13893198019) (lf 13893198019)) (node (lf 62129722695761) (lf 882808885621522452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 14362402902) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 136351925076026) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 5903597691702104670220) (lf 14698569875) (lf 14698569875)) (node (lf 136905775325369) (lf 127553416003606) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812111373) (lf 783713204097630238) (lf 1812111373) (lf 1812111373)) (node (lf 136901614280857) (lf 9371909873022863589454) (lf 136901614280857) (lf 136901614280857)) (node (lf 1810651) (lf 107761535320076) (lf 1810651) (lf 1810651)) (node (lf 3260681) (lf 7010555469509138186272) (lf 3260681) (lf 3260681))) (node (node (lf 12013887651) (lf 138550008840236) (lf 12013887651) (lf 12013887651)) (node (lf 139650795946142) (lf 1022408384407977998) (lf 139650795946142) (lf 139650795946142)) (node (lf 136904835899593) (lf 104463134605326) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 8117414160427787976742) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 7969840213335401267248) (lf 286739)) (node (lf 1368103) (lf 1026916379263418414) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 17181728788) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 720660604922314772) (lf 2056429) (lf 2056429))) (node (node (lf 9731940491) (lf 86870479208478) (lf 1153040265822011472) (lf 9731940491)) (node (lf 103915728511141) (lf 1144013269855109172) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280788394124) (lf 1022421581366280248) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2023651) (lf 140753058463764) (lf 2023651) (lf 2023651))) (node (node (lf 963857191877664902) (lf 1106032) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3959873587) (lf 125358150811726) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 82472767504396) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347548) (lf 8117360110635189665818) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18144022454287) (lf 125354929586206) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911211163) (lf 1144034160576036954) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 9529622542) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 104464342564896) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106501) (lf 3342697) (lf 17181311024) (lf 106501)) (node (lf 7046766631) (lf 138550143057966) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1022425977399590938) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 936836688792256532) (lf 7584194605) (lf 7584194605))) (node (node (lf 6420178585566483398790) (lf 12080021509) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 14630469686) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 1022431477373730878) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 8560009908611962896406) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 1135020364721520718) (lf 14563942553) (lf 14563942553)) (node (lf 103916265447603) (lf 126458467762266) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769417) (lf 7305631306099873546252) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884832075838) (lf 8560181047596826542106) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 87421577519247) (lf 8486529181489698734110) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107757) (lf 9371981942711529554020) (lf 8389107757) (lf 8389107757)) (node (lf 108203214782563847118798886) (lf 8559982882616152113166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 1153035864554209312) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335889) (lf 3375481) (lf 8117459208518689669180) (lf 335889)) (node (lf 15637881001) (lf 1144009971320225838) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 1022435873407041568) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 846773490995822612) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956877) (lf 12483338298) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904807) (lf 7516979254) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912791167120) (lf 15235481688) (lf 114912791167120) (lf 114912791167120)) (node (lf 16577781975) (lf 1153024868766679062) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073901723) (lf 1035953267547095140) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123407855654) (lf 15435956326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 1153018271025725452) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249042680) (lf 7674584212968361459744) (lf 17249042680) (lf 17249042680))) (node (node (lf 10805821592) (lf 94565516623916) (lf 10805821592) (lf 10805821592)) (node (lf 69823216705567) (lf 1022413881831981068) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273498665) (lf 8560036925811680657422) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227961) (lf 1153035864822644772) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7379454317793767374980) (lf 3408255) (lf 17181425726) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 125356405981236) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 1022418281623388198) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992432) (lf 1044938474622779412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 963872581281824826) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832836805) (lf 7674485122781442850828) (lf 14832836805) (lf 14832836805)) (node (lf 136904835801273) (lf 6789122479731647971354) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6241345549) (lf 8043591150937750011934) (lf 6241345549) (lf 6241345549)) (node (lf 136351858360472) (lf 1035941170838765646) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332555800657) (lf 8117504218126684389388) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 1153018272367902752) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 981879284283686956) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 1022431474152505358) (lf 13356277955) (lf 13356277955)) (node (lf 1049465172316979368) (lf 8117504219226196017166) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 8117423167627042734118) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 104465416306736) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 8043618181331607306286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 1022418280549646358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 855768595756695572) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 11543085061) (lf 17181573200) (lf 1171471)) (node (lf 130304812916909) (lf 1035926877858742324) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062970472298741900) (lf 12348842040) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 2056403) (lf 8117261029244364079126) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 16912449543) (lf 3825410071) (lf 3825410071)) (node (lf 12148170899) (lf 138552290541646) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 6789095450437302304780) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 8117396139432208695322) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636831121423) (lf 138549069316126) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224218816401005428890) (lf 9298276025712291807322) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 6789077437138304417806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 7969876233336327274528) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155205) (lf 3285391) (lf 8560136028093227171896) (lf 1155205)) (node (lf 3825606697) (lf 927837188266770478) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 16845586458) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 1044923081459761172) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842271574514024582) (lf 1144013270325116980) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994319) (lf 917558) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071970524325265550) (lf 1022431477776384068) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147447) (lf 91269531746326) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959676955) (lf 1026938371845161046) (lf 3959676955) (lf 3959676955)) (node (lf 846777897163571364) (lf 139652607492186) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711885015) (lf 87970325725196) (lf 16711885015) (lf 16711885015)) (node (lf 141304358887615) (lf 8560226083593100328986) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7010483411371519295630) (lf 9372062969021915398174) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905971885) (lf 9372063007504822370404) (lf 139100905971885) (lf 139100905971885)) (node (lf 135805324288199) (lf 6493974567954688507918) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178801) (lf 8560280130087163756576) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384583) (lf 3473785) (lf 118759872987196) (lf 1384583)) (node (lf 3959791659) (lf 837768490630168628) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 1044959918857977888) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 140749299908628) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 1026922978548154426) (lf 10805715085) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 1144052852273938486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761491) (lf 1044959922884509788) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466164312) (lf 107762206408726) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 981886983952621714) (lf 1135032459349426276) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 31339772813353) (lf 16643981424) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020867820175514) (lf 7010609501709550452748) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293443) (lf 6789149504627947126816) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 113261241024556) (lf 1335331) (lf 1335331)) (node (lf 105015911243935) (lf 1022438071088152588) (lf 105015911243935) (lf 105015911243935)) (node (lf 66528037642341) (lf 96766553096206) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391803) (lf 6789194543922755797030) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597722763) (lf 3539327) (lf 1153035866970128452) (lf 9597722763)) (node (lf 26941055082509) (lf 138550545711156) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624713357) (lf 1022431475763118118) (lf 13624713357) (lf 13624713357)) (node (lf 974965) (lf 140750239547412) (lf 974965) (lf 974965))) (node (node (lf 945853788618670227) (lf 1106016) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 97318524526761) (lf 9298140900131284402234) (lf 97318524526761) (lf 97318524526761)) (node (lf 14765670596) (lf 747674506507747340) (lf 14765670596) (lf 14765670596)) (node (lf 1121531562716496056) (lf 7674566195271317061658) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6241394709) (lf 86867861487646) (lf 6241394709) (lf 6241394709)) (node (lf 94905178124558541550665754) (lf 981902374027870294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401323098192) (lf 120955675049996) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293455) (lf 7969822190140798730272) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414894044227608580) (lf 1035922479812231212) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161633475) (lf 124805307432980) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 1153040261392826382) (lf 909421) (lf 909421)) (node (lf 3440975) (lf 114360350015526) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 8117504237917893689392) (lf 1335431)) (node (lf 8486285992611741450374) (lf 113261375242286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 15234940950) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 1044919782924828692) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723245044590043142) (lf 810743599364210734) (lf 1153049062452035672) (lf 81605370723245044590043142)) (node (lf 130303739076749) (lf 1135006070466281524) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920481182758551566) (lf 1022421581634715708) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1728691) (lf 6125039690877872898070) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 17046683655) (lf 5972893717) (lf 5972893717)) (node (lf 1482805) (lf 125358687682646) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 1153006176397639692) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609606910172) (lf 8117414153830718210074) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 34636696838159) (lf 9298086841542593069086) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094124085) (lf 125351842578528) (lf 4094124085) (lf 4094124085)) (node (lf 1062977070778040516) (lf 1153003977508569102) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162407) (lf 1153029267484344352) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3457393) (lf 8560172056890246201400) (lf 188423)) (node (lf 11879653543) (lf 963865985285799982) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1022408385615937568) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 936838887815544852) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473615) (lf 117656670355510) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943849737030778894) (lf 963883575726948406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412305) (lf 140754334285892) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986798679) (lf 96767089967126) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959644171) (lf 1117010364392734806) (lf 3959644171) (lf 3959644171)) (node (lf 103366442524836) (lf 16643981408) (lf 103366442524836) (lf 103366442524836)) (node (lf 16711884953) (lf 7674584201973245181964) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118554302) (lf 8560280126788628873242) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 855771900802154638) (lf 7600869300864496861228) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1135011022429913260) (lf 9372063008604333998182) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394310) (lf 7231844330904412749838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391797) (lf 1153049058693939232) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384581) (lf 3391869) (lf 127555966140476) (lf 1384581)) (node (lf 11745468587) (lf 8043618184630142189620) (lf 11745468587) (lf 11745468587)) (node (lf 1695947) (lf 1022418281489170468) (lf 1695947) (lf 1695947)) (node (lf 17114718415) (lf 12348489748) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027071633) (lf 13825531982) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 12483035194) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 2097379) (lf 14698602707) (lf 14698602707)) (node (lf 141303956299993) (lf 1153035863883120662) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2214813717) (lf 1135043454465704056) (lf 2214813717) (lf 2214813717)) (node (lf 94300641405253634983526424) (lf 139654620758136) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725987057755) (lf 8560136003903971360780) (lf 68725987057755) (lf 68725987057755)) (node (lf 3383707) (lf 8560036935707285307424) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 105015844126878) (lf 124804099375118) (lf 105015844126878) (lf 105015844126878)) (node (lf 108807751456828358694338600) (lf 8117414147233648443406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522875) (lf 8560081975002093977638) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10403045515) (lf 10603446277) (lf 1153049061109858372) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 963869282746941492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027366541) (lf 1022421580829409328) (lf 14027366541) (lf 14027366541)) (node (lf 974947) (lf 990906273405468692) (lf 974947) (lf 974947))) (node (node (lf 47832447049751) (lf 15301927012) (lf 47832447049751) (lf 47832447049751)) (node (lf 797232803100295312) (lf 1144016568389992506) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587159) (lf 855760899175251980) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007707) (lf 8560009910810986151962) (lf 1007707) (lf 1007707))) (node (node (lf 4093812749) (lf 102265185058846) (lf 4093812749) (lf 4093812749)) (node (lf 105016045559987) (lf 1135024762163822678) (lf 105016045559987) (lf 105016045559987)) (node (lf 12986944727638820388896) (lf 1153049057351761932) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293461) (lf 1153022670414479392) (lf 3293461) (lf 3293461))) (node (node (lf 125906229436579) (lf 7600869301964008489006) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940559313576148996) (lf 124807186710548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 1153049057485979662) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 1153040263003439142) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p34687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47d63b2884d0ff547ce02282e08f2f21343cb51f181aa01ba8f7c13100dd056629b852082af05640108156a1b3195435d90d8a3db0de48f1854ca3d7137c1fa8422a3d30fd41f784f0a3cf037c0e9806b099d479618d831922e5460e38286612305478e3ef87e3101d478638286cb0cb21cea8efc7010792466a8eec57b21c7438c40251c38d86470a8edc7070ad21c7a8ecc0dd03a51ffe42a87fea153136485451d781c201ba8eac7e30fbd44f63e4882b908220aa435c701079244f2395c86b0faa1bf4395868306e9474e874885ca3a30b8c16c51cf89a615128e6c701028a15228e5c06d0609472643088148fe721b43f951458b0a45126a3c27b1a8d471e35c864d0e51471630e869b0ab1470e07f8352a38310442d651679032459a70bc16502ee385a8dfc45f091946f6226806ea377118c26c85670ab11d9e3b380508f9f21343e751b9849217ca3e9c8110fa546de2698508a36b1c241ec873ea3671d7c39448358c8e1ca2304c8350c1145d63668738a27f1c2434f8319063645d42ad47598eb2217a3afc5630dfe21ac437875f0eb22174403913f0bf61c528d8c75f10ba1c428d7c2690c4d46b6384826907b219843a08693073146ae05684b2a353103424651a38dfe20648d19166a31f463c3ff51a78d3e13ca8d2c70904d20f6433083910d261d028d1c8050e521d7c33b885d0e1d46864368804a2cf1bfc2a485470bfe459a397c6fd0e5d467e384826f02a20e5a8cec8150af5466e35e872c90331bec435886f0ebe1d6442e880723351d6e3ad8818a33715242a385fb0cf61c3a8ccc0ed02a9465e0768110a32b191c35e8728a30b18d48c28728a327136c26e802c86031c241ed874085fb0c0403282fc8a471c240a788328a3f148c348851ea323195437e86bd07a61caa8c7c85510e1463623584670059462e37e86b90c9a1caa2d8c5850b6146262c4865b08421b3c2e2518788be456a8c2c7b50e29460e1ec873aa303090c11e85a0a2ff16242c6821e90631d7c4188608901b1d6c406517d8dfa45ec38790d190ba1d7c402886b21a145ee22b86530dfa19dc33d872921c215128bcc861100d45de237917588da00b28b9c46508c200b2870d0e1100d45c6014815487ef1a8404383f701ea00b28b7c3b50c7e0a928b6c2c5060545ae2e485aea2d320a443851678d021ca28b2c58b0b1a00b28b1c6bb0e514586337915f90be218441d515da15a20e23d6c62f228e19bc3d6886d1071456e320911aa2b3191c8abc6fd0e55455631c8626a2a7161c31b85a09cef3e4473b81731ac945460f28224a29f02b413483d705b9453613482dca297161c31d911a8f6b44d4435475d8eba1ed23d8c7b110532154414514984b60aea8a3c25505ca0aea1b6c36d0c11451620885b0a287036418150d98dfe096c1e681430e63436439851418286436a89fc6ff0ac6151433d8712a27b0c3c1ba42b18bfa181c33882b1093d44ee12d830f06f91ca637e8728a27312e43365137900a44d6436885c8f6721043d95133843a197411051318092087432e87ea86c30d8402887d10ecf20dc3b3512f87de1092896c039047a0774104512b81ba075204ac037052a02522aac4df0aa944a61898390a24f1a4c34f851ca21f16ec223910ea24b16242de8626a2470774103512180960fcc22f8422a23b08fc11e82a49f3b44747ce84351f59447e31c85ee9f4b312c2178c4c9f273e4c7d2842d1f393e4e21984391f25447621e84391f29446e38482630c4d446632d8f5388be189a7a3cf471ebe08a47a94f47845e08d47a3510f8092443a88bc049048201ba88ac3df0cc20f8a889c25f0c82118c313511180ce0194029910f844200ac213510d9f7e19ac7d7510b852a0c12884c0f509b20552883c5890e0a1b2c3505105853643ea881c33506d1440687d8641054943fe1c18152a1fb1bac1b7806b0be543ee01b80948f2b216c3ca47eb847a1faa87cc12d03a51fae02481dd0441001600680050002014420987610faf21643f5478f8fae21843c750f78df643d42a48377100a19f43af885d0e2d43d637d87d50fba1d7c3ad885d101a151c2a4867b0bf61c5a879c7030c6e1c82878c45100dd17e62fc871710ba1d7c3ea884306ea181434545f98bf217f4345837521df211c42a87d8a18f1c1c86350ed8cc612da875c149029a00b2874c86d0fa9439e37e830f0d7a0df485f872aa1cb43342bb50e390da204a870c75910dd07460e8855aa1bf02b416e50dd8dfa1f5c3ee87590eb621bc40687290bfe152286dc6fd079a195412d872f21b342fc1bc50d786260cf286ac1bb059206e22cfc5870b3d434e38384630ab1434637e865308ae1ca43408544a19f05141be50cda15a204a865c4050059432638384df218f11a42a950b38e0e42ca862c2032187161c20685a6a1831aac31a83ab0e2142ee37e90c0a16f1bf485d875f10ba42dc3eb875910de4306396872f0cee17dc38850b786ee19f485b50bf90de42f643087d6a1771bf43ea886b06ee1a0c39650b986160dd285bc3790bfa1c4285ac6fd100a201c3af875910ba21bc38785f70e5142ce234883389be156a1b6c86110650dae1b6806906d542c6187837aa15f1bfc0a28378a15b21b443541d189ca139c01641cf839e018c0e850ab87e610aa854c5690aa517b60318069060917ae2f5806d0bd9) (ReplayFast.packedGroup 6 0x42e635f91c0a163092c87e4d1b8e02433a68cc3c921cd21b62c2926890c31c1c922485b82ee346a42cc1751a31215638090b890a700fc8fd484d849647f2425c6fd2269212637f91ce9087192c8a34841878a44ea41fc6fd233520de1239102905f01e487f482581b2442a1bcc70106f116562c185948b5b16142d641f3806607ca0fac03303e907c601981f087fb00d41fe43ff806a0ffa046c02f0119040e01f8102820300fc08040fb806203ea04dc03d0135027601e809c813f00f404f42198082086210bc041042d100601a840083ef00cc0fb481f8e0242c220ac0430829105e02184168827010c209472d8dfa1cb22d7c5850b5d206e430881e8ed321b43b447fd90da20923f7c86d0ff91f1643687c4802720dc00947a3906e1e8a3ccc8370f311dd641b87748fcf20dc3f747e3909a1f9a3d0c84d0f411e16426878483b71f8c0ed47cb8fc61f2a3d5c7e30f551e363f1878c8f17206c3c5460990821822410c841107d204642a88528f8321543e047e990aa20823f0c7e10fd11fc63f0882e8fcb1f843f847bd90221ef23d2c8110f491e6e408879a8ea7216c3a9479f90b61f923a8c8590ea11e4642c879e8d17212c345476b90921a2a3b4c8430d15076e3c881da80a31dac02847638ed201423b0c76300a11d563b0805080271d5400947578eae004a3a9c75300251cc61e686550dfa050c12d87308fbf1f7c3f1887722ad45ae322858522d5201e1e7814506ee1a2437e83790c0e1a0c300915710de2184403854c86eb1c041ba437d8e020df21bbc70106ed0dee380837a8e1f1bec38747178df61c5a38ac6fb0e29152637f85488a9b1bfc2a645458dfe15122a3c6ff0a8d152e37f854a8b2f160c2cb45998b0616622cdc5830b352b5e0238ad6a3d7012c8f551b58cc246d28bac70522e945460249150a26308f48985133809244ca04ac0d9012946062c39180a25f012c897516f84c645ba8a7c663229d465e0239196a4f7194c8b148338e0e20ca2aac7070aa944a63849128a24708f4891510f8486443a93cc07922090876024821c843f012410f422180920882112c0490449109e02584268857012c215442580961092211c04b084510a60258428a157012c855473d8e0a1cf239dc7050e751cfe382873e8e731c1439c47418e0a1d02111c0490445081e01c82068aaf1c1c2ab43998e120e622adc7070ab5154e38385528ab31c1c2ac50a98e0e42a2391c7030e4507a62c681e887f3162c1fc40b3808a02ca05bc045016d17162c485c48217011c085410d808e0432088c0470221043e023810e816b011405a40af808a02ba058c0450161042602381088b43161c2d045a58b0e16922e1c5890b8517062c485c08b7f16242df420580720812106c0390419082601c8208841700e410543918e120e421c9c70907250e563848394872f1c241cb50c18df643022d1c5870b45169e2c385a68e4b1c0c39247218e061c8238fc7030e3d2bde37d8af6a3771c1c8dd5065807241928e2c707238945fe024917e8ea31d440095277815e020493ac0830c4d49ce5ac8a2f05ca279a938c4270b160fd4350526f9a1a380c0b38e90a09f1a8407b904ea4db187c137826d0d4249ae27084e30059413e30f861d011245927f3d04f0b563f9a934c64d0b5d499e34786f0a4cb011402482da95ef1bfc3808af6a4c718cc0f7827ca4af495c930c04b0a3d497e2c6861f04120a9a5c1c6b90d762e0a92ecde9056a3fca731ce6302be3c6a92dc6c90de9496636485370de9495e364851f0a420fd4212525589ae13d2929c46b01520222928c12f03a9346e0af81731a35493e09581290de94936349924b8de21bcc0988368a49313b4350524788be12ca922c4d90d41490e5a98411164d4906920817702f6341a920ce8702e635da832c057003e0822755cde720ce126c8324dc39df63aac0cc8dc2a47f006c00e8154a47b265c0e28b40a47714f437848238fbe1f8c41147d58df61f5291cc5850ca21b0491c51c98afe217e8e4885ea47308542d7472b8df61caa1b0c11d06c148de3d882baa46b1aa431887118df61c42919c6c523051ea642087a8a463059c611522f80722ffc6308325191948b601c90d6a4573bb471381671a4948a602e922780b60752389c6fb0e2542e612d90b8a44b0a1431352239c72488669d81671e0144d626985468e571c4489a872a8ff321043fc51b19a3234a40b38ef09a33057c0b98d188fab46c43ea450f8a1e1a8290fc31d0d414876380825b078a0dd2411c87723151f0e194882310821f0a90dc7b30fb543be877868aa43308a463c4805900a21b44098576a42f14dc28e52159082208a8c2c55f23090f96382870905920f92909c97f24230f545514765909a1d9402851f5a3ea01428fbc05123ee07c2907c6a90c62160c19d833903d60e6c2cb8711241b208442a8862a41714540df51ffa3fe47f437a478190b21e02904c82b101547f609691fc908b2184422868aa40f157c8be5205a40a27441d089bca40b0e941d58a5c8ef7216c3bd47778f7a20443bb51fb81ce040a56bc12b021129568fd8ad714a91f1e42a87c6a4071ab4423c855108e1a2a3dfc32910c21efa3b8c8590ee1480641587da95af0f1456b476d90b61db28ffc12f23fb037403751fb87920f3450851f981be01ba4a6c94b129a01ba8fbc7950ec5)) (q (ReplayFast.packedGroup 6 0x124aa27c12d01a246f29fec76d0f3e023420082730b1e083225ac45327f912be25784b48f7b19643a042f18ec61ef4178544d8aea4272a25c5f3289301a42a0544788a2113c036806b0de20dbaa22c0630a81510e06d84cea73f01a49cf54418202003c10b543f8606092c12686f8a87b04b40ea543b888e10a2a1cc1a70e794a6e231929aa48f197c92354378d2213caa1ac12f285650ce03381d4a86319841ee873ea85f182c30c8492a85b19049be542b825e1502a14c66b214d509e0368065099d50960768ad6a8470374181942180d20752a0fc0d724a14f9e31693e6a83b0384267941b80da0c0aa0cc6110c4a0a92a0bc63f0e49505623984850c4d504e12784530dde17d2a08c4eb0d41503e0798079281b0e1c0ad540b90561daaa04c0f30d41501e25484cea80b07841045403847a0872a00c59d0be94ffe28a810ca7fb1bbc2f953fb80ca17ba9fcc53708514fde211842527eb1b3c29053f3810a05529f8c077019e02c29f7d15727db42fc1ba53eb88d2156a9f4c24504114f9e8b0870ea1f3037487c53e5832604549eb80eb0ee61e1408151bd807646f2601c031006a300a9f1c3e1015a0f8a9f0c6b50a56141a9efd19309e94f762959026a7b71da442746838d060dd29ecc0bf017a3da29ebc07501394f5606580c11b6d4f4e3c28100a7a3034c16483e521f94d369a6809ea79f01ac036836ea78b01949e253cd82520dba9e5d26b0a414f26349869f0a414f1e07b802ca78b018c1b753c380d60dba89dc44122754f064088870a77f07640f853bd8522081a9ddc39f075227429dcc2c901a60bea9dbc3af276b18d438a53b38f6a4d4a9d8c26307294ebe3da8714a75b1dec3c153ab87f200b29d4c07902a936f60cc8dbca74f0ecc18987210c260e5a9d2c399063604429d1c2350ecd4e863518712a73f018c181539d84d20e62299c7670a65200e32a8a4a8a67200c299539b8c7e0ed4390539981da042a9cbc6810bfe15129cac61b07314e4e31f8720a6eb1ac49ba53918d7a2ada9c7c65b0d9e10842df538d88a617d29c5c1ef0d5a165a41fc3d5107d4e261848846a70f181c1be5385874221529c1c6b3108d346e1e5825b1a354e0612f82a8a6ff097c16e537d84be189a9bdc14506f54de633083d90e8149b6189926d22514dde1c386a08f9f1eec3e78362a6eb1c3c3da872ca68b0e9c0a19344a6e7180c2a253638d5618d49b153718d8a1cf29b7c6350e1d4db632a8a50a5c71aac971536b874e43d44035369a16a459a9b3c2030b414d968b49238a27b44f41a744c7887a131a9b1c3ab0e2d4d862c286c1108d4d7e1898392a6bb04e49adc8190e59461632b9184a6b309bc1ca53578b8e17029aac2030b4d4d4e1d686ab0e250af604c865705794d46088919701de0e4a9a7c76910b94d363b28772a6971894154534981fe1b0c8db5347861e0dda9a2d0f506ed4d0e095810e9607035c2484a9fa6862a7c1cf8b02a6870eb41d38a62a6830904111533f80ca01a40e6533d8ac23ed21fbc7370e6a0fdc88d533b80ce074a99cc1c51f614cde26b84f2a66b04b41b75333880613c2998c13706ed4cbe1898338a65b0e0c0ab532b8d9a1d02994cee1032637d2993c29d0c4d4c96101863b0b4d4c8e1d98724a6430c2c1bd531f8cc6189a98ec38307c54c6e1318390a6330c4c35051f5887a08ec263d1f5098d4c5e35886a326054c5643787590e1d4c4e31886a90e1d4c461319128a61f09b4986c26f23254c2e03d90faa61307ec15252f38d8e4bca983c5e125254c1636586590e714c0e85a85450bf617fc38787b50e514c0685685450bfe1ca297fd2150b294bf60e78f90a5f7008c18e52f38bc24bca97cc80d0a8d4bce2df85c30c1619748c0d18125e6087297bc7b50e214bd60f08204a5e707742d052f187de108a977c71123a60dda976c6590d96111422985bea5d7196436585c50b7e090c2fa52e984860872973c8670e1d4b968bc8544a5c70eb438b52e1838a3ef296fc3fd0fc2014296ec6370e3d4b6e85c86d725b31ff442752d78b8e1b5a205c6390816167a96ac84510dd4b4e13482e0a5a30d5419b468b901a1a2a967c6370b3d4b3603f80aea59714f437a52c98eb22142963c12902114b1612785eea5871a942e586d8a583093c2f952bf8c360e5295ec24b06d14aee16e82df04ce088295cc5070ffe202295bc7bd0ec54ad61348390a56701fc05b52b184060cda8a3d147214d4abe89b8716a55b13642b392ab881a13c2871c1c50272438a954c7810ea946a631c91a8a54f18f438f52a580fe02c2951c6110e3d4a860768152a53f198494ec6c50e714a6e2b3929989b2154a94bc66122e94a56330873ea1c7151c8718578a52718e4206859ea52344dc389528f84b60e9c38b928da3a60de2945c0d501694a2631e8720a50f197c8ba52858a564272941c63d0ada1c7a940c0df039949fe0c7857aa4fb37240ca8d9ea4ef09342f7526988ae151292fc0ed021149163b187bd05e9483e26f8552a3fb14ac36b51fb849a17ca8f6c6c5239f197c39c47f78fee47063ff8506a337034c05a518584aa1822257c619095d451e82586d5213944ee1f78426a26b0db4413510b8b961b5a881c6fb241d43fe38091ec8563195c15845f98df617e287ec04524ed439e2c3925ea19f1bec8c247ad85ca1eb20e8c70703a1) (q (ReplayFast.packedGroup 6 0x71c0e487650f760bbc1e6882310a91ee62c388ff0d36158459691c50292263c0e288f48bb31a6c2c485c90bb2176c53887b911eb0c3437684f28f731ee409a8589120a240448381c5038e07244c887650f760524597856121b60bbc64147b98c3a1a6c2c48559165e050c2b08c3282770ed41db839b0b0e162431f8273167e53e466f871d244e2ce459d8adf167a17241098bd7052a04ec09fccd718ad04ee59e8a6d0d36161c2c486e9027654242f7413b8b122cec2c38b3911ea23c430a861f0b02089c121813b07860f3416c8a2482771724315864d0d721ab418586fd231621cc438886f242a208442390bd0b2a165c336866f07d621541bb81ed019a0bbc09f813b0ea61ee2109c21329f9489e01b9226aa13113427854fd8d1e53f460481d52a021bda604d4fd24a12f5ea848c5117ae05cc6045509aa122f2c0bb8bc4aa1305ec0c08bf6a44f187401d84948427084c0969226aa0f4adc1775505826201bc1258247054d05260a6814922c9333e1238208861b310c61e832517ed09666608ccf0a06307a109d4fd2879076e12c821303da0c340ed5503849e0da266bccd702ee3032a80c5870b1253fe03580690bdd53f603280dd01ae439aa7dc06503a953e65a18b3f0d1e18543a18738a9ef115c2a454f588a253ce07084cea9e3191c3589156a9df182c30982dca9db079418e54eb8c76167a9ffc12b27fd53a626e810ca9cf11a425954e58a32146c35054e384820882a70c1dd0409537e06c90faa9bb08fc12685c2a7c3134c9f054db863209b41c854d98b8a4ba42df4f038b4e09242cf4e3d9e0634f40b38e3ca9ab159ca6a54d78c820aaaa6ac69f080613da502c6a51409534e36386a0a9a303640708490a99f1b843504b0381be2c0aa66c0d7092551dea3b8578a997011c02281c0a98f053c89f94c6a99353141cb54c7829e53141cc513f8d3e44faa62c62504da09bc0e854c381ba4942a60c4d30a9952fe35e9156a97b162436794b6a97713d424384f2a9730ecc39054b789ae1a82a5ac6bb09a652caa57c4d3295d52ce2af9302a173161485c54b1824e042aa57c55f295b1c3c89b9268a957197c18054a98d6a157c29594a78e1e4b2696486d6a4ff12f422b86490c5a157c387886510ba219c3fc91a10eb6127c93f8548a5cf203431692e6a94b10849c7949d0a4a171456b8243004e0872a51c0ff1d594b6e32485850ba24b6aa50c7fd10b9527e43288210cd944fe2ad846f227d527621086cf0a39526e31d82a8a93312e4a4bc5c70cd9148e291814f0c4a0e62a4ac5d70dad524e2b68724a92315a439251198b124462a47d0ad238d52360a793ea93f727ec36b548b8dae4b642d65489862e0cf2a43d1570c020dd2a42c8111079520e1848768a903178437b53ab8ff212729adc55f24d24d5640688670e294c3689b8546a5ff171c171866ea5a3171c94952818d3e514c9868396a347100c1fc517d90e621c490a88110b2e1b640f592d0948b03fc75845098a12289250ec2030c760a92284c62d0a12159438786a31459286e40d883a942f175c2cb89fb0db1285626b8540940b175c2ca49fb90362142450d2ff10ad227e09792808bd318e424684950b3e036c2f485e700dd142644f85090c5a22842b289630e1e285c35492ad143526e615682a903f6099401649638aca0e9c38a48a1913e18b4323855f23461c5438786a90d5622841d383af1371228645089fb081a258a4fdc64126aa258e0a18a1a9143050c4fd489f8a1218b4323896328f60e6c2b2870f0cee1aa43558a051142227c983840d255a4a4c31c85e9140e169c50185c722fa468c39489ff026a21cc22f94531056208410285ad0cda098c8a5840f09720e5c24b869f063602449d54a098b9216524b1c62d28f618b42b283af0e1e1aa451390c5137521b634886f68a13291429b862d0c8e258c9ad947b0cf619dc35483a70a4e285450d930725261ca450e85c710e621c441587ff10da14241a68a08a6b718b49ad547f8d560e84388547b8aca1c52a3bd0cd0e51258e52283c328ee14dc293862d0c8e258c2af91a30e2a1c3c09a839b0cf619dc3549453072a0e4c394862504de1a7c189831b10e22284500889f140a00b43ff8507081a103c1fc4963a8ee149c31686470aca1c54387839b0cee1aa439488750eb615e40e2947b1406258ca3ec14f237551de31686ab26b715943874a458aca149ca3e86470e5e21d43ad94770c5a1c5438785770af219dc35486ab097212f4522839b09ee1034a3d8a04948b0e6c26c947f148a058c9ad547f89d61a7c94986390dde123419c845f13fd51f6a3b862d0c8e157438a870f0cee1aa4355915710ea1d6c1cd855d0a4e159ca3d8a0326b6058c2bc547b86260ce43779293144d51e63738338a8ef18b42b287150e1e1aa435583a7075e286c4fd89b9218b1904862547588d24a62a39c40d09ed4d9e31d9366a4db1c249365471a2ba19b2a37d239042a51b641687cb06a503c607780f128d71b8c3505469864a07c2a33c10d28cb03c407786a0a8c701dc06790fb27e202bca30c45f0cc650b2a2fc0110012126c04e84130ef31f943bc545d8436516e32e82d8a8b31e443aa545781ce03ea24bc60b0c321242247c4970c22123aa2ac48b08f2189aa29c31904da0e5a3c8c7810f22040410b818b055e02baa28c6130c4a) (ReplayFast.packedGroup 6 0x2fc17992270f6d57f606795fcaaaf01dcaab561b807a37f2a89c0cf2a251ef636587bca92718f4a4952f188824bc2898c1dd226144be220912ea24700e489156198cc602b4170561787921f7c435561584ae0f241ba56138d9653626eec1931bb94c5698a94beabb70c5caed561182e63962b07d1d510d21c4ab06c1430a91582e1db8720ac131524b03d0e122ad58162fb85fd27dd580e231920ea3df092c8f75601848a0a4418255ff8a2e0432acec44d2b3957f603b93f10cc602baafdc6cf0b8557e601f81190ec957de2cf8206abeb08bc2c981d903e557ce30884b287fb092c9cf836e800f001c1fe55f181b256e2af7c0d3259957b630d8625096d57ae1688626aa73063ca9c55e98c16186c152427183ce09c2af3c6c90a49579637485f4abc7037c92855e181aa02ca878c24d21e1577e04380850c4d57762da84a70849576e18a802ca8070774a0151f9824e47e298cc7092631576633083dd0e75575e18a83172319575616195d381a643f2ae8d15f0ce1573e9718309269d573634886f4ab971c1433087390d1e189aa22c7710f020274004810085bf019ca2242d785be186c16b55c98c6e1c92ae3d1292b8b184c39255c390de42f49a355afab5e1232ae0c4e70aa556fe8b283ef0d420c6401655bd90ca48542cd4a098c562822866c835219a15f2addc0d72b7301e487d55b79ac6060473a55b5812256ce1328088ab63096c68c50859bea423424d9084ab5f190487d848eab5b42b493d55ab8cb612ca3e9c35f0fa60402ad4c4232ace109aa04c0f52811569e2f590c38c72430aa7dc06929f556961458626ab4710e43b35591888a01ba785cf0b2b22393aad0c6df28c90ab6229959e85470a8c30982aca7bf008400e8017004e4f7aacfc12f2aa556762ce85f08b7316e4110559b8b760882accc13106dd565e2238426ab2b114c2a05593840a53ac104559182be3d92ac7c0d721f55636366954eab17093c037558981a2074a3e9c7d30f11561e0d19398ab0b01c405d809cab0751940855581888a108aabfc0ed021955f69f883d72a2555ee26c90d2aaf3197c39f5577889e1502abac079220155ce00b801d00dd55c60f0831caadf005400d806e86630cc4350556d80c6019c50a556b8d921b1c213556980860fa496f55678cb61702ab2c0f509b2056aab1c07b00fa189aab0c0cb018236e2a70c23d29c1557e15a809aa7af06649eb555d83664b32aadc29705f955660959398aaaf033c87d555589ae1492aa9c03701ae01ba252c4a50956189aaa8c42d07d2104c3f6c3fd0f3e1fb2aa7c65f0e815486257845f095a50bc3319520aa9b0f7410e554b876e505a161c2c3059a189aaa4c2770119551e015841d043d5516034806b0b7617caa00c44d2801550e3b1835d8fa60d72aa0c71d0e9154fe01280b2a67704bc99d942a83eb08a40ec81f4aa7b093c12385a0aa77135c29b84f4a1e30384878553980ea026a42cc85919e6058c67e55378dda0ce2a9acb390b922ceaa99c07f22c94f9605e93e4aa57187ca955213a4262bac55e83c71331484e90983c9079e25caa98cadf07922ac2a97cbf918be32341938bfc97df02f45f7552d890632daa95c2ab2a3e0aa2a94c66b1899549e34d83fb09e9547634e83389977161c2c48b49168e2a562e88b44952720844054a918b0e16245488a950ba22a4a65bccb7197610d46645219aa3a48646335525864e4efaa91c0cf2a4301dc057551f8b0e16349f45433988a308c0b48bf697ff01aca19413b8c7e04eca494a9d87ba1d0254cca9d15312fe6a8f8bff06422fe2a8fc323064a31829e1c5890b0e093c9e185f0aa3b08d41178c5c996f10f421c8cb6a3ef07648fb551baa3605d40b18bf4aa372ffc0af8c2caa1f546c5e9d50f17a605cc5ff550f82ea543aa8dcc4517ee54660bf8bcaaa2f1d9c3be80faaa2b092c1b7551380ee02caa88d11d0441543e0bc8bc4aa1b54346064c87867a0daa63cd50f190e08ac63c550f847208bc636550d82ea32a2a85c15f1869542630487db06f553f6032806306e153e62e48b56a48b17245a84a9d8b922a72913c77101352e7e2c38589173d47162c3858d199d2e7e5cf8b9d0bae2e825cfc5cb0ba22e7a8c5c35b156124366158c25064a2fd209dc13b0da6161c2c485eb121931262c98c48921b243409d4cd1822a040a486c90d19b53256021803f183530ce2c385890bd53026621857119292f5e6718cd10daa3272486c90d0b0e16245a785cb168d24362c385890ba2175c5a24907814612ca482c5890b1a088247fc6070a9523f62c3858d0492082247ac249054d1eee6118bf502e62f222ecc1430b9f134c2a3413b82761c7466f413f99a2332c2ba8c58827718fc1db869b027604fc9148c0909e5084e2279445099d04fe2c485870bd62d445a48b570b9204fa09dc69b027600ec27b413b8c7e1c7c3a1813b076a0edc10945cd80a21f84200421384261a6c2c385890b9a2d345aa88f516b51736109861d0d36161c2c485d9169e24344848b470f7604fc2e685cf11fa15842a98b3091fb09cc62881c703924914641829517ad1766109869b0b0e16242ec8ae115c623d62e4813f10471ba427945d9842617643ddc6e90f71176609f85d917ad1ee634d84f28bb30e6c2c3858904e60a6c14a85d911f223f45378b450ba617543dc8c511906)))) (q (q (ReplayFast.packedGroup 6 0x53c89f8522ae971b34b8c57498d6220d2ba3c84b2e8b43848b1526d876649b2ba1c64722c55d06aef815aa6e71bfc394887126e621bab9fc5890bd6338ab9ec63d29215cee0af8e84a7df0f3432a825b27dd5ce6aef8152ae6f02b43319735a356189416e57338ca62c32995d32b0c32483ab5cc4572d715cc605681bea3834704438572f8c360aa2b96d51303795caeb31840507f158c6b1796310aa55ca63298728ae4f219c9a9528da51a1c4ab92c25b06f52e762eb8b9cae471d3c8f0485587422152b52c6cd2bb25a92b90c1e10d415c7e36686a0ad4b5c0488a91748aab1c1c366920f0aaa187423796a4ae3b07ac194571b86661a82b8cc74f0e795b5e85687a690675b5c419571780720cf2b8ac66126555c4e21086cf0cb65362b88c74d0e455c3e06b943cae1b08542d85373908e45e49b9570ba1c249a2b84d1e30a995c1e04b82beac1f06fc0dd807f01652156b078854ae0b148428f84e1084946be3828661235d5c0e1dd9038ae031b3439e541b80ce506ab7fc7050cc2444ab7ecfb91d1605cc6bd56d3ada60e62b39c3db029e59cab7dc3890c4d5be63668300adef117c24856f587ba553ab70c3b32dc15bceaef9692ade305fc68956efa78a50f2b76d66329b15bae1da931a83a704bc0e954838d6e520ab74c6590b7d4df631f813b26f9004e0098102adcf1b3454e48179042205ab72c6370b4d5b8e01d80390b4d5b861ec9634adbf1b3428e4a9d8cc22a72b6ec46309255b6e2c2864f08ae18229c1c58527055b6689b9312adaf45dcb6ac61d0d415b4e13183c0a2ef0c548bb56d1abb61a82836c66b20d95b3e1cc839506260f02b66c63909215b2e2c983fead93059c69a56c78cc612cab62c3e726215b0e13483d707295b0636085acad7f0c4cb1d56bd8d8e16fab5dc6930ded5ae632b8608ad6f07ac13e56b58092012c2e247a38c4a0a9a10bc2170f461e1aa62c64529895ace4318712ad63085442156afa27612b2b56c13504a60e62b55c1dd043d16be32285d10d6616bab54c5d10d661b62b53c5890cba50b2b46c5852d19487e014802b243d5a96a048152ad4718cc2ca401380261e1ab50c5850c9e1822b4fc4df0d415a7601584052c7d5a6e2a596998c0e0de2b4bc07902b55a560d381caad2750240ad56918c56175c3364a1b940a286c3364f1782be3c5ab47c54b0c06211aa8ac5ed2a2958e62e096390b895a3635f88468f630aec3d885aea3a319bc8e885aead171ecc41082bb0cde4d5e10793568eaf1e6c3ab5629862a58a2b44c6590d961702b43c7011012203c42391d50c0a0df2b14c2612c515a16308862505555a0e01c803705455a0610785c0acff00a40ae53898d6e4e22b3ed557037959ee034806305f5356e7358d5b02e63e12764c17f03023e126f0cecd032637826eecf7b1bba3b22b3cc1691ddd59de131831307620e5a988c3b1262159d622b854ca5b3085496c54c58ba219ba8c2c62f23092ee6a62913f072d2ec65d885cb17712ef62eb8bbcace70e6430d86250e821a442ad448988ee1224313539d87b24e72b38c6c90a4147669cf91d8942f18ac50b566f82ea05e4684566782ea05e467d566587f62812ae2d5c5072d3c3e787966502ee599ab36c64b0cdd59ae2f08ecb8d8e17026efcddf1f0a064c76550cb8c72167c86585a0a2e300948b8566987ae58d2b33d66502d63bb2b32ce1102ca389a787cf6b1ca6057c78756638096107c01651d1841e4742b30c6190ab5597e06d95b8acbb448c16c82e1048a590ab2dc7fd107159661268304975f17445d75657810e01e42495655a8120552b29c047008a06fab28c4472c91593e0708304ac9b449c56b8524ac970c648608398ac933c0c2f9859ea5b31acc32285d10b5e4b6436c5647891e124c01d9172ac8b0dbc19d564381a60c12b20d4c5227e0e62865c1ff219558fe2d38f03040958f641585b0a357198c8d5563b84d20f5c1cc52e5a2c6134c972886eac73111c2fa56378f661f22984c261261158d613491288147028c25754c9829e532205bd2b3016e02041cb50ef861e051426990ef268d58ce31886a90b2d45de34f831722ee156a273d0d30aae139cb18c46f005958be272846d0aa558b63208494ac57118c8ad4c87990e0cdab14c1fb03d1589e2b1813922cd58968609452a46f085491b961eaa131c04a84562384aa498a87fc1450e5e1cb430085ff0d0243fab10c44708454306011802702a91eae1d5825505ca430493187ab10d14bde97b9156a27b1b0410a913d2c3d4e16a3f91d32709587e2e49238ac3b0d6c35b86d8a62b18b498a435d84660d72ab4c42d2ad11f4e08b87d2a9a71624a6952db8d7e4b6a871c56121c549c60259270ac2f1af4b0b545f8182517a25ac24f0969512e229944aa8df1b04a3753458ac64d12873c60d21cd1eb632587acac2b0c3cb0a56138cb2584aa5fc647297d579622995e4a3f3011c8fc5549818a5522a92c2292a49076e2c181daa89f093ca275469846651a2961c6b32585580606c9600abff04acaff559d84925672aeec4472bb9571e1d995c6ab6b04bcabb559b88ca56d2abec0cf2af950061249400aa57090cacd53d98d9a4de29dfc229277d28163158a04a7ab1834a9550b98c9e42e29dec2452779489e06093d890a703349ea48418226214a412c70110811ede125882485e7) (ReplayFast.packedGroup 6 0x59dab1cc447049217d2a52c65b2949581ea0182012c71529e359862d0ba2529aa50c62d0b5e5284387484bac0e212abeec4572fb95fc68af9234976b17442e48bb4afdf01ac03485ef0df15fb618487c106595fae32f84aca54301fc95057e9895a5f9e2228426afcb01fc0a957e38d921bdaa38c64728e220d293fc6ab24fd5f8606e8304ab171144ac557df9bfa064c77457dd8ca64b92bedc6c50e86473abecc4bd0c5a15dc42f870eafaf158c90657d58d621ca2be9c55f2625079e31381e7063951de358856128ed5cd6056866301be0374b9a4419883212babe8d42f2f9f13bc24b57cd8736524a0acc4d702b15f2e33d870ea883008c013815aa3ef1b143a047a18ff2128a114c22923ed1e163c287a128815f2614a95f0af8f1a84a04854f02b55eee0698302aef7043c08486c928c94b0e225803b008a034c8f748a1a586172c450571d876a505a074c11f01d2545aa5cc513095d1f0e06c83048e8f349c0c08e288db31d1c5b0860515d61b4c3e18b4d0c6e1b6453c874d29711efe89a92388db31f0c5a6874716c21adc184835b0d4e524c94990c30736171c0f587bf0db15c0e10a8b548f871d1c5b0860515d65c0cbdd8a7906121a942c786d32ef61f0c4f4874d27351f0e1d487c2ae071d1c5b0860515d6440e1d994928e8f1a8c385860515d61c243698b5b0e8e18b488189e904c61904b8e870f2e06219458c882b22322d542e8974d2e7e5f16a308a30ae3b15945a1570396b618b4351870f10c61f04432882116b6440c4f4862d2e065e9c5a15103875e440a98fc269263d440e5ad862d0d461c4443188110d6e5c7436b85272f8a2d3443188112e3a582453c86a30d6e1b641aa860515d60c4c88157c596864ab459b840d2e3a2d6c31686a329524954594571d8b8e4a4cbbd57038d46171cbbd97c50c765eec53c85a106120eb4b8e563386824e0a906c4d324d1211eb19920d2625181686e8b430c0a1b4cbc0874921ba2d841d383732f765c0a302d0dd0c0a04d40a191bb166d181686e978116c22d6c31683a70d461594389885d21d2218c408886510420c3c38086b7103e0ddc30282572eba211c4f48b5509a25f1436b97a70a4e14ac58c949d16515f162e393672ef55f0e0a197c18ac253dabb9c40d09f15c0e1b59702900f0f3c403573f8b0e5cfab65c4392d953b260b98ec8ad3b18e4b4e564b84da592aa2fc42f28bd573e35d9772ab7f161c98c537d8e064df29c5c6332715513e022944ea8b30104a2c43f78e120fda8bec6a522f9294e35595ce90a3012cadf47c38c664e2c0f787c28f7f1efc4284a418b962eca51cca4114a6104451c57bfac1e034c0df5241a4823ed471a81811a6d5ef612b89baa4034874900974caebf0c3cbaf921caf770d6c53c56e98d965ba2bdcc809101e211c8ea860506f55ede39c91150e795ed60f18224af67196436594030b815ec60e280991b895b8e31b96e2af5f02b487657ad8c5652162eb9495290a5e9abd5d1d324395ea618783c726615e9e32484bd0cd95e96322866caf435194084578d94e627f417289bcaefb0d6c4fe521d861e4872bbdcb4d0bae2d6abb1c25b06e95a4632484bd2d215c46367977aa3bf483438750dda3be1b4cbc687272efa5c44bd086b710de42f42b483c9061e5d8c4ed90dd13b95e86bbe978d0c7e1b4c393874d0e415e36bc697a0af47098410e57a1a5362cd418786b7079243745a05387a17a45e49c3579f86b629dabcec4d927d5444e25e86708fcb191c33647578e0e162432e91128983130424e41f580661d5c0fa44158fca105297fd36725fe28729c3d3870a995e6e9689238af1b0e9cbc6561d8c321252b04c6a72c3943760a1856121ba5822bcbc137134d2816502949507f6149c27854958d4a5252bb6c7032ed95e0e22584f6ae175c2cbb9560986fa18043039608ac1718fcb05577daefa0e6c1e4978d2f06477c43790bd2f2a4d1a97ed23d25f95df6bcb839b07920c3c26c93eb026a5df41bb579787360f2435b97970ca6455c43790bd2f334d1c09a91baaf2f0e6cbc69783162d43fe2958576900f201c85f90feaf2b050c59a4877a3aa21dc3ee880d09a6455cbc9c5ff0a995e4629086cf225d5e3e89784f4af1b1adc3519770af17174485c578982864d1abc3c5692af55e162b49474af071c9cbc0c6d32eff1d349415615ac2a5df68ea887723bd5a3e0a1968eaef710842925779a71e2d3abbbc2572eed4a8e9518556aee7194c8ab5771861e0f24b0287112ee25dcabbbc6472c2d0a0e14182930c4d502e2c2940b247156c632a95b0aeeb103c24e572ba4d645ccb95802ca937098ca4d5773ac0a4bdabb8c85d0c0243a443547ad842a1eb2bb7c25b2ed55db6331937c9347050c4d1576b86ea474c38b4a1b8bae286ab40c6590d965a02bb3c60b2ecd5da6316870eaecf50bc24a8449099d4fce30f861b0e125be4366940927e54d3e2c1934f26255d964319352aec70e8cb0a576184ae585abafc2150fb21f1c1a7575d8ba21adc41488110b5e0d1436c575b90ca218c41588112eb558f6a328110900358f4400575bad520d142d747df8fbe0df2bacc5d12eaf20949009238a62b191c98a575584be287247fc14311fe0df2ba9d1d306e927ee2eb89fb14095d461d991290c2652e22b5c4630ad6483aba7c24304455d3610a85ae8a47)) (q (ReplayFast.packedGroup 6 0x218c354830910561f1c1a99361247216c428285c7165214dc37b4c6d8b120abc2c68225176e31b2c4bc587169a187434d813b2cee2d8453c863125c615742b185598ab22cdac4ac61f0d3a16342c583970296051c490891d005962066468c4302ea2ff2933cc19069231c2520ca4119c53366035806d06d12eee6298c0b02e62f625dbcbb716b504fe09f856d25061a6c27986ed0db12e96096836900ca50f209fcb6131022eec22584ef311a04fc347869d0d2a16243a58ce319b2290429b927118f615945d24bbb827e1d2c671926714832ebc2c3858916ae29045dd58938b122d52c48c12d225531ee63d8ce2ab7b18c435495bd2625623e09886ed06dd62362c4858d29c5330e66b8b4298f731ec2d58cc2b11361fcb1d58818b1a161cc408247040e04ec8e283350b121fac01c813f0c3e1a743a58ce3195631ec607987b072e2d542d58cc3009661fc0e7817518b1621e5df8b5ab1036204c4394933111622e09d89e8b1131d2cc405887b106621638e874ab1071a6c27b4cbd8dda0daa634cce3197a164c6344c499892315ac40c13f0b0e338c65e8c690b262d32c3fc1470296459236cc6d916bd61f6b818a30b0f72bac1d38b60ae075c0c55e53c395d60f1455e413f968661ec9e186ef0dd6161c2c4813f08a24b12c3dc5870b124b14033943cb0f30364c3bd56f21f561d6229987498fb31f45fac17302c22fd2c3ac24d27d961ce62082751889335e0e28998981b530c62b8c0d19ae1c7465458718b0e1624127844d0be161be5e58c4104ee30f263ed23117ed0bee02f805b05f52f4663e8c5f04ee2f42600cc63191e0c94600586d8b12162c28a84269893312461e4c0d82ea30328efd1df0b2961ae067806eb0d3555c16d586783de27a2c32cc69191209dc5ed4c9d98d232741928c0eb0c7090c8bf58618d1e1a6c34e86950356069c82753fb8b0e16249dfc06727f51e661af8799277d2ebe2c48baeb0bf08fc1824bbf8b0e16245a685c916a92ede51882e513d12ebe5d785d70b922efa5d7c5870b122ebc5db585d8cd63222c2cc5870b1a0a3c1228206aa53315ca948c409767161c5d9858917761a3cc2c585b8dea114c93b553381da54cac2cc6f316ae172c671585788a617bac2ac44f099d6146c288e3902f6342ac28c17730a147c622791f0b0a73f5481782771af961460c08d3ab09f288c17289daa1373ee484d857521255b4eb698392abe7182caf9584d97b6303c0b98c58a55310e495445a18c7617842d0584b8ae615c484758499f1a1c747c058478a6e1bc298bc4d3262d61160ab815309b2008cb1854a78d46529ac21d0972112126c6fe58418d9a137cb1b583f8cbe117c25b5185a30a202ac1ecd731e72059c741510b8d66442abeac6532fa960ee32c86cb2d695ca622b92e4ad3346acb6a97ae89cf58bc87584e6ace70eb4c19566195760f14517564d888a4ffc28a8029084558de023804b0a495646349964ca30359ac31d85e1230121ae8b288608f1f1c743a746ad829e59cc349869f2cc1166e2818ee886c3012cac8432da38658dc15f41a18f1e068213ec86f217a21c43e088730f524854319825706160e7435681ef271621ac13e83292e520cb42cd843904720d8287bd69921ed105620a8050a04b07ec812546da8da16c215dc65105751cae32a872aac6b0eccb1a50b7879e04dc85b575fa91e217285bc3a7216d355e0b98d56a70f063c6f3487789a621dc9c3837d10de18048ab567589a659d2b63c45f2d8d5b562218426ada319f438851458d7e4512237c7070c3a11bcb68455b8e0e5b542ad48338e0e137c3668832a9db1b04baf53218b121b3c210865b2e221a842e2946529d9486e1cf90af82864c8215ec25b057a486c857583990ba1c523eac7d506f560de8ea88690e29600e12d9802a7db16242c385f08e571cacc1b867d27d960de8ab86770e5560d61e494beb06718b438854878d7a521a38bc3a50c6a095c3ee88670ac6050c38b98318cfa0dea1f9c5c50b820fccb1042bb878a487410a921b057560be09a9724b05b500c10e8241066d60ae1248206b0530c641368398b04f558c04a5825867a0ce41239334b0473b3c0c98de2b043460c17e5793a15a4684269979322c545163279144a607134c35d9302b03f01e4016569f8e0e5a7ac0ec1bb00fe06fab22c0390675241e2668906ac73017c01c805d2c8940960ff91230b8a58e42e0500fa01e1c748125357a3a65d8a421c64b0c5a1c3c43287b305ca210c9ab93e6b0371d3c98252d7a5ae5ba2c0cd11d0445605e2eb85cb169d605602082289a371c0468d5661acc21d029bdc14526f6604e3448546afeb1824bfa5811a3a648d2bfed3052ff9346e0a284572ffe1f6c4058d1b0d121532a45c6b50822193ca4551fd8d6a47f236cc6d91579603e32d84212e2206bc25b580d87aa2aea89cd1392355602e1e6980aa917172ca45580b87a62a8ac04c55d2625434e0a790d2ae530a04062827ca603468498050e1a1c25ca2a4ac64109194f06358974927825252c03d06b032e37e2c02c6550e51600e1e583788d071cbc39686010d05600617182dcafff096cb5c56d9adb2151ab43d6870a991e663cc87d09003200428649b58b9226d2bfec5eb214d5fee35e8ab8aff3191c39757f78b9242e2bfac8652625536620e94d8aee31af4bb857f3829e) (q (ReplayFast.packedGroup 6 0x3302609ccb909de1624897869b0d1e1474604825916113036354863123bd302609395869483011c0768a40980311ec628847f03022f2a5fcc5870b1249da5e8c69b29750bce15b82f291431a9431888a0979b43ec2484b7996ea15945bc4bc78b12162cb6a4bbf835256225d7c1a7039d2c161a28a0a948316342c58037303d26de11f82c722fd23f6164955c916f035c0969694908f1a74c2c83392a3d1eee14d95568ab301dc04a439d85c21eec16e42d98792284a09fcb2d03de276a053c5cb29f1004e009839d014d004e00983c3116e04fc518839d157a185430f869d05b226641e38aeb108e0e4209fc8b70ab2004c1e18a3111fa04fa48fc04500920b8247ec6150c3e16243f5951f05b104fe1ce855917862af4009861f0b0e18342c4858d027e0d1447e8c6118e254444db48fd8ab223f41ce83ba827f0e742ac8bc311fa04fc1dd8c8c91fb22dc518891d06b122de55e80130786187c34e83c507a226645758921123a22da2accabd00260f0c09f861f0d3a59142ac83c507a226645758921116f61fc1cc455994620e7400983c30c2a187c2c485590fd60b643a588b6904719bc8af98328ab304fc34e833a873b2af400983c3027e1a3c30a861f02760e742ac8aeb078a1b6451886f3123e2f3416c45598b1a04ec2c3801307860e74ba8820b157a04fc34786d9136e1bcc2e388fc873b0e742ac882307662baa411c39d1046156600983c30c3e1a741c88aea873b0e740098abd078a04ec1e1813f0c2a187c34e85870b122d545a68a3113d21b04319825716b659745df8645066e0e6c38e8559103e1f6c415882123a1156630e869b026a050c2ac48fd98be319c1a2891f18b90e7609d85870b1a082c4f48a79136e0e7463088238e3a208a009cabd00262c1447e88478b0e2d345b0863105c60e6c91a886510422d6c2c48b55177e211a45bc13f0b0e162445b85eb148122de34785870b12616c37947bb8b12163411f822086b32fe402486150c3e0f5c8f98bf8814f247c3dd401380262ebc34e813f06b222dc0538a78975f23f41ac80130c3e1854932869d027e22dc5fc8999178e2ebc1c18b43039e07145e88c2297f31a74c444bc7960a171c3ddc74b0f7522deb2288b6814f04fc34e833b0c3e1854932869b0d3a16242c6858b0fd60b6c16c83e3014e06d40d993c68f7704fc34786f314810d6618f8b0511fa004c1ac8bc70f762f4609a868f0d361a744cc81390ab62cda5e3c359026a0c7c58288fd0c3e1a741cc83ba86b30c7c30f861500262c1447e813f0b120d643dd82d90fd630023ddc3d707750d6618f8013160a23f42c3858d0f760d64034820917a11eee18f813f0c2a187c2c482dd05b61fac5e343598c3e18540099265160a23f409f83590f762fe21acc5890212302401c87eb22ca01fc1ac4c09980224341c197e497f34fc418f86150c3e161c2c4858d002e008405880650442082487382d9121a0e0c1df47bb863e004c47e86150c3e161c2c4858d014a2f443f5820b05b20a6c58288fd039a0eec1c187ba97a30c7c58288fd027e30045e3c90d17670e0c1dd4baf8c2a187c16c891f1969004e0098a30960b23f409d8b0507662ebc1f08bb705fa31fa5d7c6d9175e23f458283b302760e6c09f868f0b0e16245aa8b4d13d22bac5ad86c10b92095c18783750fb620ac8b5820f06922ecc5e686f3181a1bda5d9c13f0c2a187c16c82db07c6555c0d981b5035a2f1c1ac816118292ebe09f8baf310e326a5d7c8fd160a0ecc09f8c8f07c2622c5d7871d0b0e16242f5950127f61ba464981d518122d0a5d7c13f175e247c5e84baf827e1a3c64d8bb30de62eba5e8c13b0d1e185430f85870b121634c1585eb259649dcc348bd0979b4fecb2c4b058b1a04ec2c3820b160a26dc6314b05960a208e306871f0b1a04ec2c3820b0d361b644db8b5b177e208c6334b058b1a04ec2c3820b11fa004c306871d160a0e0c51889b707ae30944cc813923b62cda582c8fd02760ee248fc5890b1a090c11048fdb126247c47e8c9e936f29e4c338b4c91fb04fc6468bcd0c3e1a7447e8397136e48bcc3f8b05198631125ccc1c516852c1634e861f072e04fc6468bcd136e48bcc3f81ce936f04fca8e8a7891fb04fc34e833914f204fc2c488fd18e21faca9748fd827e32341ad831f0b0e16341a48c1911fa304c034820917f123f618f813f191a1a3c2c385890b1a162c0768bf9185a23f41048ca900da16ac6508425084e61b408390b30dee26dc5cc81451609304e08481b10356546c6224bcd808e0124933491f923e2f32583c3ad073e2c1a5e6cbc3027629e41d489e8978729e41d68b60923f04fca8e48478c8a19ba1accc2718260d2461541db8b92211a009c5890b1a0abc112801307c261f46394013855e187c34e835907320f9c0ed83970b1216341129703184e247c61f80dd035a2f9c03a80132cf6075248fc161179a0fb614a82fc86b316242c682af044a248448e970330fe0f9c63941db855e1624c3e8c6c802716245aa86c10ca2246c48f8587169a16341578225184e31cc1f3818b178604fc637813b2cee625c5b08a7910ca218c43486a90612076c1ac882b0f8e0d4c9b085b101d614141f6801298db16245aa86c10ca21b642c38b4d0b1a0abc1128c7307ce62541c18bc3027e1a3c636813b2cee625c5b08a7910ca) (ReplayFast.packedGroup 6 0x174030854100b6062c0e68037038a2fa44a389310a5638c469981671df12fa60e281391df92ec6316871491d723cc0c58915038a15b402e805b039a005c00a803b09ee136447581550ac22ec25f3c74f2d492f968e6860726f52f8e0cc8eac97c33d2c1938f7097bf1a7c27b4bd98d2213da5e8c05d007601849bc86910d9a150427a4bcf8d3e13d25e4c6ab06164bba5e2cef31b7a3a925d8c03716f338ccb648efa953319041534a9788be133a548c3b3245928ce67e8e2b02c23852508c0ad2bda5862507c6a3295127de2c188310f4e498a3f0c4250a491e7622f969885c3012402286250c320b823b7c0c504ee57d43ce87970fc21dbcb65800d011926de06a89b693eb051c18d963a936f110ca0348fd81aa110c254953f0849227615a82ee8f7344cc9bf821c8f271c0c38483ba8f230a1c9854559864a39ba264c6c128150bc60f980b924a2013462941f3aa4e08a2026c0c3009a2f62027cbc902be2f12026c4c9019622741788559136e328c63b804d009e16342c393bd18ca301ca9282732be1013e065889d09920bc42ac8ca302c630c2026c0cb113a08a42c684c90b0e4ef463281f30b26332417889b718ee0764022803700ee45940728559009a013c05c868f0c3e1a742c4879313ea30743c888fd069232bc64882c92162557405991cf072e4f8a0f9c0cb0b1a13242c393bd113a319417889b718ee0764022803700ee459407285590f7232bc0f9879311fa30744faca412a3523f6026804f01720d343c841f383b2013c0f9827329bd1ee6264889d05e2011401b807722ca02e434d869d05921ee4aae80f6913b120c43bc22907f6620a3fdc6bd061e21da3dcc1b5059202ba2f8c45117f1085e1f484128203085c08044c98192032c2648c810be2120c64145f1819205dc5fd42298452302c65c85f109de05dc66a477f81a623f22f8cc0b0f7232e42f8848717b117c60b98228899303240618bce861b089c8bf921885e3032c5f7422984520c341788b7901a20752178c229061a0bc466f8cb90d1e13bc068943d0dee18542b68749039e06b43a044418b122a4454c80a70bae2a5a186ca3317e50bc665c8a3319be08a41788441089a2fe45f4830d17d6161c2e3803b0c2a1a6c30f8bd109e615742b684c917da0b74c318be705660d145088c0d141d13260e781ab034e61846168c18888311345fc8be9061a2fac2c386150c3e1a742c484ef0dd22f7c62f8bf10be256741218be506760b6c1928c270882069c0b58be088832f9c5f58bed05660d144fc435d849217ba178c22901a254040ea422999be28cc65c8be305e211345fc830d180208a2186c6eb30e108a665c8cdf14662f8c2c382f1089a16242f78c43188208dc62680cd17ee0474018858b089a011401d861d0c1a16341218249187e30f418680410452313c277849300ee00b407280fb0efa1dfc3b3835d1f4a0d24c368c148453010462080cd17ee00c4293843b17a2318411442f19802315c626843d17ee11045e580c705e2132408e811f18864b0c62744c998c630f44db8c3f03b2315c11a8033007648c44db8c3f01a601142c6858b00fe54cc0168c1501ca51641a688fd188d0bc662684411796031c5fb8c57087a318c61e82350066011401d868f0c3e161c30685890b1a3104a94986f054e27d444e89f7014e304ca998c1502260bc4157818102fe314462284ef0e3a1bdc1e0831f06ca08a410f8c3e88832fdc022803b0882044c5d88c14888301142c5858d007601dc0168bf7189a315c6318c3d046a11040668c4109920b243fd8bb1aa66308c0b5848718a11fee6238c3d136e30fc0ec80e500ee033c5fb869b0c3e1a7460a80f7069a5f243c88c45067a0e443c983272a4a0e8c52b44c9808a162c2c6803b00ee00b40678bf70d361a74a8980af090e314426480f72f92060c62244c98c2a18742c481072d5d110662b8c63187a08d40198c4d087a11043b287fb0ec21dec022858b0b1a00ec03b802d01ca2fdc2c38589090e31443dc80fb061a555c37692c30276319ca948bb10aca1322220c69b008600fc6258c15088261b4a5d4c638c3a18346008c6318a22fdc24981832aae0a6c6224c6398ae318c6218c010d1e13bc62786f70daa211c633d52916ad318e6008247238a0cd45fb8c630f72121ca8c8c4498c7011401d861d0c1a112c277813130d6124a600cc0117ed31862c3858d04e660acc374c5f8c3a183406f94cc9533162454c8a9098bb037c2674c358c96286e3158a1a985b1a3c34d869d0d2a014c06b904e9857185430e84b2984f2de40e64a3981ae074a519ccb9146628e46118c13090e31440b58bf6982731f45e54a39946628e46094c2599c661746654c13982630d260cc05503a9304e605816717b12de609787b896db15845bc4b6396c62da42b18b7296c715942b08b6c9473035c51c92510f7128e62438cb89467025c65c86150c3a16246298c1308fe12cc8978c190d1e304c520869b0b1232e430a861d012e11fc259912f0a4a121c2a995bb02762d8c12c812f19aa1a3c520869b0a4a56ec09d80d7181633040c18ca72f925a5464280970c2a187c2c48cb105ba0adc51c856314652d8e30a861d012e12cc34d855316c62d942b18cd49827187434d860d182613ccaf184929827025c65c86150c3a162423d84b3225e304c60cccc70936))))) (q (q (q (ReplayFast.packedGroup 6 0x1254249844901aa133a209c0152b1500363ba87e7013a003420948f387d210b41ff482f81da06c441748dd89ae1b2490b48d78e120c4ca5e48cf80ce01942f948c9815a198c1eb92d291871b84a0448c1886a10f483948b9806200bc67a48b58c561ad429594849163134c2b194ac915b21944b148a590221f1c35b835b2c120d3c2e3968091330adc15a8fee910337546e582b31bc9208e36498468e5739c40b98d608a970094014815a85ff19041328091054d0bee4d689770792260a135d77b279902ae01993a2814f0464081406184d602ac044405f8766435a02ec7dd23aa2034434854b0bf61c5202dcdb91eae0ad47b1403b802a01bc8f7824d0de500e600a80e121e247bc37940378a2a4ffc0148426803300d421a92de802f182c30d82aa802b005417f8017114a233c01c893b014e00ec00b801900be087401b890b123a229445c830f078a016c1aa913d12065a24375930480b700dc00b88a505fe00e645c88c9014e00e419f839b3022487201bc8cf002b00ec48e801505fe00e486b80170762229449a8898802b005417f805b00ba00e486b81cb002e0ec417d88a51172220447983d1038a3d9c1c188b4802b0bfc02f801700320874395803921ae0ec417d805b006e005403094ab07b602cc91484cf11e6229446e890b097a208c6a481731ed1208e6c38e4505723942395c2ff06261b14b1c42ff952e005c00c805f115a208c2e382ff12ba1cac4ab85c91186256a17fc2ff1132005c45288b11046171c395890b0f5623ea411c90b118222c454b864b122a1aac31682ff11320eac172882285ff005c02d805f06062a5c17f88d6927b1aac1d0976e926b0b9448549338c4a1242498c2e52c4524be355976891c70f149c248d98d4e4b6246bc3bb2d05232e269854a91932a5c48a48c782e6057c68a48c3843a5a2245fc71f0c7e0ee215dc25b057522d601b922a8ab3156481b83271cc122b601d891c915708548a241b78d420cbc926403b9182230c46081b71216005c02d805f0606195439386fd006e00e4455889904aa0b9401d8a91119e22e41f097611a8e3f1201dd6e311f6005c02d805f060600e445881ef1f8e00ec1d48fc280770e6c38d803a915723040db801700b6017c1818655006e00e431f968322de0a9c1cd88cf04a6585c45c48a982ce3c4a44dc327064a3542319c30b27dd00eeb718273002e00dc01c803b05f622c447d863303de27dc7e18fc708aa1c7424a41b7836e24522acc3210ab11cae01c803b0b490bfe00b805b006e00e402f864104c60c0c153427b879a1caa0dbc27b036e2174856890b115220d213dc1b710ba42b44859743232222fc0db885d215a242c01d953b2e9223220dbc1b70aba242c316805d00b600e402f80612ed24c4c38a86ab0736430c4a688b5245a258c46b41b7807600dc24784b90072430c485862d17d613dca9d84d9036e09ec3f241b7921620ec41c8759215a5d0c0db89332fa624c213dc03b09ee13645f5953b00b600dc030848f099e117c24a86410072430c13d8d411fa60604720427b80b6242c00b805f05fe00dc13d88ad1296250c455889b0abe0b946a548ad806e00ec2c98d6684f71c2c393827b0b2600ec3a5907c84f7242c323894b126a250c44d86bb04f6433a454c01700761ac435d88ad2a7622a2461c3d311711cae12d872a9183005c45248b38612238a449c8350f6a5da2422c10d037d0736323866e836f254cba18934802f005c053c039218623ea00bc8c7014e073401d953b002e22fc46186bb036e13dc26884d911822a5c46586a9296506de00b855d26262a5c465401791e6073435e805d002e00ec053953b021a1bf449e886f10ea1d6c4228a97007606dc4a484d90ace13da0dbc03b014e54ec4a0917900ba134c459855d241a151c4978135028604e446c889307ae453c056912b036d22ce01b803b09f2123c29384b90ac215da422c58300761aa498992350aba157c1cd84f709a21a7c26c88452e2e0c24459493d839a1af449e494589b25232463c0a7007654ec42e90ad039a251445f9743118d25160e686bd10ba42b449ec835121524ee02e805f06dd24b616e913305ad249e8569748814f07343938a150e92285448a88f3039a2fb40538039218624b449380392186016c01b803b00c2133c49e8567091d249e0e689270c62481c46e4927839a249c903862d12a524b605385c70072430c496893d0abe4c5c49d893512a64e3c2e8894e9277171c2eb85cb2ef224ea49ec9450bae250a496c56717cd029e2e38a150072430c02e803b00c22cfc4aa895f0d5224b40538959271e24f42a094b509f2159c4a3492d942a257c01c90c312aa18c459f805b006e00ec030892d240e251c2b384cf091d2fb601c805f00c2430c2fa90a6942b017401d80610ada28525f5c05d0076018450ac4f9142a13da5f3c05d0076018427c90c90a812a5e02d8037007601842b6863d091e23ae54b849491c7160c90141cd923a073434888e2839b23ac0e6805d0076018427a85412dce22025e8c4d30c5a4d6a475c6c511c7073454e8880839b198400b8015031607340a983d923ee005400b818b039a2f440a941cd80ba016c0c588f3039a23ac3858037002e00ec5f583d9021222e40e2926f01fe238ca9d8be697d719848fb88f300ba00ec03097150a822fac26c84f497d7) (ReplayFast.packedGroup 6 0x4e40e291dd0a91255e716817919fd24ee712817919ed205e1ad86b70db51fce0bf8d268483087412082430de51fa6124824f06751e1629591fd0ba2205a3b5d78309e51ace326864726d919be12f97a28b2f1584b0644cb8742255a1f5ca250bae163c36983eb145e1d3c2658a310d624f0441a852b10e621c44378a21242a20443ac84d730122812265c6d32ff90fae1f58785143d0fae51285d70c561a942c785830da6229c451978514461bfc941874d0996149c298852b0a5e288426b949d2dbe28a42f5840f0d66191466d85ad1882209c414882b060e206c41e876b1412165c336866f07d6033411892de8f0b2894b48883d10221fa445a8a2109ae15b449d8a04899728942eb862b0b1e1b4c2658a1f08ae192425e87852d2222d4bd68a1b0aba20e451086b307f61fcc26b8a29093a13c4976840f25d5132e3698a25141e1d3c2eb862b0d4a163c6188a210d6a47f44fd8857109e0fec2b6863d08be20843f7848d27c212e4265840f0cda4bac3228a2898631b4c5128a0f0e9e15842eb858f0da6197c382856d0c7a117c66a90a10c4e30c42f54a0f8bae18ac3529283145e283c2af97d914424a1c50f4f678e864a1a618d1890842078cb09493b8d6e282a40bc0cb0db61b5c49d91f48f0b192425e881685b3602c16c8a0a8e5f161c350472da5f2390233bc6770d02158c61841019c821cb4397880d272d002e11587850ee6026c004800b02013be60dd93e3037139e612283369c8321d439688752ff24e426eac30f02860df22f2c6c70bca48ea6e5c68906ed358620786f10a4e141a69fc60b0e71256609295429213050c2b18958847b08f4b5548178aee205c336490185ca59b247cc0e129ea102c26748f1989a0fe246dc6390e12189c8ad826f2d3a00b244bcfe720b51e2e31693af2e85166609a979c8313240447889111ac20624489856d0b31062646d88e111e200bc019803500622424322862d2b7a23e429b9293081a171c44b871510ca219c410878b0cda06242ba90788b33236c4708599122600cc01a95bd11f2135c29b92aa8b33242431e871f0e86246c8e38873242a166469f88f89ac3240473c855d1ac2375447c4d618aba390246dc8f111b623e46b08dcb0b3224226e5c55d103a42b46e58e798aca244a6e5c63d0e3e24243a197431235358647c8dcb1ac2244c720c63d0e3e24243a185991236523c40e4dcb806600d42b695bd1225236e47888db1b96244a6f2c7432505372e6e5855d1bab4b7494986e9255a15844744dcb8ada34fa46dc8db253623a246dc8f11b961c142af86bf006a08a431c88972526430c20685c71212191431687151a2a219446d882b1042117c32f85ad0cda189c20784b90962124403b80cf051643ea6e5c8f10abe134c35f891b0c9a4b9498085fb10ba1c5444bc3ad075e22bc86288969b7b01e40a945998c5616626b3d0b922d249ea13cc3d304f1358601980352b79351e1d3894a8b3300cc01a85c90b313506344837a9a7f00d4018840d1cf134ce35d970a9a2b158c38a91372419332e111822500da00ac21247f78d7e1044327845709a61fdc24e4015802a47c21acc01506b1332600a987e99870054c304833802a20ca435c01510d511be00a846e86c300541b04cb9802a590265ac0153089139e00a84e6995f0054b954ca9802a5bb25dcc0151771328e00a90ea993f0054b184523802a148a64dc01524d9324e00a9662992300548654c8f802a531a646c01522ed320e00a94c8990300548fc4c7f802a575a63bc0152bb5214600a885098e700548784149802a0522638c0152a0926e600a89b898df00549874c6d802a4a022f4c0150bd1319e00a913e98cb00549e54c63802a49aa1fbc01507ed318600a904e98bf00548ff484d802a213262bc01523c9314600a918c989f00548b94c4d802a464a623c01522c9074600a81d0988b005488b402d802a00b2037c01500dd30fe384870702ad212e32a884a84f3085461f427584f209d469f4a17ac12285c4274c418e0a5c7a61fd14522d2573a618d2910a8d30b634d86910d2e58f2272c4e509be10aa613c6610cb2087a611c015089e475a60ed27d033e065c75848fb8c6a23ea49ec30b12790af61e582bc98271a7cac84c0d80666052603c6a52915212e35d884a98031bfcbff41d9808207625f6c6a917d92fee384931e87e718641f94bf98d5659ca483c45f120d2fde35194a097e30f14a764217885a085a2dcc2430b7101862358060806f111401b4bef817a54e2356c3db0d59250626b894094a71c0487741f58df6294a0ecc1d903e92fb637d934e97d71864bb34be78c8a48da54bc6cf2949130632484c093f71a944fd48558d562152548c6ff2d71285e3539482942b1a9c9c449f78d4a285a4d6c0352ad125de14895f092bf257c4cb495d92ba3ef24afc97f074a25824aed06f032e37f24adc3af075a26f24acc3a72519255e3ac90bd061651fc2fe837492ab0e9cbd449538c76103486181fd09ee253e00a840d09ba464c8b98091092925363a58fbc929704dcc0145958d5216524a4c6cf2d69251e26b853709e5250e1c68152913b08ac95b889c9283012c02395e69277048c09086da926b4b7437492ce923b140c84249159db2126c76e490b832e06546ce49038ade3eaa47dc257074a60c438847e7877a0f041c3833a8eeb)) (q (ReplayFast.packedGroup 6 0x39460c98dd686c30d84c1f84ce9c0b37cc0c98ede9bdf05dc6f74dd3824204547024da58fc63692429d22710a6374a5cec5d11739391662087030e89361e4bf83c9133133ae122824b06752c1606180bd19d5294e7228e4d1ca2361c58246758d86294a339c6750bee19ca6c3ce450572361a47dc2e511f6284a903c55f10bd45be3078621092540963f491070be5381e1728a2c9b1738bc70381931b151f3e11b87cf022e45ba806c691307640946264e01823640326c0cd811c1e064c70047cf8f9e0bba901c0bf1b8147fe2f9983b00dd47e66e187eb067946c6382810d0e6a51920eec04903b90b3e16783de9b3700f46cd5173817e031467350f38dda1d3a1fad2f108460fd427b508f953a02ca843c9df05ca289a83dceeb032637fa814c1931dcd077663b802d03ba0cf2705c1931c15343e0c98d0ea01b047c0898ea89c1304540918e089fcb1634306869d2bee0cea7efc7052b4204327ebc9dd05ca28923e6c6a90abe5daa003c03506c61f343e8879f000e1d9a7e8c057040d3f3e43b874f0e961b1437b853f128e1c14ac14f7dab42042a6c2c2b3056e3612798c12b02193cb60d891969e371bdc29f853702193a561e1834505ae282a6fbc2d91461371e2228515025615026dfc7050e061d2a6dac7050e061d2c6704d998c42183c2778b02845f183430e8490845b010401e8db4845708b4117823904563f92117c22d1fae08bc806422d845a08ec11b8fde9aeb08bc11d8f569a7f3d7c1168f7c9a5f3dec1168f5c9a474d640164d218c6e59449674859946605e442c4d0d82d205b467a4a33a36228ca5f1ce951de6064c6d448f391e606740c8819b1b2923ce5e2818f031a3662005c2b5001522a60b0815f1a151f8e3cb8be3031a36723ccc98d12ca261c25e91728f2f3bf45f18dc48edf25ac0e28a6c83ef348c67a8d0d1a4e34840898349045a0c943cc41b78172348c69788b91a4a33d46868d2d0456044cab4407380e601c46d040f99b6e36cc6e38db50ede36fa00cc7430d8a1f8c00c812d0e861b1438180f90e72182c30a86590e421e5c0ea93bf00ca1bc427481b681f3073c2778019025a075406f87430d8a1bc4a2791ed260a44bcc218019025a07543a180d70d8a1bc4982844d258a47b489780dd01be02e400c944f0e8607dc07c401991521d0c36286f5003213bc3a186c50fc522a63a186c52872073a00cc7430d8a006439e47e39a7e1c7a00cc1cf0e861b1437a812f259647b40d681ab260a578c89592510172035c9fc8e8d307a586c3f180191af91f8e4548d4e8033059c78d8f311e5a3a6c11b811707d200623cbc7970b3d03e63a190f30c6e1b1407c859d0de654f419a924a81f31b143a192dd039e57648a9942301f213bc37a40f9839e062ca1e86ef01be03e23cbc12d0b4e0cd4a8141f7ac36062c2ce81f7204635cc7e78e83210637cc0178231023e10c43cb41f7a05e3f54118803303ed1e5e3b287732b0907de21d961b03163a3408f87650ee637f4ac28d7c81f3586c2c7908f2052421c6ba8df7085e00bcac287730ee21e5c3f188f320f616747e8823104ee1d540fb80f91d0920162958805241947d6201802ca3e70abc1ef432d842a104419651f18c6a095437d84570cae47c4304880b10ca49a433d936ea3e31a1433c94aca3df08545fb51e58bd6111c8979648a3bf1a8cbec51db9f7205ac71c51d789a64ae490651d1874a095c31a96d106e92fee1ac8bfaa39b2ba44128abaa387313c8ad4413825a037c2095193a1d242b418783c9290d463632e937c8f934d948c847a189ae14d427a432d8132195c8e1832d0f92181c3d04015808a00528bfc1df0409000601f9445013a00043aa50df88a2133a7c6c65d2cd52f8e0c78be29b4b369477681931d253c9e33190de9ce73e34739815f1e4d370e0f282209b5703f46e1818d032636aa839d27120e6109a8bbc15f1d1945ce6e08f5b056a3da28b7c11d0242380a4c2c143130945ae7748347209545a60b2815f1d0d45962b492a2a2bf573427a513f8aea3ce289ec5751d0544de069806ea22f38e471081611a152b4ea048ad2a1e360740ad49a3a1e2268c4c150f1826e04e45794d77a1e235dc683816b1a3943c68788f3d03023872878c16702de3a1a877d4cb038206ec068806ea1d7204c2bc50e786121af49b950bfa17e5fe2872c049048601ba86fc0ad2575435e36386f4a19704a4bbd50c9a1ca5fe2858c1e10415355ea0486a115a74bec0ad427584ea2b4a51ac64b0c92191451a4d2b82fe05e471a495792ae34ac7c0817f1c59255e6ab817512ad3c4ea269096949f357473681731f0d0bee17d83cf149d056636481589ab33c4c79c866b1e892b4e7e582771ab1293e56983c715fd247e309860b123d0f361e68aff15a60f1452743cd879a28641e98aa6879b0f341e48a0ca10b050cba341a181fe068283cc1430e5941ce014802b0639413eab7957302b540de74c81931b59350685e91790286165c2a386071a813fbe18983b32b891c362fd867b0e1a1512732c39f0c6515462a881549aaf355c7324fe78ac64c0a7e9c315040d3f1e26f8c4088df198c86f446d88da11ba42fc57b10be1c527e2d3ab10153e96ae1983499ff1b1454e4cf780c60da266ac5c9271513f635a882910224e0c2d684fd0dad30c618d81470725283e328970c93f7) (q (ReplayFast.packedGroup 6 0x50241c197409a130a54a619240940f281c6848e8902e635e284ad689084600ac10e505b8c1a187c1544cb5a62232d400d8152996b06fc9888cb48897112c81d4c078372301c6d2899f1ba540eea49874ea0531c1403c82872536122439986610e6e5024b0781549f6f21dc382908f2a261ccc5ec8477285939a6734815f1e39294e71b8fb7205205d40be8a530cd639fa814d0111fc719ac8294fb79c6e36ec79f8183205138de71b8fb702ea05f47444fb7a0b605dc7374f3f9eca19ac7c14e379f1238dc0c18fb69d9318449a54d5b80de55cc91f830102b534d6305972e9a53356c6948d3519ea06147194d5b9ab605e40ba817d1a09356e6ad817702f633f269ac1831d9234d2694cd291d9238aa77fc3db037d387e09d874e9ba7374c70f8f3f02be3a2270fc17702ca387a6e9cdbb1dfe05ac7db411d9ba6047269ccfe31c6e34e40b38efe9da311142144dc185124c9a4d4c1c517392686a08848e92e33bdc0b38d30889725c414d828d052a1d3c16f92510c7e04ecb8e870508961cdc39a8627211e11dc86184f7203e26ac4d489a125da0fd497549a185be615492885272896301c6d28a951341301e3cb899f1f7526ae09591b088970b7cc2a92510f7a40ec225944b0376454c9f88ed111e642547dd49a98e6e1c140dc83dd0166099493a49a19b8226544d08b0d1356301c4d450959b8226323b5c12b0a8253a43b55073a73e506c2a0497185be4944920444b825615044b8844b17b21d0430c848ca0771c1403c929b02ae056c07688772c1e198454e903389122f62814d2191f55407e03c9564a0070a342444feb8c82124a7f1c85b1d1234260bb817b1a113f3663b83ba9f9719ac7874fc38e0a2ecc39b838306765c6caef95649c0f55fc0df4a079f6e34e40c08e36938b060469249c39b763edc0c08d3887d70fac51349c1879e48424dfce0713c91fde4e089c513861fdc4df4a038cc20b6a500cfc320060c9472749ff940e280c4ff87f714013f2646f84bd11ed0a7e14f95a48f9b29bc52e8a6d0f9a29aa3d1c6110f453eb63829073307d29f653e8fd7309e49cc335855f240a416a53ece5520164044902832314fa12f45464fa194ce12f45364f998c5a18ac5a54f9595c63c362e48ae09a93407c786816f1a913dd650f82e513ad3d6e808866b17693d5e17289cb13c248044e84f4f968a2c7c58787f7165923c6478802c9deb1ba4aca4e3f8dd2339a065c0cb1c4638a41908e2a9a0338fc6808e69064a3f2a72dc12b2afd38fe6808323064238fa5dec57320b12ed62ac8fcc975b18b4a4f8dda95372ed45de8bac950329f454d8a870fee2a026edc6ab306534067e48e5b064e40ca673c453237100d696784531d2100be0188035005e340207cd593280a376a066c0f919cd030e06180cc9b37010c6cd411d823a380c08b8e289da306e4479899e952b48a454a8b489d8b509cb274e518bda39426fdd0291bf5034e069911505ee02bc05a802501063ad621397ea9a5b3bd4696816f1f31030e06480c2819b030c06680c51a613ace22784f72ada23aa753c0252cfd394616f91cb0a8137066e090949bdf259417289609b4b1f8c6d292270cd640126e0c5732141362e257844508cd2f8e624986f13bd26c603f84b2935f39447b6499f933e26c42e889ae918310bc46049a5934a26a24dace2f1f520d360b58ef6868b0d1481d8ed106923faa1a2c34d1d8a0d1475a434d868e0d347f149b3868e0d347ab49a5936626c44d289af0abe529a0eccf951b823a9c7ba8ef71f063eb47a78fa11eb601d407583210b260fa40ec48f397c623ca4cfc5d7136926066c58fab1bde064c76e4971889e036c75984ce92db12f42b99059133e26041d0896c86bf0304262956106be25c2623c0f7188d487e2c5921ea453175c9225227a05236ba3d5c96112d6265c3d58964a11f033c03b908f27e1401679a818d1db9398673090049d5f3a843358eaea4333dac3358fb6a4075384a75912c9d2317cc2f582492dc9119e32f84b3095e119c2134d83807e360a429c0c910a52f163de8661257523ce5e288f31b42067c7484dbb9b7638ba74fc3451d3d3d367a68852a26f06340ca8f28a163563436687bd2161374e08d8dd2a16344bc2924e519ca23afa81fc7050e6a3e761bf86a09e9708c411b8f4a9e9b03349014eb3ab1a1502730c66b207d3896858820b1bb716343504dbb9c4e19ac71b4db39c9a19ac73041e78e0a1a848d781e69b07010c0208eb297c3547c12297212b2500f601f803c86bf36cc1908dba845b012411f806e81972f8419183251e9902ae0658e031c5238dc7118e25045a045c21e80ab0fa20d7a065c0c10196360a6cbcddb032a365a760cf6f1bb2064c7604d958aea409a60ecc1d1bd23e440c98ed4807b00f46ca4d75883a584a69fc07f036605725cecb9d167d322e7ce822d19161d8208ec11d0236044c7514c8b9aea34fa644cc8b19121a8288ac045226d33be05c8cef008a01ba6c9c6e90e9d2f8e4798be3032e06546c94fcf8e963da63a786c52a9d36de88a95eb07bd0d7e1a4835e960b43cc7e740c7848a092c19f40c3818e030c0658d48818f34940638f6881772c146db80bb1a4933be6779219018e030467352199a6202ec6e04cef8186032c05e8ceea42f313427b80f723e906667808dc903323ac26c0c7e31b01) (ReplayFast.packedGroup 6 0x13a4139870527aa2f8400b968523ee26ac320929b29a2456c11696f303ed1dee065879712d507de42c81f7146634340bf8e0e83b71d0c29f86df00e613bc1b094eb01561574382905b1d920a8c69a91f71356190494d942d22b61244af196f303b6080452983de83b7480c0f5885903b628ca1f8c17502f20e9c49d8ce519f20ad451741db83b60e9c55d8b53169628bc2e482151ebd076e5718ae903b62b821b0c6e9289501b6036944883e31dbc91e892f10ca20ac42240ab80e613bc01784e90aba09cc382839b0e3a0d84a61828f052e0a143a78d9321e61b4c29e86df0a7e4a6c07383c30e6e1dec18f83b106760c1c34e8317062a0fc47ef8d790c4e11c46278057008a33bc0dc80ab247a18b40f887e311091dee38283bb26f240fc5d983db06fe08a4186934324e20bc408e89ad189630140af8c2e81cf47dcaa794f3092d02ae08e8f4719161dec3ca80e7015638ba1b0c0730e3a13bc27487050c824a6c4e1874f1b2643cc29e86df0a7e26a48fb8a810b16163434e861d0452109c19d84910402578c00a83610172013c996957f2a9a047463c8bcb935a312c602817317a92a6e1148c0517fa04844d64a818e0a1b7c4d483b10c823f7cb8d86a11af21e8c18a8491285a0894af183df04a2294e00a81b89387270c03949c595362e7431691c90e29270e320871d09de13a4382874f1b260eec36f94eb04c60a9c07c94fb138640fc5d9804e938747dcaa79427092d07c6469837723aa21a438a891881cf03ec00780e703e23a724dacdbb023a2a740d9822519163eac3bd94571d5d26a6305861b0c2a5c6c153404f98fa013c5e5497b98ee25e662b83ba809f2fd402747cd9352267a334c58b0c3a3ad231dc63b2c9110f65378a6b14ba29dc3548908849b44ec5ec41df849a4452039c1df0e0a01cc32f897b10ee25e20fcc29505360eec12893790449077e039865f23ee1d0c29f86df0dda14f4374897b087a1c1443b809108be1904049918728c2189c129828d05160a1c13081df09d631340fc8057008a0d820efd293253621dc1e1870509ee1a8423f8307248e557419f8e3703be3c3c680866914ee29741d387cc930336ec4e182990cd634c40c08fa892e33c3c69c866b12e2216c740497192e236ea4bdc073087a49024bcc74f0c7e1c941468f5291332264440496d867e25ac0ef8d0092d3117cb1648459322263c4b2961f12e5112e681817b1cfd10f6a1a81cf025e3bd4a61865f0a7a1b7c8fb92512bc65bd40d680d708ce12ccab394030f4501ce22586e9252601ca1a2c34506bf0e7c1d68ae8868b2a041d38a5c85333dac4e28e2683f3024404995ae83bf3f2c71b40d386760a62039c0d308961b7c29e870510ee01cc94d81df03f2494406b829d9d923faa0efd427099e510c029864105463b24154849503be50442018209062e26e20fcc44b0dda034c29e853f10ee0d148d880731a521cdc36f870503f20ce419f8bdf051612220fcc0930c8202447db873710ee1c1414e828b20ca189c244806f08c213dc0fc84dd00590a76320873710ee1c14a0c848d22b650b4a0883df05131c1456981b8836f1dbc91e8d01075a19ac5004073868a01cc92881cf01ae069c6bb40738736112c29f8877068a46c439b86e90a7a0fd4b7480d30e861b7c376870500e60a84146829b1f6e400ca0a8bdf09ee0cec7e184d103723c3c6e9866b130226d421e876f247a0c2435586fb1bb6218c9b0899080e70d1439b887701a6112c3a1853f0dbe1bb429e86e90e0a2114144829d0c4e01ccb8d81fb09ba13ac24784cf00a6313a039c1eb10ee46c408e839b0e6e0fd4b74870507762ecc896906526f20c04115835f146a123c25c9427099e0054039876f247a25a45d64073817200bc6c181b71f2634b403993fd0ec125a63b7923d10b61aac6ed8d8110c65fb421e484588960d1429e80d30dda211419d8317062a2f7c4b484cf00a60bfc8fa49698f463faa422c7a3089621dc39b874322b60eea1a2c0d3089647dc4228d35283e112c29e91f701a6211469a94431f6e57a437483f52dd214fc376896906720c5c3f5810d037e32d41a24969889614f48fb80d3108a34d4a218fb72bd2198437486ed225a294a422c44b23ee211414d89692bc650ba4b4c84505364902422c44b23ee186494c861b0c16034c153941f089647dc305861b01a60a9c7db86610dd214f41fa96e90a7e1bb4422833b062e0c54086822517be503c0df847f068b23cc1a24845889647dc305861b01a60a9c7db86610dd214f41fa96e910ee1d0c29f86df0dda1c141dd884509ee1a8423f940f0636454408688f303760d167878dd3087a19ac1a24845889647dc305861b01a60a9c7db853f0d3e13741cc8079108a442221ec97b0b9225e21f8c23f1b850d7ea0883f118ae11947e64299ada60eea069d29b08961bb4a61853f10ee034c8d887370a7a0fd468494f30dbe1ba43828d291f6e036414882870532558c116862708ee2f7c27b81e9189a015c8a18d5b07ba3f240ecc33f1a021dbc0ec40d3889647dc330941d0c32186c30586e90a7a0fd4b7488771a12530c3a1853f0dda3a24bdf80d31a5203641489143045a089c6c1848d205223cc1ca89691c6e0cfc08e843d12da38d41af80cb1d5a00c4073951692db25b44c64969867e34041a289689d1321dc29f8fde9af3)))) (q (q (ReplayFast.packedGroup 6 0x2a7417e86e90a965604b7481d90dda1d0c06992930a7e1b4c38280c31a5213a4277802f092e47dcabf81b3023a08bc35081e712aa0c7c19f8315044e448c4da8d8301f6039a0f3c70505121a82066c04d03b2005c37686df0e86034c94d86e9252614fc3828527234a4cbc72d82fd03ce13a42778e2503d612e4a138015090211c412882231dfe033439b838f0c4e076e5e98be2819b4cbc17e895703f203343ca81da819b032c0668f6d056e27fa0fcc7ab1e9d07ae382849723ee0e3449786a083cf034c69441d9975e578cbe891f6836f13bca1740d38a7a1c141de83c112761f9c1c391f70c16186430a971b282213a424a94430919013637487430dbe1bb429e8017009a09d404594432aae507c069932f067e294c0f59601037207e44c6895f03b207dc91e89610c5a095c14087a91159034e13a941f002e555c02686e925261d0c29f86df0dda14f4382834509d211e424580d3036e079c1168f7c83cf06f411689aa836f005ca0f9557288606dca6f82fd0042198411681e6836f06e43828e2503f2257c0db81d99e7e3e22069c7050dbe005c3749293068a13a47128275091611e4277941f2aae14f4a21804d0e861bb48d2945301a60bf41ed934303f207642149689220e0e2c89241d985fa555ca2196e9044a07643cc876f247a256c7ad434584ea507c00b95570a7a510c02686e90e8614fc376870510ee0fd43fb81b9068a537cc3c82fd2c0201ec11f8661234a12240ec88c11b021f8c3cb817702ea3c7a460c95f131a2ef47c34345802e09d4aab941f0fee14f4a21804d06891fde43b87430dd226ac0de8b04868b1ba494986ed037207e44b681b92246082c5da8267140509d602686e925261bb400b8275067225540329251108909d637486ed0dbe1d0c02688c117aa4a6c949827509d2211438280170a4e4944af181cf298601941ee82510fee0d1482947f79c4a26a213ac6e90dda1d0c02688c117aa4a6c949853d07ea5ba442280170a4e4944af181cf298601941ee820d14fa352468082750fed2f568fb8bd509de125caf1884497ab2faca1780df1089230602680d304570f6c0e7884481a74afc8fb404d8dd24a4c3a186df0dda14f400b8705077a0f04069937907020dfc1ed873705fa0cec0e7934322460474b44822b1da22304a21955703f22ed4a2a822905e254a40268c0a976b0bf454dcdef1e1d2a06787866b1ba5230654098552516014c63084e924811f4643b83f528120d8a3bec20b1c4a008cab24363989e47d447841898d3a2b4a07dc8c103121d9c3e8877d06c639846d992df002203ea540c9a109d213bc1179318934321dc4d04a5386720c5c78d4a33986204324e1d4db1862348a4d4cfa1277638f4500866b0ab125567e9833e92770e0c1de439d8c3e0e72497cbd32a51039e0739052921b60dc4aa489585723f6a069c3bd01a6187cb6740d3877a0f0418998292d9e4c64a0880d30c2631bc2cf8fd091131c14a0496f307b6055242cc69d0d36311a423d52f0ede314a3bdc1691df510f663b8338864f280419383231f81109e1a4800a883b00fc6cd428b862a0cea143c7e31b563a5a128d2ed212a5ba20fccda50f2d07c675f818d1e2102ae14b922480e7216c70d81611a09005e0398017015501360af89ad185d005e0398017090614f437686df0a7e01340f880790c8211e4049856724a207e42c585890c2a08a43348a410846356c08e82f1044e26b46258c0502ea32820fcc705281207e40aa86610e6e197cabf960e83e3013400b809324a207c4116d51b286507c603980170e0a13bc374874329d601342b384790c821bb424181f107861cdca2a911b04a60a2c143833f087a34041af8f5a83e31c1403984e90dbe1a8400b84ef0dd21d0ca75804d0126494423c80910a7e1bb4241855d0f7a47dcaa78ed10cc2423c1fc81bd1efa23cc4428c77045a07c43bd422d852206f490181f10f3107e688d96f2836f0cfc3b78293036e2ed2026c7430dbe1bb403984e9002e1c1414d804d0ace503c350833b0c2a2ecc3a0404d80e6005c24186e90a7a1bb436f8743051a0a6c14a8705012649440fc873728aa162c2c4869d2a52109c19d804d07764de41ed830d0ede2a6c0af890c83f301cc00b84e909de1ba429e86ed0dbe14fc3a1809324a2159c23c809105360a541cd87bd23ee553c0698ed10c2a423c1fc8fdf037a23cc116806f18ee09440f281f8845b22544438889111618b468a401780e613a438280170b121b2c32c9107045a10743de8847071a1d3c38c94912de5211e20e801725da08b4a15884590b228cc68696f11c1d1076039822d0f1d0d864638e108507345c0b98e12845b01cc2748017220e4bb4374853f2d120794141822d047e0be410e42838506005c37496890cb216243828ec9054650b4a01429392fe0e9c4cb428380e613a400b91070dd25a24b7487430cb260ec97684ef0e0a16243209121224a124488d8265077631dc20e94270cdd07de4bf81c515bd076eb378d5f02e639ba073c17502f2340a00bc01700e602ae2b6874e802f01cc1b080ab09de1c1429e86ed0dbe14fc0ed94c3002e4cbc063833f067207ec18b9115108e0a4c78d929b01ce1cdc14196f308be11c462781b903ee22123cac1c52a6907de3cb8fc92009005e0ed94c30a7e1b7c376853d0da601cc27783610156) (ReplayFast.packedGroup 6 0x13cc288627090201ca42dc85b00e605940bd8cf292ab03248b949439266057c0bb8f409267476c78048c1a22e2304910492f8c823fac277849091f71a3ca2a9032918f190415448c1a22e057c456c1731a3d22667478fbf02be3d1244ad7cf17d52206335907090a7190413082a68fef182cb0e47d190a63d323d5c05706c519be3379403054d06de30c860b01be035c0db4795a0463fec8218edf0f2a37ca3ccc0bf00151e5605f8117001506de0db8b02891b0b248cd4345868a12323becd4f1afe19ac6b9476b80b201542a046139cae3a3c3358e82831f063c6f4434da12640b433590a4868b0d141a68e2e833306643098db103263a6a334c5890b0e615c6124345868a123231bc24925e9184e0c7818d1b3d0c361e083bd2b7e4c641898589061915fe72b866b1d1d01ce0398b78891b3ccc73f815f1f510d160bb81651c310c767d78e8302be3ce2186cc250fd217ba167cd59019a057c741427180de55cc2f7801f063a1cba133c8991102225480a41ebad9e0ef2066d10d1edd02064d084e909de08bc350401782ee05f40b28e14800f09c42b681eb039e09c427784e904ce120c04080070cbe005c6c990f30e9e1b7c8fb893b019a159c0ab40cd8e0a4de41c6932f05fa1a843978e25019a2f8a138c00703d60204138947502ad09c604080070cbe1c1443b827108be524c31e96fa84e307ac0e7800710ee197c13380810e0a1d3c8fb8383071e5054694426783d60204003801704e25e143a1815722e2430416f806d311e099c277871d0e32469499792cd043a58fc2578d8b271a111436595a884cf1d0c16f82670e6a0c32138c65f0e9e1b7c29e91f704ce13a4923807f04e203cc4a142718e0a1a84883866884cf197c382887728ea5024860923f02aa31444d8408183d6001c32f80170e0a09c43a182df00da0d14227854108be524c31e856d00aa04ac43b86272616125420684032bca12341dc8081307e5f9c3de82cf2d11020643b90fd0102099c63b9216891b0e14137826d242d0d1600b8007068a09c40f581cf0716005c003834507ea09c21c5c71d10890c3632f87410f7a0b165ec913b2a4109c6003865f002e09c417e91ad077a0b14227964f1b261d3c11f80c72d121b7c8fb82c91f590b1617e8f69058a0b246c58d932d110a668fb874e84e307ac0e7801704e20ef414c830d09062112186c01704e20ef400381eb039e0d1442242718532001c27484ef0cbe1d3c8fb853f0dbe43cc0f581cf002e1c148d6810f023a0c342418481099a0e2c00a84a9015e43f411380810d3a09c41e083968717117c32f8705307e012c5e38c610716189a186c345045e40fc422429983d6073c00b82992aae0c3400b829903d6073c003947510ee197c3828527235a123406a90fd08fa13dc2688a9b1e1e3f5c871984e853307ac00388770cbe073c00b870505321234266830d095b4c2ca0a429990ee001c32f874f23ee14f436f90f31b26005c38291ad091a60fc025829918da13dc350913b08fa0e2c88c429987820dfc14c448d9b2607ac00381cf002e0d144b84271a63208a41788bca849b117c8d441eb83d615b40f5824d000e197c13887051f9e1cd40d983db25361204c1f8bc72de50fc618382fd05023f5c939848d0f5e20542bf84ad07e20ddc275d1d312c512b65718aa314265ac44e8448da17a1d644b188fb13a10a06246828119f205e4727448d9eca34940bf8e26849b09c4003845f248e09340d9856d1f9d07ae0038271002e197c24681eb2481093632f84ad096606cc3de824d0e8112360d391f7286909c61388007002e07aa1b0cfd724e6157cc2741ebaaae0d14af180db03d50d16aab924685331c1419d97b324e109c61a2874f0532001c32f80170e0a0d84a49845f0ada18f443b876b1d66189c0dc81bb09d60e04168873504e10d861a2829906c21e3c4224361868a1dac1b043f588be18f42494361868a1d3c43b806d0532001c32f80170e0a06e40dd80a90e6a0f6c1fa8453289617d4ae4863707720d8427b900d0b4d0fd614c8345002e39444b84361837202b402284eb282231fc138c1b9008a02a442c86a104e2189a1a2c017000e1b7c14c97db0cbe0c04186c3bd10890a6609780070cbe241c0ea41ebab7243ec01081ea8513045c213428182e605d46a2427583625562128c6131265084e16e94ef126507e6232808881a738fcad3400781a6001c109801705be43ec01295812076005c16f90fb08ca0084adc955724a207ac3c782df24a201b48d4938d2dd201b49c680172686394460341eb9e6206e20f3c7eb1b860cea061c299018605ec0bb8cf883b7055c42241d986c2231c0b08cf881a7001ca1a80d301f715b492040d3800e1d3a061cd4b02e6394a026c60d0c3a1232003c6e925261d0c36f86ed002e013406980c32b7201940738017009a030cadc80b900a60194af880792b76555c29e94430dda1b7c3a180d325361ba494986d30e0a083407d8a9d03b2056c01380ed28121f4408e822909de54b4a97830d000e32620ecce5b1dfd03ee0aa94092a520336a97876e8187005c37686df0e86013406986e92526030ca1380cd01cf255419c40cd802e1ba437686df0a7e1d0c949929b009a034c0ec80cd0186509c00a8d2909de13a40ab8a9d05fa1c143be8e5b03b6079a061c0170dbe4a6c02680cd02ae)) (q (ReplayFast.packedGroup 6 0x162c2c4861d0c2a5fa23cad06720da405a3bdcfbb1eda19ac7d5454f81c623d217bc2f905ee01ba0b8d41f1aed005e2a7877b002e38cc0b18e1a802f005c0b88e0e8ef7153c4ab81750ef5153e2a78e2b002e39aa2a7c9571f0a057c78f450ba0223f8c82f4485890a142c77e816b1c69142e8b481771c39121679e8e8702be3ed2225c6bb0e52463c28542d1a806089418a8336858b21dc242847f21f613dc34b956284eb21dcbe494092cae5b74a0689a080e701cc42d82751a260604707427582de05ac67a40c38186281c3358981089605cc0bb8d6e821b0c9cb2f40a995020d1203bc62b0c5e277a01dc03b1f79013e06a92cc80773d0c0c68ee8802b114cb2485ea800f001c982803b002a55e49a18037036a60fa00ac00700760b1403b907300ee00ec0038015009e043413a80a909064c144af82ce8153001c01d80a9058b50c49a140a9815201dc839410da52a4d0c72d972c815300ec09580772aee001c982807712be00ec72d80a880ef00ec09580070e0a1b1494e810d0c2a519201dc015000e0b4403b848b08f226a4839801505a2001c03b848b08f226a436280d90606015c29f853d007506a622991fa80ef005416880d900ee001c98282c50352153c3ca8007260a257c03b82d117962f4c94992e117390b1616291ce8a9f001c3ca801505a2153cbe4930512be06a403b9293133e38da4d4d2950582572a2a7c1a9000e24ca168c1a900ee00542a78a031352120c003870513624fc4afe9523239e55e4168868f28a926c6003930512be26c2162c2c508fe2f62501c077002a001c98287051352280c8e7868f28c6120c6c54a03802a26a4241807727e2001c9828ed1140526a653e8007002a06a403b847f08e624cc4d490a30f9a0e0c5ec873c94fb153c0d48007260a512c5da4a539da2610a2a7c00723da0054362908f253a18549b881a900ee1c143ca848314a6153c4d88a7c8a9f01e4a048dbd02aa0e342a7946a94fb005403b87950906001c98291ed1da21b148478a0294a7001c8f680150d8a423c0d493051da201dc0cc8a03b086261a4d4c07902ae57040a94795800e4a7430a80150d8a06a403b8705126601e494d96548353005406b812f039601de00394310f2a06a48398076835304c43ca806d06dd01de03b8007260a1e544af804f002a1f340d488598906428a0d4c9a9019901de00a807710b2001c02781a9250623f61de83bb05360cea42cd29b281d06a6a1883db03523bfa03bc04f000e50c400a870503720114a89807710b2197c22f83272aad1f363e68a7d1c711f360bb8a528f2b001c0279431002a47b4a8981b9253a18549b883db0d8a1c1403c929b2d251cfe5de8794835355e4a8940a98c260d340b58d58809f507c00ac04f2686001c00a804f01524c144af94310256396c2a0844f20e6488c309815f1ab102a6ada81a90356491c39f81b71129013e00a80a9009e001c982895f25261f347de40a9802a4cec027c007286200548398bd5008a280c0039431002a4c144af8705115a113c47e80d5099e4a0c8e795790cbe117c05486930d220f6c0d980f7009e21141b1826107792f565018eff0372001c00a930512be0b7c94d854b2fce60fcc2a88ac97a737ec7dd4bcb891a4a548cd4a9b92ba267a4aac9550e791cae3958f8a915b2a6c06648a9915222b47104a03802a50d245fc8bf0775255639f869327291dd668881731c190fc60d992b28177255405d417982f205d46854283887210cc83a4281850605840af8cfa84573d0474581671af50056003929d0c32186c305930523da3b449b883c3253e1b1438285270a7e14f494d87f717962f541158317062647e400a81351a7e056c0ab956f034e1dd42ae84ef0922534425c82a906264a0c14092730c5a0fc23bac00723da4a749828ed10a7e1c1436287f7045600549b8831325362f2c0ab81a71a5100565ea869f0c32186c305877509de12441fc9855002a280a3bac6190c36182c24a8beb0eea100c501c05303f231da115c007253a1c1436287f7253618549b8822b04e30e345e9422b800e47b494e8bd50a7e0da4003853f0e0a1b1494e87f70d3e2f2c11591ed17aa14f430c861b0c164c143798a030bde13bc861827125ea53441544bd580ca2f52501c6190c1612545018bea845708ac9b84bcb8e0a1b14003929d0fee14f48f6930517960cbc19986f3218617bc9df8bd5a84e22525e9c70515a52f2e00393710e0a1b1494e87f706fe4a0c1dd47f78c2a50443fb41f183e23db247ac8f500dd2f1e1d183a713cd2ef676f8ffb0692410a500d8231f150c861908a00935731dc19e49a98c2605d44d489ab0cd6404a5dac34d019a05dc30947cd8f9a2de65bc8d7e975f35fc7df8b7982e63a3a582d8512df92a6e3be81730c2526c6066907b1d8219ac4d84a7d82fa39c2529c1831f15280e20693be8fef1a8427487f6882b12f4261841492e305cc6a7400b9ede37244b88eb100163d824ffc31900590cb61e8832c936b04eca0449b19c0a3eba4d5d05502ea3a0a4d4d06302ea3a3a4b8cf7f1d620d247b0496d9e6e36bc24d8f2e92bf114c2f982492b4d255e0c1801702d63bc24a1c66b20ed24ce4a189331d16059471041e383c608722bfc15f02ea3c92193c641051a189a0ecc1d924550b3e0668d59059e057c2bf4321864e39341908e3a809f) (q (ReplayFast.packedGroup 6 0x107c5f583ba819b001428b80a90a6e23040838dc7008e14e426b848309de114c2b68479061a0fe414d8093051a02443d58beb06c60c641dd40c3849e566204ed0c3271901c616c93c31bed00468bb8f42801f1f8c81b8796801301e461f940902aa054c1c3969e800b0334af1811b031602a4277809d0a6e0334241839b09f64a4c2b68005284e003c00486cf1b8e16fcafd861701861fda007c0cd073602a429b809d09de046c949856d000a281ca1385670902062c26b84830972157429384fb001e004428b810703622ef47de815b2e02008c11082d70cca577c5ee817318210046241800980120042007c89911522712002c18b090612e42ae852709f612649c7800f01762ebc4e280050a2a0022007c18b090612a403888a9035e00263ba8009001d046e05484ef09ae027429b80cd2526159c08d821917fa145c36780d3133e429a10cc0a9019a120c04e88c0842f145c67097a08237281c25482ee8023004475841139ab2059c3be40cd9406027629b878f01510236420800d0f0d01c60668a070932257a002c08d000a353c80e901b00e23762046cd7f211641fc0388dfe800b00bc1418239011a001408d8d0b1cf63644038c21700e21de404e4005ac361d9400287550ee61f5c04e82171bd9023673e81731ad9004645c803f1a7638e47df8f6f1f3e044c4208239018a4aa2007c9711cad00262418b790192045401f848308f600bc11c8a391a1639ec21c87630ec21d543d2876d0f3e1e040818009001e0044046954907fe09cc1728e430b92448c10c8e4a9473045401f884102e61e1cad18d6888ef117cbf5410d98563152061c1e5226502a606180a919bd034ebef8fbc8187043406980a90186580c23b8bb5147224ca5dac0ed275111de095851722de5e82069c537015204346e3812b089e011c06980db08fe510c03782ef197a092486142ef893213ec949938f152a0bba069c10d01865094069410dac06135ca3985370152030c0e7810d08ee2ed49c68cb50bd511de26b94730a6e02a4061810d08ee055c1c18cc9271a504c0328243254a26c2664c1cf176911de05480c308ed330e00a90e5231111ce9f28dfe821b02a406181cf089e11dc61f8b0508fe11cca21810d17b2129caaa4cbd8bd64e34a138cb58486462223bc1cf1265034e0e78072815321dc05485370186137c3a68555207e4caa054c0c30a6e02a45e584d70d9a073c3a78bfd0e3613dc039870501a651cc23b8659271a019453e40a997961b3426b80c3039e32d45fe80a8996b030c29b84d7039e1d343668bfd09ee11fc0394cb38d464f9a654c1ad198532866f08f8685a34d041684c8b847e45b23f1c1350fc5321637f96da920318bc4804c7d8c5a5e9a63cc11328ad0e7630a839c9897046c7044833b08220ca623c64b2d150fde1c683f6986f080cb03489d8082227201cc44f007103a601880e8985f1b3c65448518e122142615ccb3032230da5f1c3cf17c5301ec038fb4910322048344c0593822af25fecbbd02ad2fd62f4801f2c7d2fae0378c770fd129f6ab18a7c97c742fc1bb495f9f4e55447cf40c3818614dcb778be30186135c29b887712be135c0618bb528e6504a5f1c4d717c611fc27b4be38186135c29b8877160a257e3a68c41065e32f2150c1bf2ca603b401640c38542507c06142efa116554483f40c385de030c49942ef85de0d3629b874e85df0a8406185370e9a1b3426b871b0e0613dc43b82ef211e555c32f900285df21dc29b874d0d9a135c27b94112c6e507c0de873707b6400cab183b9080631da162c6170c4212da150cd770187030c16281a5036601fc1779603281e555c14682a105360cec3c985350a6e21dc861834d223212942f58bb4869b281c4af8bb4858b580c061928305de507c1a682ef018614dc29a853909ae51cc22f980f0bd62ed426b947308be603c2f584990316036c23f965f058a2f6413984a72c6e555403781b1044e2a548188dff16c641c21a6c2ef283e0d325b1c2b7013d0d3629a82ef2886135c03c940f0a6e14e40618be3008e03b428b851506c6056cc21826d061a0a6c04987ab16c60d325f1d40f037e2f561c188fc85df030c85180c31341027e05f809f01c71ddc17740c381c606940d9807f0a6e2f2c366954f153a1ef48478a070166233c0614bcb8a6e1d32503c0d530a926d638183b51369038e07181a70346135c29b84f721621d3244ac4af1856143a071d603140e21dc5e5920b095e21dc5e58bd50a6e135c27b80e3281e3914a0840e390ee2f2c5ea8537140e038c3a688950e812f862228424936b26d40ad4bd58a2e06fa503c8770a6e2f2c503958d0e992f2e29b874d0e9e1c1436687370e3635e2503d42709ae51ccaf2844f288614dc3a687bd152a281a5dec70926ed2e76384838719921a822d5ced91dce16ac75b400b9ede372405f800a928741fc4a1901a95030ad46a14a7d864e43ea501d097285240ba4d8d04b1bfa40bc8379001056e3a523cccee91d1a412c6fe906f205e400408983470f310b1643b847f058a13dc34b8326935326a41a647aba18643949c681e90f5526a630981810ef9268674681811af926060db890684673d2c7a482331ec5257e2fa85eb00ca090ca2d80b292af0a6c8828065040d23d66638c850cd6336a42dd3f12a46555c22f976c839b45648ae81cc8c3b) (ReplayFast.packedGroup 6 0x15c47b649718d2213c236ad04921421b5484c495f8f9a3ee40ba8e8a92b72c1c53283a715411b7636e86a092a3136427943ab93aa0eac5314949822e3aa2224c44908860fe2481c6a326e922e635d86bd158922a632397450a99227e1878ab08f4b2b7c5a18b3d13ba191c12b8d19156115ce2b987a49133191cba34895aeee2ab23fbd3bb074626f23bac77520b11e7e3cf909a8ef31de485147e796820eb4536419986ce06623f1c95b13ce0ea453b47e1978e27441d78ae88f4b1e947da47d794260e9c51747ab84c200b23d2d0910aea42623cfd84b1f6615bc7d745738ae6240c7d845738ae215cc8464797a73e4af23c7cb41075e27723c1d17b29691e062df876d8aca1db23bccfbd0ae242723bacf870ae2415a3b6c56116691d9e35e8aac8ec7158c5c7471395de2bfc9818af28c7718ec59f470d96822b7c1d08a6c87ff0ffc57e46739b8a067c75646659e5239d40b38d628c772ac43028ade8c1f02c424b96f2884f37c481090411fee109c76e45f195ca050c59845bf9656158c5a045a396ae2adc1ad8a728a9f3d0c6be81671d19145604883628a231b6456e8aaf21ba2cca25bc5650ac22e521ffc3ff175505860b08e351a6e059c77e44a9a0423fdc1599066894b35c474081671e6911f623e84a505660adc67444a5950233b223ec47d02ce129415982b71b4512966d482b51e0911f66c28e47056a36220b0c47d1c3a0584683447d82e6057c68e4473a972225221cc74f3041107e5728605156d1006555835b14cd0ffe86e8ad087db0f3465843e5861e2b3a1a6c045009612ba186c74324650bbe1e48ab685b30f6cb8042c18aca4d4a13dc7150e1a1c4a13ac1bf070606e20d4c6fd0d724b548e3419986ca01ba026c3c9155500e68bd90d10e2500569808812801317f49714005800a00542c4822930b20fec0048537035200e40cc82750e3a013213ac13b05fa6164347869d23060ee4a8a833a833318543a79174807308a41fd874d2e7e31a465d4009802a001422794f300124a1c01c871d10ed00e6002844f29e600241a692868013001400a9859033217c411483fb0e96338c6348cbb0be2161c2c480090072012c63d8950802b0b0438182ef0d9a0b6400294c3002a18f413d8275304e01ca177c19905810b662b682c0859354c45a142c7883600b2162c6212de50b0600294c30a6e1d3c16097c9043308647de42c1800a530c29b874f002300447de42858f263e741dd42838b821f8213dc66107da50ba122c62d04f5086674681731af9085e85190970ae63ef2066c62d22c22ec200ac005089e53cc22f80150c7a0334ac6819997964a0a066c703019a020e16082cb0c4d00560cc8005089e53cc041958d0e96005422f80e10736085c02284a90956086401c81a92aaa1a34aea847d05dd085e44f844f29e656343a5845f09720b8c2938c1d042e14dc94d81a925262a6c4d28fbf0ce65fc491e40398d9214ec01c42198d9e4624a6e82c70605085e210865b096d0666002844f29e6020c00a845f033212a425580ad04310666af181be8107001422794f308be06643a5873501060bf49bc83bc8333578c002844f29e603846459189002a126427d8217033214dc0d4929301a64a6c4cf932d1dd63efc2398f44842f578c002844f29e603846459189002a117c10b82c9095212ac10cc2fd2aaa1a340554217800a14dc0d4929303725f2454a8bae836b3ed477281931bf1066616483e50956556cae940a98c5a57445d84015800a113ca7985110a2e145405487030d42519460985110e06145c350845f0a2a005431e856b2f5e0bf414283b7076a1294af18ad30379005600a80cd85fa0ed404183e08153001409580471846091428b851529ba31cc22794f3015256343a595e3019a14dc8619425152a2262066d5e3000a113ca7980a92b1a1d2c28a845f2f5e0bf414a8b05000a113ca79845f0a2a5ebc17e8295052e578c09580471846091428b94dd18e611ec2d18baf0a6e2a52054c515000a113ca79845f002a0bf404183e7000a113ca79845f0a2a005417e80830a2e14440da82c51f3a0f82041c705250e1cdc0554015859243b2002c0a9000a14dc3c740098d1e62343794005815200140048c250906578cc26400981520014277860d0b1214dc00a40058152135c29b8009025e0014a0f81d500ca233c9c686cf1b321a8402995e309de15b40db82510c72430c313971b12f1002e92e82b3056e3742004c0a90a6e1e3c29b8005015213bc00486cf0431002605480050a6e002c04184d7090613ec004818b177a13bc03c8567281e056cbe38c8901ca03b46018c21199a316c65f80c919a200fc08a84350f061e1c3cf87670802089c2c7938c810702a400580050a6e13bc04184531d2212d42f58ce70c761f9a041c0050a6e135c00586cf177a02a4277856d01060eec1de9325197902c630786210921002e29b80a90f1e02a4277853909ae001422988c10906033429b856d091608643678217061a0a6c04980912186330c05885f52826066408e82430022002a041c4ef0a72135c229856d04a2125c10c89490d9e0c3449786410a9e1884041846112f6020210cc5eb0c72005208dcc932aa9033600280a90a6e230424180cd09de14e426b84530ada122c00a86cf061a0a6c04980912186330c2fa80570d9e06ec0dc95552afa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc03687e72b324cba04ac7a503362cfc01b947d026a16fc1624037a536025401b42c5858a0bec5bf894d174d0bee35886a3274242d442e9167215a5d245c542c597022eac5c793a109a64c3204ac19b167e0ffc17d86a3074e1c4a01bc19b253600dc3a285bf214500de01b819b0e8a0254120c4830431025601b819b2536025422f874505be01b48d582c50606260c50183bd0776114c86285f4812b1d1416f806d0482615410c8983002201e404a9279013a280a5d4cfd716790e2e1c58072970f2b7c1d189dc96c7200c59e8b1d144a3f5c4ee8a6d1672458c12a96d724c5294e1da93b0949f15745d849b190de1d7c3ac89b093d702b44f548038c8e200a525cddb23662a0a519cb41074e2b7a4f5c66305ee4dfa1fac56d07e926c691a8b868bd310342f4494d8d76191cba3872918062e320f4d1d510d22ec20cdcc7303d2066c01b894d01f65f24a4941e9806e07a401b819b0e960864be489ea93030eec1de831503f60cea0a4c69b0d1e05224afce291a4e059c77748f5a4821c74429c853149d066e47a819b006e25362b6848491eb066c3d2c03703d31d2c7a191771299066e3d292830f4a066c3c7906103361e9429f8037077a23d427489811609066e3d2803713d626c4131814b0f4a14f429f803707060e1cb2988f50d2213a46268b05053607a40498c45033523d61c19653028e2e7437395ff11e91f363e6895f20b926c64d887a5006e27ae83089b59d1a05d44a649b187761e9429e8037136a2c1403c929b136126d63d2803704320eec29e80790ace26c6a07815b012623f400e81988f4b14fc3a587a5120a524c3a580370e3a49044c0d5572afe09d2482c3b529251e9636f81350f4a1d2c381803702765024482871d248201e494d89b4920b18fc09d87032e7a056cba080791a69214e6958d3702ea341a3cacf8b0afe39c2308d159297e1aec56245bd9056587a23fc47f203e13da2adce0703790b165be8611175109065be8ba9174e2e2cb9986bb236500de01b9434813f1a7c5e34037806e1bbc37694c32bc6027a0a4c69d0292156a01bd251130200dc0d694c3058a578ca0f925105be0f5c0d5818b0b7a40bc7748dfd20961e5414486e32002443c12094033086214cc2989ea8f2b1bcc50186c714a62dc22dec037058a0f6c2de874a858b530c63982c48b7b507c0d384678ada35da162c037034e0b140978ef507db507c2a742c5806e578c0d383c325360fb494182c487db1d2c1e6c56d02e10b165018ba715f62b3c5c5830f268900deaf18036856f359480c80c518550a2605f828880eb0adc15c8fdc806f4944068806700ea00dc3de8466806f494403a80a30c3a0b7c0328067025e0f3416289b10e1243bc1f686c7006d0b161e6925101a201d4af980a32e6a187416f80b900ca019ca0f94c30a9e30242de854b2ad65f9c32d82c5096516f60c594e70cb65f9caa38c5488973c446a681671ca90f3692880750c3a0b7c0328067283e04bc6df8fcf0dbe0f3448283eda8ce43ba1e6c07524a23f3cbc282df0dbe530c0978ef50146103cb9a80d100ca019c29385bd21de03f41e68b7d1752292c32a844a879b0f343ca407598e60fb403a89b1981223d6774904b20de0d1c55845b9846e2d8a04fca03167901d61f6925101a2019403394c3025e062c877809f30521c2466f902f1bfa412c8378f43046e01d4a3389b10b72280a04fd25105be0344a0f94c3025e23d48dd809f0e0628cc37193fb28cd28ceb268c8a813f0e6c1de902f1bfa412c8378f431afa09cc11b82b7013e2ff40b78b2b00722d0247acf4320c205b46be43eda4a20b7ca0f8dbf0e961b7c1f688f5120b524c1c3808091eb1d2c928806500ce04bc8778a330e3a05c21f6d25105be1b7c3a594c31b7e04bc77a8053283e0fb4482871d0e364a6ca208b3d11ea5024b234905a9261d2a1f6d25100ca04bc03390ef05be1b7c6df890507da519a482d25105be1b7c0688065298604bc16b890528cd184657d8b8b21b2292a2dec4af088a18742a595a92fce16f42598611058932c634986f2992719ac8454c8b94062ea45b88afb159e0f247554c898d221bca639c007167931561e68c2ba0323b546f4903d05123fca611cc5111e11fee2b187fa9843354472c81671e29304e7918d5f02ce39ba601c62d275d2ff65c7814315fd220644090188227044c309419ba5964394379418d833606347c74bf5989638047184beb888e55148724bcb989a13ca5e3cc6f073102261378088975f2a545a3981716ad2de60358063099d226e67e889b1a792c1e5938adb074229a2569d32f1d4e10f2550c58728112a6e89f8f0085e73c4c7de407580ea0674179419b831a066a070d39f0cc603822b8c5712055038603480e1060a50b49cf4a819b6a5152532ca6503224e1a532cf29032e36b20c6c18d226e3a62372c6e50d41298e7808dc9033a3e420c6c191031a3b4a51cd06f032a3ba24eace0b1b1d274e69b8d0f19e127166f38ed303263e3a4d2c40d0c722fd24cfc447095d260e3a290608baf175c8be497b92f60ebc1d389d292f727cc1d18afc8ff71aa498a476382861fea17dc3ff0ec6158c57990dd158d049617d8aff13060f54553400382320492000d44500021d543b9800327a512b606d84ac824b0494751497982420454763419b9dfa066c7564571a04e) (ReplayFast.packedGroup 6 0x2cd2284c6a31fcd13fe10185a086a321bc3ac8508861b21748d088630df6134c2b1968e858b134c0a1871307fd079627f8350839b19044a74037839a0b1401b86ad07b6079418694ab0f7a1a4cb75854d229e23248d685ed047e55fcbf097308a9b440c59f8b2b14da2ac4184854c861b079459f81cd058a00dc356830d0e3e5b8459586ff167a2c7459d8a6d09a616142e88a1715611c7e18681e5167e073416280370d5a15b4b8e8b2b0dfe2cf45868b1d167628944ee89ed08ae1614bc582550c5e44d22a6c6ff167a2c745588b3b144a29b42e884d30d4e13221f9d83b0d96162431e821b235d0c360e6803707b61ef20f2c1cd058a00dc35683db0e860c3436291ed2736478439d860b0e3e157459586ff167a2c3459d8a2513ba227c22b862f04aa5a84405403795be0fcc0f281cd058a5e14bed8b3f006e2cac59e8ab11676050cbac8a252dea1a442b693330f390fce58e8adf039a0b140f2929b1656153459f8b3d0286134c59d8b0d08ae0fca2a6c7430d8a576445843f38a9a4824bc541e5963a073416281e50d9600dc1f997db0f7a5bd459f83c30d96196459e8adf16562ac45128143104a096c3ed87d90faa524c2b69773076e2ea403b8c4687e7073416281e507e60f7445843f38f7a073210dc56d07e6119410d8bca91632b7c5958b0d156228940a184d308ae5c2441241e5af0a60ec36584d90ad242a488384e703ca0fca452c5fd255d227e58e920d16191f565588a6d0bf30c2445245f59b965a6a2a4c1430ac6151c2fd8548858b073416283db0d5a17d459f85f916fa2e9c5c586a30ac61f545d0889f15164c444f8936f10ba468490684fd16e1227e2c285630df6134c5678a152ec91e9e26988f724d117e62fa8b3f039a0b1435683db113e17e45d188b106264c444f9862f09fa1e9a465d74d2cb624023d3c6450b0a2e3437f8b7f16e6115cbc5882722f20db4b5687a691632cfc2e88585039a1ab45c686ff16fe134c5468a1715a117e644f85f5167e073416286ad07b617e427ec74f2af10d06b54834109f917e631686a3116217e453d48b197f22194431882b102222c451e85d12c11227e2fa81cd058a1f561ed9722859318e416445f9a6221e3c52445f5967a2d0416281cd07b617d43f393110f1d17d6162862d039a1b14a5586ad14910b165a0929b039a227c2fc83dd14662cfc162862d0d4626ac388886510c620ac40885f515de2bcc55384d30f7a2b8c2d796332d5117d617d8b3f2e4617d22a3c71110ba46840a185630a92151c30386890fa917d631686a30e22217487488651056218c51e85f511625d74bc445f9913e4a6c0e68a33167e1a8c2fc8afb143218b438888651056606c553974d15c517e659f86a311962df41628acf1716134c35a83c3061e158c2fc48cb967e1a8c316871110ca217441091a121d2232c5218689061e050c2b18a0d2d360f0c3de8acd14fe2fda458c62d0d4617d45bd88b116dd227e56f8a332536227c59e81cd0d8a5bd4525489fa53607345198b3d15820f0c2df862d113e1c5442e91a121d2232c521867b11fd2b0659e93711f9e292a541d65b0cd928f65628a3d158129fe15994c4947b5e2c56648cb9486158c0a18a7f0faa28f430388ca9487290c90e8ac694ff096c90e87d502862b1a53dca7f150622c453d4a898c820a7c2484a4b8c5a292658e8b2b1a2a2c324f6c64b0c8a29224d5c6fb0e022bf24bdc6930de907d636181f491ef2034b9341cd839a2d0a401c58503e91e9e5bf8b8d2cea2dca3b1c4db26650b26206963e839b2cf416487630f4e23dc1d99669100625ec5d4863d25124c8c3a6855d163a59a418986bb13560e5c1c994530c3660b41e1915910e61ecc59592e50bf607342e38ecb144a277455889b1ad622cea4d5c1352e8e2caa47bc3b3029e23dc5dc47a7963a1e9c59e495f88be2fea3d3c7a705921d8c4bd8037292615b41cd895f234e58ea4afc6bb175227745128ab116c618bc1e992930b8e07323d3c763292604d4164876312be191c35d87a70c7a1ca443791791656134c2a6845508ae2fec58647a7873604d44af897b17522cac4ee8a2516c65e4c317825521861e9cb5b497b859224143b1495f85921d8c4a6c14f2f0d1d8e58e8b3d0ec61e3c16486bb28fa191c59591b3168123562b186ab260522e60a794cb191d1d8e164876311aa4c4486283c307ae200c45c915710de1d6459c8b410b7e4c4a46ac76311721f9c5a08b2b167a1e963af88348ec751f41644723a43a2ac2164c2c915bd1c4e18586a70c231c04bdc45f596ea2e24bc58b6887ff050cb3a438b917e1c8a164cb4305920e2c58e8ab10ec62caa1c5c38b006e0f962b4895087172d0c1ff83c307162bec57788d515fa191c31686bb22ae21cc43788210eb22fe453083e517624c4c1cd897b15f24bfc992820304ca101c4d543e58ac64a6c579438b96822cf41ff83c3074e18b4308886f217a191c45c92f70cfa0ddc3ac8143006e17d41c5929b218a0f922fac86f0eb20e9c91a90bd13622b2c1e497988717191c52592ad07150ffe3a582c920dd0f96563976113d90e2e35586a915110c0e363948085030a044af42fb9f9e55e201bcc73006d0b1657b8b7d174e2bec5c586a3074e158c1f284d30f7a2e84b4696b283370e2c46040958d464b249d0403783365dfc04a839b0336)) (q (ReplayFast.packedGroup 6 0x2a8c31681f48ecf2b7459a88551445151e2b085468d671ac435188928c6714ac82b909d0e3a4262308c5650ac22a1a2a3c4d30616050c308427f8fee2972004c27f0e9a4a0c0044385b09e2cc2004c03700124a6c1c2879d0ecd0e165948547166d0026004827f2efd0026359929b001209fc01b8385128a0d7c3198b5915d22cd4bca85ec8d674a6c004864108be09fc01b84990e12098c5fd91190d660e1658d838516451ace35986bb0e5221c443a88110eb61db444a852b0af225143c28576928b29ac50a8a768f0b1db435d83d30d4e245c489878516a522565ae8a1516650f4e35d93530d562174a5a90ad300a288a13fc27f2536117c004803716462c6c534838513b20ea41e987670c7a2fec44a8ada8ecf2c8c4ec8a6907522c6c3238b270ece433a1e9c27f14d20024591929b163600dc1c289d90752158417e8a2105ca2b041e94931a1ce2ab21e9c74b0782404a1c2ca6908be19041c2976d17f62c9c56d8b070c5a25121c2ca69144229ec593890514aa2b6a1abc709070909fe1ab803700124a6c3ce863d08be2b2c56386bb0dfa09fc5988a731456134c32a872910e621c4415949314922adc5a788b324724b445a3427f8c8e5d0c43987a910420f4c4de89fd0c5e0b9433884b912625f3413f493181160fd21e9d74310de45e4438887310421ecc3d492150d7625a42b084d3109217eca498647073615b4524824d07a6289c4dd8cd514510f4e1e989cb12622aca1e9c6fd07a622cc525424da52652641264a4b93be5ac45a24a498c7a1c0c1c2c5890cb61b1cb5a838492d3276c51183a9126224044a7d2d116591e763a587e3078218cc59a8b590bda04d43ce81432d862ba23cec2fd24e6404a319c5650f16292a2f6c56111310d5e01b800925360d5c48297cd08be5db435d84c10bda29cc515863315c917b62b086bb09a61bf43239743210a21c452e856d292617b457088b3154517b620690c3053625a21abc641006e002435d929b08be1d2c3ce839b129e2cd453b8b59122e244c2b084d306be191cba1889926021c241318bfb25ca21cc438813502c6204c88c8a2f08b620ac3e39453072e15ec2bc8b53141a2aec2f68225060e1314261852d042a0d3c1ab840d25be3fd24a7c64108be0eb41d38a6b14e62974a5a97430e12098c5fd86a910e644644fe8a6f105629c4bcd8a588f3b00dc3a580090d764a6c52483bb195a32aca3084c10ac2134c980885d129e1e745744a498c821aec22f870904c62fec88c86b30e5221cc437882b0eb2253c5178b5315765e6c2f6494f8aca1e2c524894e89832b742608a2295ef0d7c52e83a714ed2bbe6be817f1d192b468178acda002412c6fe82891dd129561cf914092430eec401c80314ba29dc1d3906090070eec1af9060801300dc401800912410e163639119070a31bc350454793d22d6c317856114f20ea41e08b610e962ec43558a5510ba151c8d08aeb0b9e04d4b61492193d22cdc22f856114f20ea4490863d158a2b2e5fd8ac78772524a562c9e914f20ea449082fd176e2b062b6902a92430f043a590608bcf179c2054803806e0024bc289e914f20ea449083c116c226ac2b28aeb26c60c2c12b885d21d216641bd4009900600245758a7906160e7c5948703002600dc5608b370ac2050c2e7880f23aa5c94be24ac1af0a002640180088c2318442e749458d56151a004c03730f62d845758a79165215941858945166e050c2e790f5101a0dec4338008928b00dc5b08565077661ec3a5856720b9200e4828037128a2b04131870916c22ca459b84d30c8244645ad85d50c5a200c55e4ac18aca15845cd48a989a622a2546c9cb07a626ea3a3d5b720d505de3a3900882cb2a34560817702ca384a560cf171cb92a367778f7902d638a23a3cf6302ee39320bdc17b1cba3de40b98d5282f71d1c0bb817b19f52a2e6a896111ee123665428a6b16622abc59988d9165d232e2e888ca8bdb2d6455d8b4b16a6587c517423f87ae02b48a788c90bda08fcbf0855a950b29ac53fcaaf06b62cca53dca4314d129561e082fd176e404a521c5630d564d4c7f38a4294972cc4524ca491645200e5aa880314f127be35193a10e22158c31a89ee942b158c9819317142929262b193030d5629ca521c85d215a28f65569191144128ce55e86c314f222cc5a64a19a3d210aa50bc3af1a2928563558a7494232aec4598b4a941b28bc1e98aba93e71a8cbb449eda1c253da46ac3ad14d11e9e0ba8e8c8e27158c3898b1914f21e9c59447138e26299c46a8b089357053c6338c8292a71974b5e494fa6a62ec454242dd8cba0b7247fc3eb145523de1d189da91630b9451043eb87d628b244fc39b282e1fda13fc62f05ca095413f42c5873e0b1220fc41f16ad212e4a98b1e858b1ad4162479d94aa1e745b047d5ab2e12ba3dac39f17e11e76bca8b27145e212c59a473b8d2213d2398c6bb1cc91b5e35186d68e3f066437a46678252519a2d7c82b0b5b19142e885af0b5a083c2078a10861b0c2c18693528bab1aec35f8b548a1b119462644c19cca1cc45354279957609e45a944bbafaa1ed49d044a392262cd45a98b1707ff104432786bf0b0a134c22b83ff101620243fc882b0ffe128c24e84c12172141c286866709761754afc8c01190a1dcc12e809a8e27158c01c45a1aee22ab22a6cb1707fe) (q (ReplayFast.packedGroup 6 0x2c941d682790d5a0eec556836b0fed10fe0288b27001200dc47288e116121b4c59183ad0d561594324862d097a5f640548bad10be10fc11c81c9038e14ca184d6e9215e171c2fe97a680a3014400480370b4a09e4184835f15d20c2c5ac80370316192425e929b166a1534bca84a308ae168440787f51076475424e837b081e17f4a4b96e886131ab43b68b3504fa202c40491a10ff2204c1848b5d100a12f45ac43098d5a2cd422b84d30dfe2d6432484bd093a15dc20792430a024bcc5084051806e1694160885d23425f5c02881e483eb159c82c41e5a5362cc2028c0510776169401b82c110ca20841d685650c9218b425e8c7d10be02a417181c30b8e0eb482c850b0906214a028c5a5006e0b0442e91a12fae09e43568b310582218c42e91a12fae1ab447688e910ce1d6c3e3886510420eb435585650316001c324862d097a31f4bec90ff10be02a42e3843f0a5a2ccc0e482390d8a01443aa86f70fe21dc41aa81f503ca1b0c55741f590561fe42089145093a128422c955e83cb1ab4599843f0b8e2cbc2ef86591d96160c557820f03ea0c240f245a580122c5c1d686ab001200dc13c82c110ba46842d28ad92536152458545a58aca1ab458584d3109217ec30181f5155509e613c8a6904f229dc13c8009006e159453c8a670f064a6c53541ed80a21d843f8875303da17722d0c5611a8113f62b09728897717849798f8d25e2480c2d243d385ca02a213ec561241909e613c8009006e1b6413e8b09164e2c942b288d5097509f613c86d9001200dc13e8b1716ba49ec353852b10e2204440b8aba84fb1594355935310c6217440890ad24f62c542958817155509e6004803709fa09e413e929b0ed909f61af83bb07a61cc42d085d910e621bc415875926a62c5c5a9827d1acd17668e3927b16211686398835f16322d845aa935310ca20ac85c827da28a171c1078567112e3b4450c427989fa0d7c13c86d3001200dc2d085d90aca1db458b8b61122e244c57493070eae49ec5a5827d13cd16865948b2715b61aac2d045d980124a6c1e944fd806e13f4a3e876c89fb0024a3e83d387a613f458d8b2711aa1c4a27ec4fd162e5f7459a44fd8d564d4c981885d2b5a2c2a1e9c655166d09e600480370bb213f4398827906be184438993530bf20f4a3b3cb1908222d52398cb29164e2c84baf935284f3002401b85d928fa0f4c32a8a4304f119565e1871316c109e658b8279145d17662ae85650eda2c9c26c90d30c2113f627e83bb0bb118465b08a2f0e622ba22fcc85d215a43a42fc8a3115d646ec185982e8bb30d7c1f08071209913f627e85d88bf31aec93d87290caa287a2eccb29164e4ecc51e44fd801200dc3a584fd20de22e41e985d90a8f28345b044fd801200dc1e184fd07a6151c2ecc3ad0e25151e2698b171a662d8227ec4fd135641841d6891889fb1b1c2c4837f10c10f4e59b83d3166908fe5a78ae50b4628ac3da8ab6801300dc27e823f2f0a29ac2b08009006e13f411f87670a8d16be4de88cb14e5151e5348a750a5629cc003839d8ada426211fc00909fa1d9c32f87050b5e08fc2ae854707ba02b41ce87bd08be18f4483983f292629f489d84948a8f002401b876709fa16bc11f85610aba151c2ec86910d96431c3e245d9a9562b1a2a3c0090ece13f401b85af047e15842ec86110a8e1ef43b445d9af0a2cca2d7caad164a1adc1ad86a70bb228841ee87bd16422c8c2d796a88bb31a9c556835b0bb22b6c1ed87bd16424b6459145d986b60e7c90e83c517e21f642fc8b20847f00243b384fd06d600dc2ec86b50d4e224c46c823f07724eecb9e889506b640d246cc00909fa2364abc87bd112600dc3b385d90a561ad41b58a4914961f1437f84d31429292ebc284fc94930bf455b8a0b1396001c1d482e5201d2856353830906b6205c64b93da91b3224c00484fd07b62b1a449c0090ece13f42ec80370e0a04ec30885470f7a51843b4c6a70a561ad41b59785112a0c241ad8817109e1f1437f84d3192e1da23e2c8d91445151e00484fd0c221a9c01b852b0d6a1d9c1e183dd0a8e5e1444a830906b6205c449884f000e1f141a78945969e0854515454780120f7427e8611027618fc35386b50ece00dc0e888951126001c5728547166122565578aa30a8f0e7c2a348938a560dac1ad904683a360ec32f870508d2189c132826103a235d465145d995720c2444989e50752225457382570bb20dd41bd83c3026a050caa78b330d224faa44ac89316ae08fc17e89bf1581224e55c870502761844573839f0bb24874a308a2c90ab1c7479e45d98fba2034bc285d9166518461ed94ab0d265baa27ec03709fa184442a8a688c231574a3a861090ab002401b876709fa29d453b852b10aa1b2c53894a714e5215652c94ab2dea29744fe83a7243a474c9d045af8b5e215a3fbc35b0e9e40e227ec4fd06be0eec3b3874f20c113f6004876707b613f23b3c0090d8a5f6c01b94ab2dea1d9c53b8a5d14e629644fe879d8aca0e9c3c2c1e924391d9e004865f23ee0f0c36294ab2fb60eecb7a803706be1e743c282fd25361db43b3901124e61aac9a9885d234215244e88a1305ca2b923cecb2715b628842b288548f0b002436294ab2fb60d7c32f91f707860eecb7a80370e0a4a6c3b6876709a6329465386412de63c842f8814315d2) (ReplayFast.packedGroup 6 0x510211ac443099d027611a8009013a06ac0d386cd09ae0f342904235813a06ac13c409d850600243de94fb17fe5b9ca1186cd0e82027419481a3190208d4a1786cd0e821d0c38e8d3506110ca636687410c2a135c620874329f6508caaa90b11a4213dca02871d2bd20c264fe8a5914e216bc53a428380121ef43a78107aa7644bc46e409d820e0f6c0d5827917fe53ec00496e728461d0c39b86cd0e0a135caaa8521243e507c212910729261c7438d83b917be19bc1419401013909e600481b782b21d3a083c0090d9a1d0430d810704f206dc0d18235072a0b1638e8d76836f00243de8bff0d9a1d04b8281b724a1041e00486cd0e82185430c861b0c165b9c3828279284653ec184871d0772483c16281a3020e08d41539571296d0c2600496e729f6508c36687410c36182c18481a3046a0aa49dd825c86131b343a0860b29220b1636687410c2a1c1426b95550a42355c097844521dd09e613c974b001109e600486cd0e82186c3de8743174a09e429b82c503460e64893912f2a750b1628f92570a42111c436427980121b341dd835f02b2068c11a825d9e4239b40b38d5c846b035c84781d5024e070210dc0d90f225152107c4f308ea13d20fac06519ed07269df94ff03a905c667f874e827b014c60c40e3acf644aa04dc5690715014698090ea809b478cbe14009806e014402680e3164a3794004804d01362c6c594856116122c8c8bd84bd01c62c943248a6900a215b4848813d09e61344498413d8a7a578ca21924081c700dc0268b230012014404d86d316362c242b0977f000e038ca138b7906e2524c2b6813d07b61ef436a88cf21bd04f61cd88e715b60ee42d0883b2d22212a071c04d164600243698b09097a29a41b58aad06b6410204dc171009a0144592973d01c61d0c0288009006e5cf41cd804d16122c8c25e8a6903162ca48dd947d026a2b6c1dc90db04e628843ab8b210d72471c439886f10ea1fe441090bd0eb6026c09e81c90af905c6369804d1646014426c85692e7a038c3a6800709e5038e2b49165029e22fa026c037009a01440718171253629ac2b0845704fa202c40491a10ff21f1c40981f50e861b14aec89fd0cae29cc25e8007093a1bd4207841106aa29c432c91e10b8a0f0c1ed8a59041e2974361830f069d07d653a81f514e505c607180511bca05c20fac4bd21fd05c60fa929b01c600dc026805129260ed40b88b571666279432484bd08ae09f4317880b0ff2208424e97a7081e10442e396e916a105c6071805103ea4a6c01b804d001214ac35a86a702e2086c2b0827d100a475c40484bd081e204496b8b4e8437524c1da8b31165e001c1f9836b14fe0e1417e900683eb4a6c0718037009a01440c58703292615b41cd83b9027607d410d856108ae09f4405880f23421fe441091d5102608d432484bd21fe12745738b51081e0c2211acae5058a2d5a10dcb3311de2cc459788b5000e196459690c3081a37040fe850d09e107d60b8852b15ce24445ab83ff166505c620886bf02e215848eb417196662cc435392da81c700dc026817101c629e432981f509fa29aa0fac17101c629e4026803700a251f452e8569113e5cf41dc86bb14e620d41398873097a22bc8dd813d026a433486d81c7039227f411a875714e105c6bbf805081c707d40288ac7031600240288037009a07d494d80e30d76524c1cd927b10e621bc415917904fa23bc59884c102e22cbcbfb894f1acd05c62b6813b0c7e1c0c363918d0cba086cb7981710909038e5758b3712361c04185839f09a609f40a18809101e4754b928a3101c62d541ff8b5a81c712ec519409b8ca60c2c9f7837b0bfa181c12e87e50ce2127c11c80e3013504f62b4813c846b104432487f91056208424e84a1217245142fd85d3113a19c20fac04d006e0144381800928fa07d4329863d0ada5c7493d887310de1ea4415882122f209f44778b3113b625a425e862f06b20f5c13489f50ce25e9c17185c725262cb4bfb8b2f0cba5174627862683eb51f459b856104fa115c40587f90ada5c745ad8ac50c9212f41eb8269093a127c8488411012e3b1416e8b54827b149c4a8404d80a200dc004929b1616158409e804d162a14ac58980070ada0dac2009044827b01346f28050809b0024533803716321aec0268b0b0ac2134c09e8b150d4e14ac980884f08021b6a09ec009009a2c2c58c803700a2134c2b086bb0dfa299c58986472e864214972887115b211542b68aab2e3a22cc58791a916f22692026c0091632299c028947d15b20c2c2b4889f16265d0c43790bd237604d4026837680a301445348051027a29da0a0c4bd100904f6004813d00a2050453884110c9e07d453597d708ae202c3fc849d1f4229ca0fac05104f2002401b86ad077629741d390511da2139421584292156415c033806b089207540f6d0530aea3e1a0a0c037027a15940288279028229acbeb880b101a1fe44338457262629bc0f68a750d465da453941ed8bc229ccb748649097a5dd20a0c6ad077629741d381f4827b00245338051801201445848037164e238447285650d560eb421f8b252742218c42e88670f8220448d0875b08b22c6cbe09269027a0504268868909aa2ab440b835b2c12149c297853106560ca40af823509ea15ec1fd840d097e12f458f88a103d911660288b27087e)))) (q (q (ReplayFast.packedGroup 6 0x42c4858b03e65f9c00485470d1e1a742c686f306ca538c63d8b4f0cd21edc4bb833c822f1bb419c808d92ae0cea000c1f30a6e2eec0f9861d0b12162cbf3854704521a3c30a861f0d3a18349f88cdf0dda153452082f1022e00040098743000e1d045ea808d00ca089cc4095b9223a26b455b8c750692306a046c69d0672161c2c68209108d000664a811705e208a41fd8cb70b02161c2c48c531816331c64c8cc119b62fcc60f849b0476064c000808d0a0a266c4ce83430b2206a22a6cc532a16302a2a3c1f30dd2337a298cca90e81144e19a82a68a2303b46de450f98d261944ef450d80b2015c9f6412198b2303c0af817318725f245ed41178242310c08b8c14824304540908c168517500c145821c8a1714442b0863a8a0304e409b8adc814f1e1c05344fd932a2634295898889ef2aac25e8ab689e34eb463c44c187a20f2c55344bb98222f740b98c5a89471a6407997408323298c0cb81911b61122e6f78992887f34d41518ec92296082220bc97d0a5625d21adc96b132a0d6c4b944018b0e16242f5874d175e338a192c3251ee50d6654d8f3a864b0d247ac43218286262a14bc7950982128c71c41639e160c840b181751c21000e001897912923dda13cc005000d083662684a081d745fc8aa820c806b270c0a5802c8013002401a80eb04ee056441181052a0502760a3809d2a7509de1b580ea82cf355478c81671cbd075e192827681d703ac01a928281d709e407583c1052a002401a81d7020a44ac10c4279801200d407581d7020a44ac200827883af03ac0eb83c1052e00241dd83592846530c28f84d709ea257cbc841d786b203ac00484172846530c1eb96c329b64ad40a581d6882f2bdc0758359006a0024a1194c3252e496c4c144018f4e3ef21acc0eb006a0d641e0829504310d6601a800906b20b644da827886b32bdc13cc03509763e2a0ebc693087d040616b807081d70024075803524b103ae01a800901d60b6449040eb806a412c1ac83bb01d6053c08081a5034e0f04139839b006a062c13c8499205e41bc2dc8dfc81d700d48258359078209cc00483bb073604045ff94fb006a3d0c07588b9305209e420b854f0b46453cb8990a30906040e2f98a0281d713ec0c581ab035a0f5c7748ad1022e03ac10e94030206075c7ea87890f3651a47464359820253ec01a818b13062bdc3f183590346069c0d294db0f721e621acc98315ee1f8c08094fb006a062cb619453276208740d581ad15a1040601a800909ee0404b8082d91766200a080c4f7006a0d641cd879307760f041c4814f09e2453c82586d90802168c542850102010d664c184f70a16053c01a813520961f9c3b687e304c61b642008709006a168c54283590c8e453c3948aef214610d443988190916446441584fc8a172bdc4c145018f4a151a080c4f1150a105c36c810110e61d7c41585a3086a190488c84fd96ba2d4cba68aba89ef00d400844f184f2412a1b8ce631efd09e636c8279082e2a1401c8b5d2f3e0dc2272c483097d1356b9f8c9d088113062bf81691e0112fe395817982f234ec0bf8e3889773a340ba90608947058c71044a1881a13d223ac4b7174e158c5c54429a9de10a222ccecf1bc640e41448fe8889315d4b9d8f3a888b304461d815f18b5002e00590191fc20ae46ec442d89ae13da20bca850ac2110a1f4c3e9085a1fb420b4443967e462c53643299516599c1944325864a05d4b3c432986523dc20f6c1ed20ad04666258118869b26fc5ab42c7869a0b1c257443f8a3e012c632443594165df4516442984be0ee415344018d625fea1acca850db227b413c4035806a1d341ac894700110ffe779816b1c5900ce289850e806300c40198e2287e73ab47b68f7b1eba0a246e241199c022fd408c8e0286ab2fac2dd88ce86430c84776423f847e0d521e6c43b086a3e5a1dcd37f22620b5a001c1230005046e367811a8427125c109439595b22c543028aaa86ef17842cf4359806a62141ac437195762abc555803915790d66a49835886bf29b41cf8ade86b300d43a543559cd23e0a195ce9f1d450ca63f98e28864b384c0b18e28864305a47134309951a27a213fc26118c508fe11f816302ea386211fcef702d238ba04ec53709ae1b2428e814b10a100d604e8009047e0a1401a827f00121c1436694ab09ae197c43b84f71aae524c039900307710a1623490a92b1a42cc0d881b684ff15b404ec74f001208fc36694ab0776563401a84d7036e14dc0d884f5013a13ca138c4d72f1e5b7a11fc27f047e002426b8743006a1b3443b8c41050a0c242b5827086131b34b1b87050e824cac3058d57173a1c92142c00909ae13cc1b58165002e00142d1427f8ada08fa13cc401162909de78a8e5902be3dc211fc74f006a002436684d7036e14dc27981f3020e54ec3de81b1050a02762438844806b0024b7386cd013a563432f94ab034e06b40d5823f04ee1d0c31e8bff29f6508c26b97110a4217ccaf1941f096600d4392800514e500d638e84ef1d9200d413f8baf182509de004809d2b1a06ac0db423f80120274ac681a7035606b436694ab2dce09e45ff94fb28461d0c5d2865f0d9a1c1426b97110a4217ccaf1941f2be612cc13b8725000a08fa13bc71d09de3b2401a80f927760c8444d8c211c7a09dc2ac832513be164c7334283a9b6) (ReplayFast.packedGroup 6 0x201c5a141779dfa3c840ba8e1c827705dc09d817b8ada552a09dd29b02f6268c0ab81cf1dfa26340bd929b02ae268c1fb839b167e07dc595856d167a09e4bb98b390b061a9455886b72f5204ec3ed87d9163a485440884d714090fde5c38f2082f7440c0bbd29b10d6073c9418177234a110c1b5817b03ae18fcb129171247e0fdcb75831b005a01e4194417b85fa2ea48054177a50621ac1da871d039e2634221836b02ee46b49bc86cd232e377442d817a82ef0bf45d481768fe31fc428b934290d715b494d8157039e110c1b5816490c314dc003485f8c5a1a8c1d38711a6ae1c4214cc661236a0f6414c4851a4e640ba425c6e72b3113c6004831f09e113de27b8ab090930c7c0044847824e2efa420c5f52d2d1f7e48a8d9c8d1344f474246818aea411a2ffc25505ca311a2cbc64b0ba22a0cba640f9828603e472086810d1220342cb86070bfe1f7a418c1430ac2173a143c2870706377a40bd82b067520260b0932d10a5201629b97e29007361c400c3d5078e2baa3d8c651042a1ec23fbcedd20820d247fb47f3a17a37523f8c5d915ad1fb65bc810e8dab493c36a44f189e221023f2c04724c11f1696396ba8f83135c32747bf87b600243df80368c4f1b2431347bf8d9a326a3dac65f2df200da3afc3a70ebd175e35885d729e11c5e1d390f504ae1c5c1bd880d30251eae2af8be48f5361247c847a7834e59da3d2c74327351e6e3a1960a8f3358148c998388f2b1b242ee47938d8a1d0c39e47918d3e0ce23c4c6bb22c6134c8e041858c9220c20bec18502fa34da060c2650f550036060849b00191d5e3ab803a87a7192c1e9436f86de4cba3c3c2e514251e0e1cd87208ee304e44c2476b80fe57823b4c6c52f6d1d8626b96de8eaf4b34069475384a6164239cc6c90dea0cbc31344a38b0a096c3df40018002128a075c00101d500ce00080328437000410d46678002199a0e8c00103a11cc60008a8881c30004070472b80022a02372c0010dc91ca6000963c8dbb000436e44ad800212b2307c0010c1d1c4e00094ce8dfb0004b9c40838002020a36dc00117791b560009582864f000419340ab800202aa35fc00128cd1a9e0008888853f000414f46a18002370234ec0012de51a6e00091c28d2b0004b8d468f80023df233ac0011b6d19be0008fc68cd30004ba046558002236a135c00104d5194e00088c289130004244464f80023102326c001304d189e000969e8c3f00048c3461d8002577a30ac001235d184600096fe8c1b0004a304605800258aa301c001263117e600095628587000416145f580025022198c0010661177e00094e48bbb0004a5b45d9800251922e9c00128c503c600080f08b970004a2a45bb800251aa2dcc00127a116be000941487ef00041fb45a5800221822d1c0012491164e000915a8b230004313458d80021a822c5c3d71192453c988985e8b131b2438f4587874e2b9a2c0c0010e12496486581588aff08547f6457d962a232c50f456ba18a278a2acd743131109c63de958d04e1153667596428a8f101c1034531a6ce080c375833e8a1f0f54a5f41498d120522286c1971d8514162808321864225fa01ad4db006913564b083af132d11068cb8c1c882b4f3c9604401828617d21a1c0ff232e3ab21a0c6a32ed2218c40886fb0c8a17441a08bf685e34b9ca7b41dd83ba58a2150c9d51c6909de9948fb084b308e4a83422f874e2b92116c0010626533c997422991622762113c24303cd06761138a651dfa06746e2422794ca3e3a0f9c997075a25aa0c8c3c30321074e262841483930c4c43541a9854206f20a4c6bf100104ee1e3867482431a3447d40f98ac241e2009c56113f5000643b80130002143402580470d1e1a6c2c385892c6e1dac12c893f126e24e42e58cda8027048400994c303e5004e09080130686052434e813b03520cf40008277039d004e090801302761c740e4814901f208a41fd860d0b1a53ecafb84d483931c74b878483283e0bc2009c12100021a3c30a801319be550429881ce8293072409040138386000434786150b0e1624b8780d7090607242828739184a0bc40098b57169e149c0e9864d19c62e7ca3b81490b962e42090c22d2a1e089c220822d0d1e1854090871d0e721002090c50f00021a3c30a822f12761d043a481208883089c09d80010e9e0482116c2270a8e1104af8822c8a1f0004c3a81f2844f151ca87850f0a8e089c0d4844182760d0e2828cde844f143c1a1869d0a8e0ce4113952f00021104a8643438a8e143c66f80010686387c0d443438a8e1a7419e822d00f20d0a2a3ccdf0e3a1412287c001186510060008400845f08a41fd861f0d3a0f040f58ceb045e3f92113c61f0c1a0a9411483fb0b0e089a0d4c69d0b0e16340d4820a8a0b00043a744d580021a7419d84d4845f092c000868f0d361a7434a93cd2772318207cc0f9045d06a60d483388687000430f91c529fa4402178c0010b0e16242f58c2517ae2d5a0e4c5870b12072211dcbff0bdd08be30f860d054e08a41fd85870a1d089e61e8c4930e6277a07cc22907f61a3c34d86950b0e091c19a80f8835308a41fd860d0b1a091cafb41178012073a000c1170002578c0f94117822e08a41fd822e822f0004a0f81f2800321dc5dd848303e614dc5dd8001001207cc34e85870b1a153403c81170a9a)) (q (ReplayFast.packedGroup 6 0xbf4365863d07b61cd481787831ead0c0610882e90cbe0aec17a82af0c7a1c1422f85910d965ed4366800706021ed456f889516750c0615782fd202e0abc11482e50a5615fc4f042f585d25bd4bed82f507d615b4a4982792ee50bd617a82e90cbe0aec31e870508be1644483930b05ca553c1e1864b0c5e197c180865f05d218f4382845f0b22094c10897850ada524c1fa849504f25dcc25c83fb0ce2286c41d8ae10fe62cb217ac2e92dea197c18082bb0c7a1c1422f8591120e08444dd89d10ada524c1cd8279243a1f6c90a97732616277cb32849485770ba4bed89e505d25f6c17a96f5069a553c1e1865f06020aec31e870508be164412982110c5e2d445738a2d188e1f6c1d1921c85eb0aec17497db0d962d4215dc2e92f9a0ba4bed865f120e18f4382845f0b224c2c2d482110576002457382f507660bf4bda8a2d069a08547ec42bb8cbe241c174863d0e0a117c2c8930b05d25f6c2d4821105ea28b41a682ba85eb0ba431e845f2dce02b4876913b0ada1252108c2f52dea1b1455c865f05ea0f74b7a86cb156e0d3c38086af080a18bc1088ab4880b1c1432f82f52dce0f74b7a86cb0d8a2adc174860d069e1c0435780ad139a084403b983f227634821a7c2e905ea5bd436283dd0e0a10141a7860d08b910162028aa888bb2724202d63500110d3e55b862f069e1ab4551434f85ea2adc17496f50d961abc1ee865f00125b845528ae30dfe084217ac00905d218f42b6865f0e0a117c2c889072fb6552c98583f5092a12e41fd840d05e90bee61b83b729110bd655b8ab9141630d455942e98082224c5728ab716b20c3c1748a2b078a0bd45a386a90c6208bc38842f585ea4c14983874e85eb224c0208ae5156e0ba45158b59169e0bd48f6928716ae2c8c35182fb0b8e4a4c5d742fb861e1c04264975709a604d4bce8b3085eb010455b8b4f05d225144498ae514560f141878b5905f61d3c59e83111646126455b82f5081e19441e2825b307e025c0d982bf2f3a1ebc598917910610bd63608651078a096c18788970b62209c41690bd0eb21d743e5882523a20afc8a4834f017e08dc17a877727ad0c4632881b711ba03f4207889685d350c41ee8fce850b194444b427f88be1012130cc770b19074632082610b210536022804b307d01060e8865f00821b148f691f7153a0f0c1748abb145e096c0a68b4b00120c44142827f166a5e545a98dd52eae1f6c2e387b326ce5ac44f3431185d205345a581d10082001c55d8b270d8600243628a9d145e096c48c865f23ee0f0c22f89070bce066418186f716a6171cbab87b1026a5e54939855708ee4c9213fc42125e50536315858303a201043628a9d05d228bc12d864b157624645a0865f23ee0f0c38087050012053459a8dd50fb61f744158609101a587c22a883116a62c9c2ff971313ce0c5413f94d2829b0ba400480410d8a2a745178abb1232197c0e8979d0b4a04d40a6831518ee2094a6c87db0b7a2d4a174c65f008247dc1e186c5153a0744316831105d21aa422e8a0b04b61594484928f0b322aba22ec6a90c5a2a74449830f0f3a1f5c977813502865e7451144058c821642188c04123da1b1454e81d11562289401b8285074e16fc3c242e98c5a197c02091f707861b1454e81d111261c1422f8311061e1e7451382e90c721d4a188c65f0c5a47dc1e186c5153a1c145058ab304b60e9c4b1885d21d25d8c1bc830702861cbc26c8aae85d31f5cba9896285cf0e9cbd5896284ff19042c8826504fd010629781d105f61d3c1ee9305250e0b9c55d8a0b1572010455a42e78e9e4a1c003930505f60f741738a2f16ba2c9c5a982150ba214ac7ff974f213d0b9e3a7928705f60f741e181d10aca0c3c98282e716a2217c51442e785ce2c948f78a2085cf18b49828341145a238c10a8a7504aa0b9c5d797fc85cf4d9cba7900084ab0d3440341d1912616b40e8874f260a4a1c5748aa315ce0b9c571834115b507462d682fb07ba0f0c44986c51546284c0e889d104aa2b8494993070b8e1eb457142e791261594574425585ca09544498aa315d2197c3548be715c6159442141d1912616b417d83dd1426192c574862d0df62a8c46988cd11a21b141e1865f0e0a117c320859104a60994130840523020744b89961329b22b8456e8adb081e00b42c1855f09a61b0c072931317da21944318311188e18243ff82e705d2116c22e85070ea214b42948754880b117c4498a130c962ba43168aa315c610145708f950d52587c413882910361d6441e8a092ed219b41fd855d09725252202c65f0c821c1422f859104ca241c44988d30012179c99281990406101463b833a912f1b0410a946c8b5b224c56f452f8e9e4a1c01b42118b5a20a441e80ad04225314129980086db18e4b2442118b0a19142e885ad104e20a41b6883d08aa44e2020c5d10c9618b4351856517ee5da465994a700820acc108886305d214ac297893d102222f44ac96a8912b0c3c1e2825b0c965d642e8974d042a04d4a37882d01fa1d74b8381c087a70ebc1e9489387b60bea23bd13b08f611da386c39b27261c32444c00716ad017633d805c90ef3e6c6f581931dad200609b8be28a0314047798801180921ae1f18f80831f3e440c78f2a80c317e4030480785fa40ba39cc5370e711f669909189271e0c5497443f795be) (q (ReplayFast.packedGroup 6 0x5e1c1904501801224141f189c10bd21af48ac886f217a17fc00483e3039e0e6c1af973d038a055c28045ff839e5ea40fb8adf0f5215842f8d29b15b917a652c8aa3073e0c2e18588008b870a34a2845af851a16ba2dfcefd1c6a16f60b48f8683a302440e84183830632822d8c127057d0ffe7398e1707fd16b62fa8dbc88d709942358590812f025cbb645ab9526090a023c0471ef5166630d8737225116262b084bd23ba5f0a2c2c385100d160eb2b815481471084051457f8aea1dea2bec53702561a3a16dc63f2702216c16d40878e0e58bcabd929909b21634043801a82a346ec0a894d5003514ce12d85830c625fd2052c1230a65006e00d80a484c3006c13040c18036030201ac01b0069150600d85888a5b006c38f44138036104a106c01b0419148e00d8bca8a2b006c61144ff803617a2273c01b13d5027e00d809e8993006c56944a3803614520ccc01b03310bde00d82f6887b006c21e446d803623c21b1c01b06c5115600d869a882b006c32a41cd803607321f5c01b2b3d072600d81c88727006c236437d803632e21bac01b09cd0dbe00d8cae8657006c5dc43258036327a17dc01b0a450b8600d8c7e858f006c63b42bf8036554a156c01b0559095e00d8c7083a3006c4dc41b9803631ba0b8c01b18d9057600d91bc829b006c62f413d80362132066c01b18ad025e00d8c5080df006c627405980363132016c01b0059015e00d806e80ab1cac2d7857280a7014c4d9832480a70cac75240499b2a4082023c681208101167718eb10aea3b7a00ec01d02e2006c022801d05d228d400480470d5a0f6c9888b171622287c5558b0b0092275c2b191f7075e0b94066861b0b8e1724b678b0f028e052c6484047803a0ba458b8ad9143e2aac31682e71619011600e82e90f7a1b2c32c83c307b60f7402287e1162e2b6450f8aab06ea275c31685ff0fb501163de83dd07b6007417480090e9e13fc5868f99162e2b6450f82e71555007600487050e8600743de86cb0cb20f0c1ed83dd008a0aec31f82fb008d011632c86cb00122b6450f8aab061e096c022837d0fb6012c0bd89d6809718bc2ff40478036117c88c81d129b2030200fd4fb17fe17ca00ec743003a002400f8ad902f60aea00fc01f04222aaa00fc01b003e19142c287430012011c02483b705a2014c02580550b8e17ac20a9757256204d40a18c8d166501563a187010c8a4d9c5a48a950c565d5c251814308aa42a45994053876e23fc9b38203082a0cfa025c5d1061e191412d8215078a5d34bac920128de20b409a816901fa1d7415f8097037253ec5ff85f31c91012615d857d13ad011e18780092dce155c0bd82bb13ae2c2431783a304ae01141bd95090fba115440690a910622c2a022c13502865e1c585401f801205ec15d8b10803b006c00486ad07b65b841d983130f7e4c441c9912929b60facc1693f3000e2c4450f82fd13ae0b9400e8abf27ba2b0a00ec2e5042a3f7200dc01d0036239a00ec01d008a012c0a684af11bd00760a6804b008a610c487801b029a15fc02a804b0092011c02c8557097a007484085410dda1ba436f84110fee170c462401d829a012c0228047097a13243ef401b928204f40a6857f00aa014c025801d00360114023805700b2007c163983b308247fc170815b0372223c448888d111621f42e8814312da0572170c05500a6015c02c82c723fe6104c1d813d09f6011402382e11dfe05342bf8049003a006c0228047111e2634448888d02aa21e443d85d1042a3fe47af8eb91b9e3c2425e93e4858f1d3400fc14d0096007400d801f008a0dbc16387e5000a610c495436f827a0dbc02a805300ae016414b929b209d0dbe296805500ae0dba296c14d0afe012c00e801b003e011400482c73086221a0a6c57f110a053402a805303aa594a0a6c05500a6015c02c852d0b32133c0a6929b209e0e0c2d5874b09cb13943e645ab80a6015c02c852d00aa4a6c827838329251666296805500a65a52296c13d0a59161e0a18716864f11e4193457fa536062c02a8053003a006c022804702aa072c007452f9342428a296c045008e14b42974557806e2632297c00f110914b60238045037114a608a81231dc5005600a85768a0f42742cd908885c30f64170891f0c2905760238045009612bc443800f124a60ec49480550092007400d805906e60574c208923117603fc1a185ab1dba15d413b86e90a81132648e90808933097c15282ab0596086a121c6492225054e3608a0e814b03cc4ff815281474e3c229918904861b3c32d96b509ae5c44095806f093212bc05180a5152d126626b971102564e3c367865b2d6a114c8c48243099a01ba23bc6b70129117617e8bb7205d0d3e2c38b5c8577197c483845f0576084438282e92fb618f45ab859104a60fac1cd97850ada101457289e3167a2cc42f8930b061e15841bd84950fb61f741fd840d242a20345a385cf0d4a2c8cb5196e70d9a0d3c5d7440587d60ba41fac3b300110faea4982e886eb0c3c90e97bd06e90d3e2ee84d70fb10c0687881ba85eb15bc81542bb85d20bd4bed86cd0d96001c15d845f0ada25c43b1840d2d320faa15dc21105d20aec17a82af05fa1b3400386cb069e0c041e283f5129a1ed420289e116420b949ee4405919627644ed852b073b15841ce43f593a2232c571434f855e) (ReplayFast.packedGroup 6 0x409c2e384b90afd03be2f689950cbe4a74382839d09ae1e540db8761293a03bc4b987c5081e26442e386452d8117b60e7839d0da61d3c4c6867110ba17b44328821132e18b41799305097226442e897a48ce3265c351862d2536262c2b1870e8bdb249c4cc439d8ada0e7427ec1cf09090e7694d898b0bda26643388de5250617fc27e839c8ce34a6c0ab84d70d9a1b6ca4945eda536055c09a872729260e1cbbf87032536262c3ca89890bda263226ad19512e50a4e2b3895083e707cc301829282df4c4c26a81f3218a263a070c0e116f105ae0b7816b1a15184e309877d02fe41820e5c64f283e098c0e583970c9e082634f94ba83974a6c338864f01ae069c0e5812f04c655d445b932f00f2430410682088ce34c6c34f864f283e52ea337d14714062d5a156c2490559082699f820882fb06d40be8ca08c9f098c4634629837a06744c645f7a526103431c91a9092a1144a214555895a12521e4d4e10aa90c3e1e4830f0d7a1e622eec6bb09a64c0442e87150bee17ec97245238c824c242ee82650a45177632093090552024429145c5a60e033a051c4210146147a0a8d47d02a216922e0cee91cb6427227fc46309fe14fc95645958ada46a22c3c2fd10a115562e296210b8115264c58aaf01fe2c6a09dc04b02750bbe57282ef16b5151e0d281ce856b3fc480b82b51bcd12c609684b08a4b08a4591401d83160072290c3c91f49145e61f86fc89c71a9488540618c3a018226fc5630b0d07ce00481f287eb11848d1404b809600da0e9c70907e906be0d792a08087010c0e944cd874e152220ac06f082909ae38486be825304a413544b58a7a14fc02b44b1825e5fba22cd16b20dd10be084810f09c603bc32743fb858e17721e5d43d06710e4e3b8979715e90dc634686970a410c1638e9336801b10bc00642f180de5b320edc00903b5033e949840d060a1a5c27a84530d32185c38482f10ada18e4781845f0be612d4a9d853f0622015cb7b80cf0962565cb4e83bd06710c16178856d0c72103478192932186117c182806b00c60dc40ff85f3033214fc250820d0f220e4c32f859104de0ef21c9c371060a01ac03192930c72103478185f303320bc429f915f0ada1d2a1b8c30500c60bc42b382c9004643ec00490c10653073c0b043058c721034781929306225bdcaab83052d3a0b2401190fb119e54ec3ea4305881a18e49498f0306225bdcaab90c303fe0c144cf840d0c724a4c78183112dee015c047820d0dde0db2188c451099a015a182c639081a3c0c94996f72aae0c144cf82be860b103431c96f72aae4a4c4cf840d0c725bdcaab90c303fe0bc42b68f032526015cc3c808f041a01641b6953b0dd21b8c3f586bf0d2a180c3f0902f14021162178c639081a3c0c949845f092a46fc06d845130ee17cc29f84f8857b145c2ee42818056151a0f4c98d1316157c4cb416599d60c1202ec04b00ba04ec0b2974a83af135c29085250a6a10920b2d29b0096017426b8393055e2634366816503d2180c0e7836b0886075c194952300f246646ee41e9809607a20b2c04b25364cb402e84d707260abc3668705039e0f7c301838106d6110c14081650b961cdc1b841e9a3e60e4a02ed29b07260abc025898d00ba17fc7b382f116560c440ab81e917521e6c1c5870d0aba2c34a7b8adf101e47544a541e980323d9c157898d03d23bb48cd8da101322c320f4c98d03ee2c3433882bd0c5207a2188c04b072601742ff8f6700320bc459586ff055e4e6c5d482fd062230a47878b0d0aba2cf44ee8457230a53da188c7050f260e343ca42f18096137c4c6405d8096263426f8b41167a218426b8b2b0ac618b41c9804b131a01749438823161a171ca7b92550942202c1fd8b39242a165202ec5630c5a0bc456f8d47074e0f2c02e928e85e31c143ca830710c2135c3668603156229b41e886ab05e22c34a4e831116750e4e59e8393144a4f6456f44df82722caa1c9c393074e18b4385804b131a289426f8781121a2ac226fc04b131a5c541e183a706e61554337855d060e1c548e9933087270dcc1c98a2500962d042ff929e8727012c09d874f2d4a2932025cb3d2dce289400486cd00962b7c1bdc4d70c0507a61cd83a70e422d02025c00903d2012c1d1817b13b9012e00486cd0e0a1c8c3ed85dd0f665b9c55883c500961d0c3cd930513622772025cab1078a0c5418b86cd0e0a2cfc9008b3b0cb2012c61789dd04ca18fc1db8c370bf20aaa0f4cb4104b6002431683a703d20dec8ea88690f021c521bdc3a70e4507a6366883309be19bc1c98135060e483c1bd855d03d10bde17b825f0c82231c15280930402015a33cd2830ada103449a874c865b1c1498896770c3a1a9a0a4c32d01fe10440a446718796115c0a28d1b0d0a19e433f86872d0d00d661880348393467c0e443b3876659a2336c40301810826b128208830b1bfc22b81848cab1d2c22e40b3838206ec06880b287eb137418d858c845b0fd40b8870300124d7c9d383db045a1d32318c45f223e1642315c4bd0d7251c230ad4a326863ec2304c3b7001117fe3a1813a84f7157c13d45e98272158c2e740878ad2021a1cfc3512e850c861908abd120a0c841cf800907c6073c5758b43100604dc0e28ef30a034a6c0ab439f80122662190c905001214044bf897312d60f241cf8fa5026a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c0c4417b82f60edc08b417b822e4a6c0b481cf034e0a0c31f80350e42151ca7d8bff04be0ecc49694c30a620ce400096bb0cba49da0b4c0350c7e05ec0e78bff29f600241db960b02d213f410094c30a620ce418b83152d7649dc037918c840318fc01a817b17fe53ec0e78009076e05a427e825f2a961c0cbaa9381054a11e4a0f829f231a0ce410096ba89fb0d9cc4882bf270105a60bd81cf00120edc1ef84fd07c201c473a8f2902d2413227ec17b039e0ed452983d709f90f2e1e98efd090a38d40b48f870e3a00420ddc1bb079505ee008817b00120f4c2428e351dfa1c742de44ff80120f4c27f43df806a1d0c94f80350e861b143cd87a500120f7c39e44b38bb203da236c00908d900d694d850d29260edc1da8009039e0f4c0ab80352536524c1da83b70012055c1e981cf13463bf201ac009253612cc01a8a5f12de04dc77e446d87a6073c94d846c84ff197c13f451384362112286c17b253600240e79493076a055c2b690c3053601ca258c17b001212c227ed423039512c6258929b09fa055c349869f0db645c400d8079039e214a27ec17b07a613f40e785be89fb05ec1e984fd09ff073c7de44fd8e3a13f2258c7c1096108fe11f801689ab0f6c98d44b182f60024381879502f60f4c0e7874d1f790fee23083fa840349dc2f782012bd10bd617a871d20210bd617a902687cb0cbc4bd43d3810e1dba1e2c76716510d5e0438a5886471a4ca3c43218e260ce2095c12b0d7d0b2617e834d049b1d34817420b95b2287c1e28aaa827f5d2c3a4409b8ace13fa043c4b1010e026c59f831f001200540e78322810f0c7c0048015039e09340e280870ada0c84242846d21825c74164813f04163d42190c1c50012073c99e40878ad20c7c043869108c6154a043c009010d09361e9824d163a0c2e29b856d266d093618f8009002a2cac09c809b167a0c2c5a1864711522264bc985fb08ae157440e88390c7a0c84a498b0d13ba0d5c1268b3b19aa2ce21e9c09b25062cf4185856902a21b7ca1b430b96860c7c004801506be0c2c56f43a9a5c2005204dc09b063e0ea400487430ed1026e04d83a909620c7c59f80090a0a00540e7815707a5026e1d484b1063e026c004808707ca1b34444409b8e86026a1d4d29b09620ea46f28b568753212400a84b10e06135459f805d163a2cac2ff86c50f4a48cc09c86d50f2627745d482fd15620ea407f8ebd265a3a4a26ac849039e005425884d50a1a0714259c561096514360e780150e062c2c59981c51ece1b143a187a524661b5417e984f0a923a8226ac849039e005425884d5166607143a187a524660bf4c278f6c89ab212422b84bd00260052258c31f001212c21e4d0c32d3a0f22258d7810da612c409d419f8a5614920c9c1931d4636e40cf8f728963005425881c5039e12ce2b68fb4896307140e786d3063e158494d84b088db055c2828efc86471d3497041ef8e3a3e1c1918e34806b11b456e81ef13b600241da8035086612c61b58a851ef507be59681ef16662a1455786b713ee2cc2236c37306d62a140048433039e055c2828eee88b7002400a4435825a435c2584433802a071459544278ac604e495785ce817f1f8405f441b94723ef20f4cc812bc64f240f44105895e106c28c81050bbe146c0d18261057e0b84259861b24a51046292902e880f0c540fd8c8687f328dc528845708223f14a6043cb831a005219bc43500eb01d415a42a9803a2c4a0cbd0171bae065c7b641939b2e064c28642898c0a430422a422d928a2ada103c61b0c16144c154413182621bbcaca4191865e1632024c0792aae4a6c0aa827502b5011e0248f6c8007000c0238191204e37d47fe82891dc106463e883ca831f145c1c7805f8c3a15442c84035839e002402f8035274e069cba8405fab8e069c7f74035839e00d40d3822c806b073c004831329f61c0c89494db262206e401a8191040e1c4c19b4035839e0024894831326221894a6d80350372180ca7d87190e06017c20395f7031e1b742db801e87e715840a188551e850f4e0e28efc87970fcc2ba8426847f2114241823e873b1b0c34585ce867b0e8c2d040618cc60182159c4d300a10a0651897f9145509be650898c84db1c243ca424b909616320f4c0df079506461038c8680eb01d46e682b31bad063e14083f882ef1894137826d08d905be1258e78822b0ce419e824703325662077c2f3006d02fe1de9060814b06440c74043827205da00ac993014a149c94d898b10fe02fc4c680ef1312001c26989990c8e458c35d878910e221bc3ff9179236e15b494186790e9a1ba44c785610a8a014400a90a108b604542e485db008503be05280ef017f265c94d898b0ac602fc4c380a502de217485681e910c214dc2ac899883d3265c05289950e9e1acc4cc9287000d02fe05285272536263405f89890a6e26541ce899703d2477a1cec0a5017e2624077c005292502fe4c6929b1316029427d800713321584bee40a58bda0e744cb929b1316220c43f898d03d205bc432885d10ce1fe441091a1215a1d6c052898701de13544cc40a58c5a115c3248c7d097a090c906849f093a15dc2bd8239017e10cc052416fa53607a44cb862d02de1c52077c65f25360e740f4898d132e262c8d087fd01de26242e781cf0a0a0a6430f896512c20bf46f7890107a6) (ReplayFast.packedGroup 6 0x5bbc33740978062073c01b808d29f6000cbf081c3057609343a692a7012e46acb9b847901d9025e3a692a70aba000c94d82c901ca16140b48524811b00c40018bff039e317415d977f0062037ca1e863d29f62ffc64095e318ba006c0018703011a025c05193c92ce2147cbf181e90bde0cec27095dd0e3a167425688ea812f00c406f943d039e000c5ff8c5d0576578c25c94fb2fc2070c00d803701b203ec04b85610af620543ad8e41078601c4793830301ce0e6c2d08aa281f70364001929b01f617c447b961513b503ee06c86bd0062073c0018bff18ba0aec01b84b9038615842bd88130eb642b4720883505dd036601881cf00062ffc62e82bb006e12e40e18aeb25362cdc00185610af6205419e89e8811b00c406f943d2bc6006c95386f50df2120c36382270a9e000c95384830062037ca1e81cf17fe317415d94fb1902062cbf081a70a8e00f608082b68063023494d803d0e0600c42b692a701b203ec42086df0ae50366001803d2cbe03ea018d29b007a00c40ab408d811a5dfa065c74d04310236a4980cb292600f494d81570276023492040c780064a6c1c2834d0a4a05047ba403d807a036400d8003108a031c3e140d9807a0364065800305fa1c0c95380730e361d34330864c81b3000c01e82fd00361c0c6f280cb254e01cc38d80d90f6e19340b2965905961a4cb5d880507fe04ac86a921281971c74941403d807a40bc065871d1e1d032e01e816280b7000c029cae50746278a01ec03d15ca2cf494d8b310006278c1d1817a807b15b402d80cb253614140cd8053007a2b72029d2a70006066caab929b00b6141406580530e8600c4381814313a22bac317811d095a036c331865d2886437c56c8ae308163c34315411da536016c28280310006066caab80cb0286274417682eb11a223342b082af1f6a057c0e3811d0ee62fbc6c6411d8eca130c1a240cb80064a6c1c2814300cf1e1c4e8405b80b6019c2b680310ac23cf2033c19b00b6062c001955725360e144ed88ed11d22cac56e88f7055e0bac176803d0906032c38e8f011b62019c79c40cb9de23c746d38067838e12f4261934c807b000c94d88f713b6555c95380530e8600f2029d2a700a61d3202dc0032536019c02d88f708663c04778871d0909016e00a800300b627745d483a307ee17fc330929d0275016e0e2805a80cf4a6c56f8add03ee016e2b0856d1df5014e1ee81bc807b2cdcbbb8aae8063000c94d804b13ba2b7c59e8b2b16860e8c0a185211561006e00481cf07a63ef4004801b039e23d200dc009039e0f4c001929b0e06555c27f8189218245c4b2f80792be256e45da801b0fa205540338065007a03d4102803100a61d3432986dd0bea0474119956b1b8a3eac7dd877b1f46126c263405380060624adc8009253601e40aa84ff039e1c0c3a1813b00a6016c39985f480b71c0c02a872b091210b416f405380060624adc806500124a6c86084ff0e8653f42368205176a57c4aab81cf07a60e2413481e3071e032c19b805300b627e20f7c00f0029063e001870321f618f42fc41898012073c1e5408da536510400480030e06597c03c95b9281e5a5c2b9806501ea092ca39808c82f7050c1f98f2082d31ac4269852b00a103be2b0863281db069c2a740e580061d3422e403585fa1042001c90507be000c2588169006a2b6c09a8a21165256c4556403587be000c94d8169026a00d40728a23166e56c455740e5806a17c204bd29b155d00d6236954b0aba05a409a84d300060f7c038872d157a05a409a846d2a961574269872d0b9e203443a800307be0a0440791d502d204d41ef882515d5000e0b4803509624a6c381800301ca05ec1eb81a701da0edc66c81f5012e210437086e70c1a133c077409781ca05ec00180ed076e07d466c8169034e0f5c12f84b10c7e1c0c12b8097054e020c95e818f071611c4077409781ca05ec0768189076e05a494d83d72882069c001803509621c0c1238837199e063c077809701ea1b942069592812f03940bd800301da0edc0fa8cd902d24a6c1eb9441012e133a0c7c0ed02d24a6c072817b07ae51040d384b1006e000c01a87030e3a194c2b9809716f103b6072817b07ae000c0b480350c7e4a6c38187210dc21a7442080ec82f703940018169006a18fc94d870302ae4cb49cd971d0ca605540c7807901db0b2c9c040e582d24a6c07281cf02ae45c41da96eb003601e442940e58c12000c0b48035096218fc94d87030e421b8432980872d2e4e04c4886670601021e988800880070a940bd81692536021c00180ed00120eccb4b88528007021c004808702f6000cc0e82a502d24a6c1d9854b0879021e00182a502f605a4258929b02ae4c449a883d31ef63ab47c7834706ad000e31f8035054a1c84392817b04be05a436984b125361c0c24c80031e5a021c30e805f01ca17d426486c707a61fac7ae8f7b1a5e3ab47c382db069207bc3e98d2b0b720a444e94087896205a415280031e5a18fc01a872502f60abc3698273059634d416a8483010e00543e88ddd0f9e26ba001c63f006a0a9439287030e4205ec0b484b12536062c01b83d7036606c427e82cb1a6a0b4c42084830dbe000a27ec16925360f5c31f8035054a1c0c390869d00021a441908008854b0ed41db846c840300240ab4189876a0edc0b4929b0e06)) (q (ReplayFast.packedGroup 6 0x171c9498b38831f02143658b3b0d8a021459f83610d22063c59580d91562431c2ae83411679063e3628085167e0d840c786a3161a4b6c59e418f810a4a6c0c7417b810a1b342ab408586960214362820b213902161a1839d13960d8436286cd0a5605ec1d78565010a21748d0821125362b22108c52b02f6159413e85cf158604e41088416873b0d0c1b086c5073a14ac55c439d86860d2c04381cf267225ca1a5c6cd000e2adc1a1c34b06c20d0c29586cd010e0eda1a5c361068614ac1da83a30df61b14366856507721ab41ed8299041616144aa84d3026a170466e906f06960e721dcc52b076f073c00a81c50c290d0e1dc83b70aba0e8c1b086c513ca4edc42e91a106861ab42028b332fae2c521a1c3b907461b144f283af0c6a0ed41b086cd039e26541a181c5084e3ef4599873506f90ee61b086c50d9a1a4c1318087039e26541a181c51f7a1cd41cc43b787461b142b2820b21450ed6362820b076a0e8c35186c5236a09521dac3a30d461b143558a750d5243145a443b3841609521d1c6c504160a6419e8087039e087c7de408787b6021a1a1c1c506850d861b086cd16390d861b086cd0d8a2c943658b21155a1abc14c8a2116460e2e2e8862d2e9a165c10a882b17ee215c2b786d686c31b340b14035841600d21abd21310d50d3e35197692eb64c5207bc31701ed052610a86510291037606e943e869b1bdc07d86f0868f1e9c988422b8d5652d2046c08d04550d1614783b8867b089c40343378dea104c378430b89ba136c32080c10b2109be0f6826e83930c4c0e4430583d203940f641dd8046009c0ee413f82d2071c0eb88ab02c5000e001813e83e7000c0f943038006260a180c0030fcd0bd600186548083000c020429980060a62177c00330190bb6001834e85d7000c23a41b7800606da174c00315ed0b6e001895a85ab000c3b642d380062db2164c00313010b1600187808577000c3c742b780062a7a15ac0030fc50ac600184b6854f000c21c42a580060d82149c00311f907ae00181ea8523000c7cc428780064732134c0032da5095e0018bb2849b000cb30424b8006606a123c00325f908ce0019718844f000c939422180062e0a10fc0032479082e001874e83f3000c3a241f580062d2a0f4c0030779078e00189e683af000c55d41c7800628ba0cfc00316c9066e0018ba6831f000c5c6418980062e5a0c0c00316a505ee0018ad482d7000c574416980062c5a0b1c003164d057e0018b848287000c5b0414180062f0209dc00316b104760018b94821b000c1df410580060eea080c0170b5a34a207dc6ed052503e6001874a801b140c00640ef821a06740c580e78ba62112072c0030fc103660018b40814f000c5ae400d801a517c05340c780060f0205fc287180d025e0018b34811b05ac71081811a3d02169da8bb1139d01f62af976910ca20843fc862d097a52b415886851521016e00180be8063000c56d83a7164d006e00182e8803346ecb3b80192d7e006c012c0030e96161a00dc0030e120c4c3ca8019006e59dcb5f855d00361d2c32a82fd0b0a40bc29285dd296a0ebc35489d70b8a277a00dc0030e96195417e85852fba104200cc1cf00061d2c7de8f43086604e400a40038036440c00d87030062073c046807d0032069c0d680030d9a4a0c39b80c70c7a15b4a28849303f20fea001c0970e9a00c40e78019035601f404694fb00065f84b77802509ae4fd400f866e804b00c40e78019012e1d340d383ec803301f401894fb00065f8402d808500320564126401980b601f401881cf00064a6c00c82bb2dce5c0407380250a9602ca042c05b00fa023401894fb00065f840e7929b010a0aecb9b80a317522edc1c280d90382510410f8075142601c407c40d9806201c406c408580b601f401881cf0036000c042955701a20694a1e925127920ce42a7803101a24944182807c810b4a6c01881cf00b607042a5944100fa53ec00197e10e06039407380190d9217d40ad8085125a01c45d48bb7070a087415a80f91425039e02d807d0e9a1b343de81d681cb016c072815900f9039602d808d00625bbc22c84f7212d016e9418097006253ec5ff8127057e01f40e7808d0e06211c00d81050346000cbf081c325361d3409d96e70f7a088c072820b08960e1423e8a130b12016c0bd40e58062073ca7d8bff024e0afc0d18664812f0c2c03ec03129f62ffc03e812718120afc233407d80fa03940188097003253ec00197e100e203bc2a380e705ad03be03e8031039e000c0e0955708cd039e03e80e50062025c00c807129f6000cbf0929b0e06151ca2094ef044244cc363869c80fb00c40e781a7012e023400d800308ce563c06b941f004601f4a1e94bb0b2a1a7c40b886c81cb00c40e794fb00062ffc06c80e52b7615b43a340e5838216c433240d9839e000caab81a50cc9031e06b818e812f00c45ff942b29f6000cbf081cf003603643a6809700b62d5c06383dd153a2f143499557034a0b14c1240c78062073c01b94fb00065f8494d80c705ea0e140778524818f00c40e78037011a53ec00197e1211a067c8104097812e03643a68031039e00dc04694fb00065f8494d801d097a408407280c70ac20e12072c08d006253ec00197e1039e0f745e29557034a129206cc03117fe50ac04694fb00065f84bbf9305003e) (q (ReplayFast.packedGroup 6 0x33c32d807b252612e42b380cd005218e434b869d03d21e44209823e80f7430c0ff92930492103431c947309f21a5c26e805908a601bc8d4849501b601ec25a805719ce44645bc40cda18a103431c868d019a186c31281710aaa46a20b8c029218a1034949855d00a61abc2e3813b0e76149c371809516ad03363488693218607fc044840d2526033430c806f27be048422986e3204a50ac06540cd8d1a022420692930c7216442d9873b0dc6512a014d293081a00a406686e30e750336014930701124a4c86285c528760c4c38490c303fe103431c81d30c0601bc0bb83630b22033419a85f709d2573407c87370732052c05d40cda18607fc014930701124a4c86285c52876074c1b1840d02ee180c04d831302e20e4403c814b05e21e44209880880531c2404492930c7203342f180290b6e44842da860303721642014c0cd01124a6c5ab90c303fe431494985c7081a18e409d8195033600a401093df026210f20cdc13b0c72430c20692930b8e022486281ff16ae4a6c066819506261c24037817706c616441cb85b300f2180c17887910826214a0cac7090736082c0ca806f02ee164432c865d08ba16142848034832b074c9ef86af17b2149c2ae8094819b430c0ff9293049210342f98ce708a2111c9ef82f106c601e400f820b002102268619293049210340ca870901120c4c46b879504410226206953b032a135c20684f50e12135c86192930492103431c85350a72339c02b86cf03a6163418c80cd25ea0dbc20a94d10126196cbe8949b140e0e1c044419583924a4c206819b24aa149c15b8b570b8e04ec0ca8ab70aba11da0cdc40d2a76066c861929304921034110c7a10be5066e0cd90c3218a135c20686390d9e0ddc34a805304960c0a0cdd0c5081a18e4382819b06ee07e402d419ba18a066c34684d72526430c31c81c923ca339c28e41c9881a54ea0cdc70509f610342e280cf084207e42d48cc507d232fa0cac4d728e506460e780d280071ef4ac69701020e000a0afc45105e5037637886f5049e53d4a0d914301ba0bf43cb879f24ee4c9410184ed03220aaa0a0d1a70671047606088c681db3b3482681951f0d02be01080ae818702141ed823281030d2474c4051abc6014429b96ee80a30144a1a406d82ee44a2028c08100a201b43738237018603b491d813d110253eca1e941f2fa203445d292bb00e226a42748602810301b494d823701861b9c2f2813d01da0202028c06d0dce08dc06180ed253601442f2813d010350f4a0f97d101a25af4890892f00b61c248a6808106260722028c06d0a4e070c13781c30282057c110819b023a134c158805084df2c8c5ad8b3d166217542af82b280db08dc03680ed26e101b6036933481871bbc06140edadde1bb4a0f80ed039d08de17c943c84470a3c19d404d809a3752108c0f9212d064e2b2817d874e0c3a08cc6a30ac64c5205fc97b08a632c205dd29b23ee1984362954f2566190c30d87050bea1ef409a8107023212e48f3941d16f2509c05d847b081210342f780bf000e088c55b807504fa05f205fc10727324acc94d91a704221bdc0ab839107360da41d880be81771b14aa787bd020e47dc38285f50cc24acc08c91e7253618643058193092a02ec0f9c02f002902ee0ab86c509d202ea0c9c483288614f427c4119a53604649d4849682334a6c3058583253613b427781cf005e055c36d81f326a209ba017c18b22e2055c61f83b5010a553c11987bd23ee4de439e860b0c3217d40aa8079020e10ac017849109da02ee36d8852805f041c0c592b308f650745bc802f0176065c9cc811904ee0a8420e8877086e0edc37590df03264efc11b858f0b990ede5e98239135a3e8c0b98d6a876b03e40c5895d083601fc8cc43a3874607a213dc80f10d209ea1d1c603018d0e7604291ce870b47640e543618b46125a1a5c55f22f21d64be5926885f31bb49e241d18c824c240e8802c85ef01ac031853b0a81095e37a836704be14b417c809305ee091619a8a988457132c43783a10d06474c85d41c985ea0cf42c282fd205e2ea4292822b2f19038e4aa88b9006e002498896bf26be0e6c071902f05aa0bd419e85850bba1492053c3b3048a0054516834b15720f440e480a704ae52fc437875917f25b1453a425796be0726053834b010a0ecc1318709048a0b8c12b9677076217d40e4815500f2231a12bc34b048a29d41d68085002a2cfc0e2856506c209e410581cf04663ee41798257090623021b0c20b20c10d2e5168245014e2b9c316801506962cfa122ca2d014e09141d980870c5a2b9c55c82e7167d091600483b3048a5fcc862931107862ae436c80a716661fec5a4424595ce0bb45af8245014d0d2e2758d46868745e43ac827a86830c5c18a82c707de0d8a13ec3f9147d05f60be89a68423065c2b8898c817f2ea42458227070a157c05f418f84520a94113838526aa173a0becb77148e2dac0a48b9282f7003c1c1817c814b110405240858d9a02142ab818b010a1b3434981cf02f6063c2178111232e018c010939d015e18a20c7c6c502f6062c0e7820b083505ee1b08085156203fc3658b3b0316073c0bd85270d9a1cd41ec8a25042a063c2cd87571d76444476d418f8d223cb4a5d88c082f705ec3628085167e0d8436586af031e03645588b3b26921fbc42786d709c6) (ReplayFast.packedGroup 6 0x2ba01ac035002a000420286ad07b6012c00480810aca02143018089073606e489440898c5a192ca3d80a910ba12f48d08b0b1612173c09a809e806b005402583db0d5a101404280010012180c98884d102d2025c16a81e324d218bc2d5401b80364dc41ed91ed260a00540448035161a2cec5588149163900d6157801b26e202241ed801523da00d2044c01b26e20f6c2c0401b8186006c1ce8089055e005401ac001000e021439e8035039e00ec3f682f2806b465c1f881908037006c1b584432095006e04482af010a180c047839d00020ecc01a801b067a40bc31686a317523dd4a5784d90b09023e1898089055e0ec4b3b84d5232e0054047865f0c3d023e05b838501a5022616c81cf07520172040c3130f8100a60a2802880d704bc21a406180121dba02fc70504fd014e26e80f68073062c2784029a1ea0de42fe90f6803702141534001967a00040f281390276158c0c581cf003607141a1827b102a1e342bc81870a4e022c7da800103ca04e40c581cf0a863bf4404802e8037079409d803902760ebc1d6800103ca04e400d802916b629cc4f18085218a180c5a384d12db100b609c856326d5006e0008ab70d7a0f540f2813b0ac64d72000c015005a006c58981e50276000401cc55f167900060008015005a00e402981e5027647c44f14053adce28aa01cc001002a00b4b738a2b0002005401680390736014a02bd6f901861964083405383ca04ec59e8087156e2b9413d91d5243900e600d96e703ca04ec37d800307b600e4125865923022c4c22b8657167a2b945a3855f0a6500e6001803901fa0f0c382805304161e5446e8307081e2adc1428b4e80a75b9c8ba860b0c3608b4c0c90008073006cb7386cd02b206dcaaa824b199608b4800402d802a00240168001002a00e402988d7169e07e402b839b2cd208b4168900080af2d5c09d93a110ba42b48e38b5a80a700b420f403983ca150c175402d8002116c5ad84d70d92180c29b81e50276158c016822f169e00e4a4e8b12805b079409d8563005a2bec0be8ace805b079409d91c710de1d7c3ac97d30059000600a81e5027600dc2af805300362c8c589920d101a219cbe98001168d014e5ad803703ca04ec2af8b23296a17743548009168e0ebc2b5402d80022c02014c22f0275009e1e7822a800318e48619293081a0004014802703fa014c2b3802d09ba136c02c84e900de0304048849108a223e462e84cf01aa231c03095b302960e0c0f9402d8052022401380530ace430c0fe800125260924206863909ea015c98384b50dc650ec04983f500be24bc58194d101aa01840e9843f005a1b6cad940618402058202fc02721864a4c124840d09ea015c25a80930dc64c1c02980890262159c0fe80010c4201bc07885f503a61fac0048393156e059c0408f0680af4a4c20684f508a6022401380532186339ca15805f0b661b2c02b81f908f2086202fc029004e014c949840d09ea0224aca8b7908a650ac8618ce703fa017c49780570536024430b86590b6a16340fc836301e60a5a02fc62100de11e42fa816080af00a40139293011256545bc8001081a430c49787310b260a6c0474053a18607f40e69472804f4a4c000802900a6118c30c862121860924102802322fe103431c802709f2114c02b958f001243042424057840a123c62e8009218201ca013c0270b96002402f832880a7014c8619293049200041028027004600a4044840d0c7217dc2b380092182015c2f380612aae563c87d8063021607ba030c49118ba058202bc63906da233c2288bcc80a74a4c014808900025a74b1090c3049208140138637081a18e409d85a906ee014c5ab929b03f23384844907d07d2015c30c85b30bee163427480090a0e4304a58801080af1034949969d2c4242242d4907d07d21ad474690c3049245fc2e383c902421cec5ec8d7d0a4e15740bf80948053015c22f800121864a4c1248061019e196c01440618112015c94d845f0002430c94982490c7207f4030806b0be6196c30f82b704020334004839301360a7c23586a1041a50ac0ed409b8d2e1a640584061a18607f49498249081a18e4aca8311041a0244b7b405788be000404490c3252609242068639260e179c04d85c503fa015c29f873b094213e4106869709ba0994048863104fe0bc4075806100fe080411e814b025a1ca4086412d8a7e04b4375879707ce00bc005896680af015c18880932ded043629f81cf026503ae25384ab2b661452066c68d0d961a841814029827603ac38487050052043418140b1a20e16340fc8c3a811f0adc382830280a71b2c32c83c880530eac1d083a5138d000601490c500f6159c0668001016211e4aab80532b56033a029c029218a01ec029856701124a4c2e3813b011e05c45c58afb09be27c20b8c13b16ae1a8c4f7886310ba20448d091fd16ee1334578408f81124a4c983943b1b6a00a4066807b0ace000405890c325260924206817109ea0fd41988695096a023c21e41718bce431401490c303fe0164047819903d21e42058d0c303fe103431c860f05e202c418b84dd09650006949845100f6000462e8483005243140f48852800301ec241929308a212e42b390c5019a00a4044840d218618e42e280cf0cb605c427a942b026200041998695204a07e425d40018672000411f4171a18a)))) (q (q (ReplayFast.packedGroup 6 0x59dc0b7877f00fa0f5c1fe932e80fb0054069870902524cba03ac00307860c4c1f380a7029e1b6414885d7165a2acc08c81f480d3005425f85d301a5019e485867280c721841054061818a032469d405d81f24182016c06924bd009e082811705d23e1c0048015038a087c004801515be04dc1af8105039e0004316802707863e1c5e48060804f00240e78105002a2b7c09b802700ba0d7c00a8f21232e03b2014c3c71561009e0148009002a00b494d8af3004e2e3a016c01514c242dc547402980c60d7c0048015027219dc014805d0ac600b403081f7163a1aac186402d8012150c0ab8015027200b2031c009002a07142a1815702720ba4016c105039e3bc2014c5630012005409c8029005a018cb138819101a20fc43382c114ad018e0048015005200b409c835f14c21aac2b1867726d100a601482db0012005457f81c5020a073c1ab402985b6158c004801500c600a41e38a5a80c70b6c2b18009002a04e4355806321ea486c45287aa80c700240928009002a0b6c2b1802880870054021807500fa01cc17e83c301f20bd48178fd700ce004c17289cb0d7a52fc438886f0ffe1d642b2808113b24c5498989f30cf619f4843825500c6278436385e11ac24bca040c3130e12235c3ca89e107160eca033c2fd00ce40ba039c01507ae010c039407d80ea005403e83d702d501f6021802480eb010c1b9807381f2016a031d4bf10e21f1c439882b0d7a1f2410a81530cd60d4c28190c8808700541ee82fd0086089c02bc00301ca07a48084043802a015c94d862d07ba0bf400180410e0a016c430873701ca07a40258ca50aca2ec442e8043060a1dd4808848108e23dd4c27859104a60612021c00301ca016c025856517622194410862d07ba070c00e8043309e090a02bc0030416016a02ac0170b5e01ca01ac611142500be0178443038a062c0e7820b1f7900be004835a8037324c84140138006000451881c700260e7c5104013802600240e3931113760ebc00080031462191c17d8a0b14461af48678a248027000c00083c30026071c1a88280802728c4001c2992536000c0e3802f0026197c30f8003003600d4511401b805e006c0094035806a004c20281cf000604e40e289bb075e4edc13d885d0f1a46840c385e901162884404958c806b000c5124013800600d45128003144600043168003114e228c50f864908ae12f41a580130fea205441d8015093a127c2bb857b048631f402b8431017a048c12c8a171441010e31684bd240d00d600181c6805f02140a882c48037101400a4003855e00bc17e80032cee1e5c01a801b2846506c9cf820b00020154021801480ab00bc157801b0e120bf400194230e6e0154289801680ab0a540b04043acee4ec4134804304f2077cb5d404384d223cc18d8108806b0abc01782fd000659dc00d942328364e7c105800107b64ec4134879704f25aec0ef81bc800700bc1578035080a0f6ca11939f010a5efc001826a806b00bc157801b28464e7c17e820b000257bc01a873707060e3492f804300c601544c68ca102f60c040b7914280c70bf430f941c80ab15cc13680068087098c042870904361814320828929ae43041968aa127d100d600d80bb041500be0178035010e073a01ac02f006a1ab40e74035800200d415782270c5a2ea401781c305ca0a944ed8043080a275c25e804786964672021c1cf005f000401a82e500360abc0428709005e0f6c39b820b008e0154031822700ea010c09a838f08be164431c90870b4a0a944ed931310ba46843ca85cf13b1010e00a832b008501d600082e5055e2ea41ed801507065e745f489da80c7011c017801b0e6e187a02ac047006a00bc00d873706320c6c22a838d0d3e4fac1bf800107b6005417280438086276a023c001006a00bc1ed801500361cdc17282af008e0c4c18c838d06fe0c6c195805500c6089c4eb89bd24fe276a031c31b0632115202ac001006a006c39b82e508aa2772023c001006a00bc1ed801505ca0abc02380b700ea01544ee8b1d161a2ac413180ff01320e5c8cb8d9c80ab000403a8007005e0f6c1578035008e02dc00a801b0e6e1c24031826300aa193a03ac02f07b60abc01a8047016e005400d820b010a1c2403182630c9e0e5c03c86270bea0552023c01b0e6e0e0c1c084850e560582017c085008e00bc45c837d002a01d41c385a480c7000417282af17525ec44eb402f810a1d04aa78001006a0b9400d82af005e2ea411389db13ae18b403e867b0d564d6cbc6839b0b3100be0438001008e0b1400a807504f2592c3de82af00c608940ce802f04cd01d60778003232d019600082270c5a063a023c00100ca536c13c83190046011c15780850e12553c3a080151dfe423caf0804b06c215ca032c085008e01d43a0954f0002006c1578015303a583caf0806500960aa461384bd095101d60238eff0029011e157804700ea1ef411240758316021418c85a52c95011e03a82af010a062c0c6954f256500d601a818b039e020401a818b00360abc04281f1135e548c959804f2a9e0e0c1c6820b2022193c15a82bb2a6e011a040c0350316006c15780850e12073c0408737041615f4047805d008e02242b8408f83161ca2044c70908e202241c784810b21022624181d88103062c0cb80638102563405a8063085d0206087811100c6) (q (ReplayFast.packedGroup 6 0xa2c48380af0e7d00ee0148db50a7a396c00e872701f2005c01d8219007307a4a078038807700241c38147076209d42dd80490a9a02c201cc093012900ae0148037003a1c9c07c802b0d221b1c39d847b0942102417980f929f601ac2f7912b140500d625780a88057007439380f900560cdc120402b8052002400e872701f21bd41b3957f002e0cd41f286f10fd216942ae8037026a0e6c6da85a3006a00ac0d3854717fe5c3c0a68251205e2a6410980648057157409a839b1c7200ac758403583861a24022802b807222643c580968053002418f801d0e4e03e400b86c9000a1ce417b92590de20f9419a8365128e027426b92550f2a016ca5d94410a3a113423d815d0c4630446698c6b17ba09cc12b8a992a56333405c811f02e6508c7b0843b1819007600e80290056005c0028159036209c2015c02900061402014c017003a00a40158c3f24260e1c3ca402b8052005c00e80f9028618b400286c90736002439c82f724b21bc459b85c70ac62ec4432882116865e9c58c837b078607a403884e7015a511c20c4029802e007407c81430d920e6c01480090e722cdc2b18bb110ba4684874840106f62baa014c015039e4c745cc8f90803b00740a1801d0052087c00a8003026a005c1cd816b03ae058c1e381a12f5100a63628003002e09e409a8041009633fc0b581d702d2071c126828704b61f6c026882b1042025c09f834d0302171c2f082912f4d0076014802b002e000c13c862d073651ec4328821003a0f0c28086c5000618b41cd947b10ba43a48d08865104204d40208cff006a2aac9a38ad8806b18b4bd397c10b8e0d3456e8aaf05ce288a00ec6c50e0a000c2fa801703d209e401a93710006009c3628705003a1d04bd382430b8e0b8c37b834d1082081a01ac015039e465cbf28066805700a43168017073651ec42e90e92342159409a80f9157a2ca42e78b37005600d41c4814f013600540e78cd7148900d62b2862d073651ec42e91a11652173c59b8707157a43a443288210ff207a457582e7268e207c518921304a61804303803508d2198c055846e806b2c6425e97a7093a171c2078953078900ae09a839b07860e0c9a38aea8053005c01b8557005600a45a18037026a005c001827902ae2ac41cd8adf268e47544348a4f12a100a65a1800302ae13040148034805707a40018b42803300541778246802f4a6c02f8069002e2114243953b00ba0024023801901ca00ac02b803b052d0066001801880d3017c02e8009008e01a400180f900f61f342728487013a00dc03a8603064613d203ac4e905e501a603a805d008e039402f8069108201ec54e88610082012c2fa815b00fe152c060864100ee1a7432c80dd273e041c39b855a80f703e40bc4075808e017c034805d00121a4c348807480ef152c02380e500be01a402e800903a201ec07980f500eb0c8c3648321017a00da034c70501f2316c0ba8c1080bf017402f81a705060694004804729f601a498890c500ea03e438286c5153a508c03d4075a9f62ffc03582bf15dd01a600480e5000659a400980f9043a01d202fc05d0012062c023805f00864d7c072405f80ba002403494fb17fe00ac02f833906ce50f4c4882bf01be0344463802f0c46016419086e50c25017e01594fb17fe0c5c037805f07d6578c497405f80560c5c03786990c82015c5e7847b0682100c02f959b03a20b34bdd406980ba0024a7d806901ae35da034c4b5287a050202ec1cf0112000c007870901f212fc5da806880af52ec0488058808f015c023805d0006009c3628705253602244308a9d00ee508c03d825d01ae52eca1e879080f717d42a58841023901de02e800301120104025802703da12e423d941d047e4f7c2a581d0805700ac0ee4057808e0174362929b00ba1c140018057153a0104013807717fe508c62e829d283e148a03bc017108234a202bc1cf0201011e063805d0006009c05a804701f60cfc19c81e1011d011e02e8003004e02d4362808900962a7400e84bd05fa0174430807b00ae1dd403b82a5044e613c0e18046818f017400180270d8a159c4308089016a062c0258a9d003a010c17e827100ae089cc278bd1045102d60018769016a4dc203ec07d054103162f58a95214d030eb878292817b139417940bb8c76012c94d8088816f0af416f40b58316010a058c8ad000102be16b84bd00162c240b4839f147502a6576819f157e064c5b340a787ca163204fcd5902da1df204dd19727490266063816505ba079a04ac02703320a4a047c69f062e0c92045c223304902260ab800e8077001c07c400f801e02246168db5001e1fc40e7803a811336d400787f1039e135c01dd4bb02c1003e00a81cf001e00ea043c05f00de07ec3d1405f892219b42c8403b841600ea007c087004e073c0448705002a003c0dd805302b2000400380e703d2190402f820f0ce9017e38285d309b6030402f848d153207ec460806f0e6e0c2a044c3e30375021e00a81cf000603e401d408581f2610c7ba902e80cf019c4e2408195620f441ea8a2505321b62017cec92b6500b6016836b005e082c825407d830606d203ad00120de0ae46fe402d84160ec4016834700ea43e499740758762072c016c3b10002020481790c504c644a4b3b870900ea0f5c32780150ba6034c016807c81030ec418982632252) (ReplayFast.packedGroup 6 0x640389737072a12f41084019802e1d348374015800e00240c580170e9a000c01696bf0086508c0098255004a0bd41be902f05ca18b415283091205003e0038009002e000c0d2800f0e1200b41898015286a530c2398033000a59a404240158006005c007802d0e9a001c0048015006e235c00f96ef29f65f843374015800e003c0a78017005a000c0d281a70e9a5bbca7d97e10cde007c16a80110cba4532007c003002a2ffc0074015800e000c0d281a7034600240c580170e9a50d402894c3000a016ca7d941f24a210a420380b900e20874615400f802e02ec0038003034a068c3a68015001e610c28f85070069005600b80bb000e000c0d180090e9a0c0c176928500624f24c12400f800e000c0d1800f002a47ac9fb83ef09e900566da81a30a96109421193c92979003e00b80032dde005c0038003034a069c0d180090e9a003ca1181e923560d14170833a801f062c817866f06aa2b32003c1cf0007005c003802d00061d3400d8019001e00541c182bb20c1005600c80150036005c00380030e9a1c244ae85d3010239da00cc01700362cfc003800300321574004803711ae2ac406c8b43069e2cea00dc017000e000c3a6802d0e120064010818b0012006c021831309060074aab95b905e602dc0df4021802e001c001874d0751006e00b80070006032a008c0030e9a00b401282f50d660952003c0170416004400b80bb00460ea401180170176006c0d98027000e0bcc837802100e1001e013929b000d009e00d807f0046009c00b8019286202b40508029253636d42a59565058e09840158535000a0452015c2190da2555c23c96a6805306bc0118017017600641798ce1090611c44db8481099e11ec1618451205e01847de90a720fa422429482391359006e94d818b0046005c05d80270032152ca20802b007250c401484e9007601cc992825f0432120c03c872b1b6a5b1c130865d05962f842f586d1205e250cc2184fb2aa2006a01dc1bf0352396c03c8005097d00a601180390032005c05d802b05e633849ef84810cd2197401480c48073006400b80bb004600ac013805b264a00e498280c4800f008c01c870504f2001c3668841097d00e603883e120dd00ae277847b05e500a61b686390b4e167c673815e8043013c020876a8033008400b802b003202ec01b804b005a001415d83028033005c01d8029003200e400287cc8077018c3a64039800e0b7c3a695b9042e00b423f402b802e00ac0109337006d00ae105877880430084014cb050047005c1054021803230fc00a80170ba60084105895d105e034a010c7cd003230fc2e98015002e1d34001851100f900760c580432cf9006600b820b1265005e00e8029006e008c34886970042002418f8019002e03e40158039066a199c01d970f0a9d00ee460848709061edc167831d205e1bbc2628449079a0d640228f551f6638e401f823101d100e600c801d0012008c01080f9005613a4ae6402b8d3e00ac64495cd12660234156833a805724ccb87808c8053135c011c023003a002401486c90b1a188c3018021002e00ac07c8bff0746030c92c813d048900ae01180290d921634010801901f21112014c021005200ac07c8019118100ae01480230042006407c802b29864944af18113011a36642dd402b802e008407c802900460074004801900720cd41b3989103aa00ac06f81130dca188c54c403980460074004833b0df21bd43f486c70056080c11d402b803a062c00480430032005c07181e88053008c00e80090316006400b802b01ae5c3c014402b8046008400e8009003252ec015833b01f21b9c222858c80570074004818b0032005c14d87bb008606f2014c33b0536010c98581ea8047007400480170d261a64010801901f2029c0118933283e0232011c01d0012005c197802101f2496434c8693014e04ac379831303d20c5418b80190046230419384a30b6a3be47684023803a002400b832f004203e405f831303d20ccc34994fb283e0534af187a3125d008600b800304f200a401082090185008601c801d00522ffc0208c5d0006005c0f48279001200ac01180210076190403780468077000c0f486c50e0a1a5417f8a9d284500ae3628705001200ec26d802a807707a4362870500120984320803b008f13b4248403b83d2190430c84dd00b2021cc4882c8807300740148bff00823174a7d8003002e07a413c86c50e0a002400c86410b8600e42c8846108ca0b1c13080c300761e8cc48833a807707ec02c40398d8a1984a178093057e024429681270e6e02ca015c58d068213d2014c02b0006005c00e81e9009609e400c81bd007200a4146848305e61cdc39540398032007401581bd0006005c0f4804b04f21c143bc85730e6e0152015c01d00821b1484780298032058200ec00f0033005c1cd801d0e4e03e40148015039e4c7400c802b0aba2ec442e90ad0a1e4b84558402b987e005458285d3128e0292014c01d0e4e03e400b8009005200dc015803b008e2c1410b844f2cbe036c1d8819905920dd401c4047a83e14ba01dc02b003a1c9c07c803b09e65734b87852e8077007439380f9005600a43bc80368057007439380f9005600ecaf182408077159c015853d09de14fc27480291cb600dc004818b003a1c9c07c803b034e151ca7d94c3057e01449288213092e))) (q (ReplayFast.packedGroup 3 0x6940d380df005a0c4c00d817700da5bbca7d964f0022026416b401b81be08d42c580108033005c3a68005000656d40038037214600562b0856505a64a140c4400f801256ec24183470a16428a006c005002e1d3400a91bb0a16216400b874d0a9d001600b800f002a36d400380090e9a000c02d96ef000a508c895812701160c5c18a806f0c820b0c04181c0800b000c5ff800f002a005c3a6805b000e002400c81ad03560f8412f800d286a507c002805306060a8c2038a1d005e027c08d835c801b001c0018019035a005c0d596ef03161d3484b8ee91bfa42745688a03001a0d548444019802e003c00a80bb000e) (q (ReplayFast.packedGroup 2 0x37c00480170e9a5084b778bff2bc6075462e93c90a3e0dc4051845f304a0cec25381e701c21a8416b800b0026016a007c007000600340d281a703460014004818b002e1d34ada800f003211ec008944100b65bbca7d8bcf01161ee401e4011802e001400195b5000e002400c847b27be1d3401b8015001a) (ReplayFast.packedGroup 1 0x1002e000c00281cf04162ffca7d804128624c1462e942302050016002929b001d00160038003001a06940d381a3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34687 : (runProg 6 (evenMask 217) (s34687,get4 s34687 0) p34687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h91 h96 h102 h106 h111 h112 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34687 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R (R (R Z7631 u47 47) u64 64) u111 111),(R u1 Z4 1)⟩,⟨Z901,Z5199,Z901,Z901⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z6134 u74 74),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u53 Z2729 53),(R Z7037 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4070 u32 32) u96 96),(R (R Z7820 u47 47) u111 111),(R u65 Z213 65)⟩,⟨Z1101,Z5388,Z1101,Z1101⟩,⟨(R u102 Z1964 102),Z6470,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u57 Z2921 57),(R (R (R Z7160 u47 47) u74 74) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z514,(R (R Z4449 u32 32) u96 96),Z514,Z514⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5573 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2197,(R Z6740 u74 74),Z2197,Z2197⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7306 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4968,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1475,(R Z5801 u112 112),Z1475,Z1475⟩,⟨Z2507,(R Z6885 u74 74),Z2507,Z2507⟩,⟨Z3422,Z7444,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R (R Z7675 u47 47) u111 111),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R (R Z5238 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1808,(R Z6232 u64 64),Z1808,Z1808⟩,⟨(R u117 Z2749 117),(R (R Z7067 u64 64) u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z315,Z4192,(R (R Z7849 u47 47) u111 111),Z315⟩,⟨Z1122,Z5417,Z1122,Z1122⟩,⟨(R Z2002 u47 47),Z6542,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7190,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4468 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1299,(R (R Z5620 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2238 u111 111),Z6779,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3206 u122 122),(R (R Z7359 u47 47) u111 111),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z728 u47 47),(R Z5022 u112 112),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1507,(R (R Z5843 u112 112) u120 120),Z1507,Z1507⟩,⟨(R Z2608 u122 122),Z6917,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3501,Z7468,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R (R Z7720 u47 47) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z5283,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6302,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R (R Z7092 u47 47) u74 74) u111 111),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4338 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1157,(R (R Z5457 u91 91) u112 112),Z1157,Z1157⟩,⟨Z2040,(R (R Z6642 u47 47) u111 111),Z2040,Z2040⟩,⟨(R u57 Z3014 57),(R Z7237 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z608 14),Z4614,(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1343,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1343,Z1343⟩,⟨(R Z2293 u112 112),(R (R Z6803 u47 47) u111 111),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3263 u111 111),(R Z7394 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z757 u111 111),Z5079,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5871 u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2661,Z6940,Z2661,Z2661⟩,⟨Z3566,Z7501,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R (R (R Z7767 u47 47) u64 64) u111 111),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R Z5333 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6362,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2847 117),(R Z7126 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4433 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1181,(R (R Z5515 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2123 121),(R (R (R Z6708 u47 47) u64 64) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3085,(R (R Z7284 u47 47) u111 111),Z3085,Z3085⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4908 u32 32) u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1419 u32 32),(R (R Z5652 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u14 Z2352 14),(R Z6847 u64 64),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3351,(R Z7422 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5122 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6038,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2694,(R (R Z6998 u47 47) u111 111),Z2694,Z2694⟩,⟨Z3613,(R Z7577 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7639,(R u1 Z12 1)⟩,⟨Z914,(R Z5208 u91 91),Z914,Z914⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6154 u74 74),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u53 Z2736 53),(R Z7048 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z4088,(R (R (R Z7831 u47 47) u64 64) u111 111),Z225⟩,⟨Z1107,(R Z5397 u112 112),Z1107,Z1107⟩,⟨(R u102 Z1969 102),(R Z6490 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2928 57),(R Z7168 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1239 57),(R (R Z5599 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u47 47),(R Z6746 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7330,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4982 u32 32) u96 96),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1481,(R Z5818 u112 112),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6892 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,Z7451,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R Z7681 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z5242 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,Z6245,Z1816,Z1816⟩,⟨Z2753,(R Z7071 u74 74),Z2753,Z2753⟩⟩,⟨⟨Z322,Z4218,Z322,Z322⟩,⟨Z1126,(R Z5428 u91 91),Z1126,Z1126⟩,⟨Z2010,Z6562,Z2010,Z2010⟩,⟨(R u57 Z2951 57),Z7197,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4536,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1310,(R (R Z5624 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2247,Z6783,Z2247,Z2247⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7367 u47 47) u111 111),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z736,(R Z5036 u112 112),Z736,Z736⟩,⟨(R u14 Z1517 14),(R (R Z5849 u112 112) u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,⟨Z3531,Z7475,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,(R (R Z7727 u47 47) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5293 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z6318,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),(R Z7105 u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4358 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1163,(R Z5485 u91 91),Z1163,Z1163⟩,⟨(R Z2056 u38 38),Z6666,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z3028 121),(R (R Z7245 u47 47) u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z638,Z4642,Z638,Z638⟩,⟨Z1349,(R (R Z5640 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2319 u47 47),Z6823,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7399,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u14 Z773 14),(R Z5088 u91 91),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1566,Z5966,Z1566,Z1566⟩,⟨Z2667,(R Z6945 u64 64),Z2667,Z2667⟩,⟨Z3577,Z7516,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3879,(R Z7786 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),(R Z6398 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2872,(R Z7131 u74 74),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4437 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1192,(R (R Z5519 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u106 Z2163 106),Z6718,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3095,(R (R (R Z7291 u47 47) u64 64) u111 111),Z3095,Z3095⟩⟩,⟨⟨(R u14 Z658 14),(R Z4937 u91 91),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5725 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u106 Z2380 106),(R Z6862 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3357,Z7428,Z3357,Z3357⟩⟩,⟨⟨Z859,(R (R Z5126 u32 32) u96 96),Z859,Z859⟩,⟨(R u1 Z1663 1),Z6054,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2707,(R Z7008 u64 64),Z2707,Z2707⟩,⟨Z3641,(R Z7596 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R (R Z7649 u47 47) u111 111),(R u1 Z16 1)⟩,⟨Z924,(R Z5220 u91 91),Z924,Z924⟩,⟨Z1782,(R (R Z6168 u64 64) u74 74),Z1782,Z1782⟩,⟨(R u117 Z2740 117),(R Z7056 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u102 Z264 102),Z4112,(R (R Z7837 u47 47) u111 111),(R u102 Z264 102)⟩,⟨Z1114,Z5403,Z1114,Z1114⟩,⟨(R u102 Z1973 102),Z6510,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u121 Z2937 121),Z7173,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4457 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u57 Z1250 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2219,(R Z6763 u64 64),Z2219,Z2219⟩,⟨(R Z3180 u64 64),(R (R Z7340 u47 47) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z708,(R (R Z4986 u32 32) u96 96),Z708,Z708⟩,⟨Z1495,(R Z5824 u120 120),Z1495,Z1495⟩,⟨Z2574,(R (R Z6900 u64 64) u74 74),Z2574,Z2574⟩,⟨Z3486,(R Z7460 u64 64),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R Z7687 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5246 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6270,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),(R Z7077 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z329,(R (R Z4262 u32 32) u96 96),Z329,Z329⟩,⟨Z1132,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1132,Z1132⟩,⟨Z2026,(R (R Z6590 u47 47) u111 111),Z2026,Z2026⟩,⟨(R u57 Z3000 57),(R Z7201 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4590,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1316,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1316,Z1316⟩,⟨Z2261,Z6787,Z2261,Z2261⟩,⟨(R Z3237 u47 47),(R Z7382 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z743,Z5044,Z743,Z743⟩,⟨Z1531,(R Z5858 u120 120),Z1531,Z1531⟩,⟨Z2639,(R Z6931 u64 64),Z2639,Z2639⟩,⟨Z3539,(R (R Z7480 u47 47) u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3859,(R (R Z7751 u47 47) u111 111),(R u4 Z158 4)⟩,⟨Z1018,(R Z5303 u120 120),Z1018,Z1018⟩,⟨(R u68 Z1863 68),Z6334,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),(R Z7109 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4371 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1169,(R (R Z5492 u91 91) u112 112),Z1169,Z1169⟩,⟨Z2083,(R Z6686 u64 64),Z2083,Z2083⟩,⟨(R Z3050 u91 91),Z7259,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z645,Z4676,Z645,Z645⟩,⟨Z1365,(R (R Z5644 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2330,Z6829,Z2330,Z2330⟩,⟨Z3317,(R (R Z7408 u47 47) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5102 u32 32) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1570,Z5986,Z1570,Z1570⟩,⟨Z2671,(R Z6970 u64 64),Z2671,Z2671⟩,⟨Z3585,(R Z7560 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3883,(R Z7796 u64 64),(R u1 Z176 1)⟩,⟨Z1070,(R (R Z5347 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u102 Z1952 102),Z6410,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2883 u64 64),(R (R Z7136 u64 64) u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1205,(R Z5555 u120 120),Z1205,Z1205⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z6728 u47 47) u111 111),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3099 u122 122),Z7297,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4945 u112 112),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R Z1446 u96 96),(R (R Z5734 u112 112) u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2467,(R (R Z6871 u47 47) u111 111),Z2467,Z2467⟩,⟨Z3382,Z7434,Z3382,Z3382⟩⟩,⟨⟨Z885,(R (R Z5174 u112 112) u120 120),Z885,Z885⟩,⟨(R u65 Z1692 65),Z6086,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2716,(R (R Z7024 u47 47) u111 111),Z2716,Z2716⟩,⟨Z3651,(R (R Z7602 u47 47) u111 111),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7659 u64 64),(R u65 Z22 65)⟩,⟨Z940,(R Z5228 u112 112),Z940,Z940⟩,⟨Z1796,Z6194,Z1796,Z1796⟩,⟨(R u117 Z2744 117),(R Z7062 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z301,(R (R Z4138 u32 32) u96 96),(R (R Z7843 u47 47) u111 111),Z301⟩,⟨Z1118,Z5409,Z1118,Z1118⟩,⟨Z1977,(R (R Z6522 u47 47) u111 111),Z1977,Z1977⟩,⟨(R u121 Z2941 121),(R (R Z7185 u47 47) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4464 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1279 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6769,Z2230,Z2230⟩,⟨Z3198,(R (R Z7350 u47 47) u111 111),Z3198,Z3198⟩⟩,⟨⟨Z716,(R (R Z4990 u32 32) u96 96),Z716,Z716⟩,⟨Z1499,Z5836,Z1499,Z1499⟩,⟨Z2583,Z6908,Z2583,Z2583⟩,⟨Z3493,Z7464,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R Z7696 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5266,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z6290 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7081 u64 64) u74 74),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z334,(R (R (R Z4318 u32 32) u91 91) u96 96),Z334,Z334⟩,⟨Z1146,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1146,Z1146⟩,⟨Z2030,(R (R Z6618 u47 47) u111 111),Z2030,Z2030⟩,⟨(R u57 Z3010 57),Z7225,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z603 14),Z4604,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R (R Z5632 u32 32) u96 96) u112 112),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u106 Z2272 106),Z6791,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3258 u111 111),(R Z7387 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z753 u111 111),Z5059,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5864 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2648,Z6935,Z2648,Z2648⟩,⟨Z3546,(R Z7485 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R (R Z7763 u47 47) u111 111),(R u68 Z163 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1887 53),(R Z6346 u64 64),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2843 117),(R Z7118 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4414,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1177,(R (R Z5510 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6698 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3074 u64 64),(R (R Z7275 u47 47) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z649 u78 78),Z4698,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1397,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1397,Z1397⟩,⟨Z2346,Z6842,Z2346,Z2346⟩,⟨Z3331,Z7414,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5118 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,(R (R Z6018 u47 47) u111 111),Z1594,Z1594⟩,⟨Z2678,(R Z6981 u64 64),Z2678,Z2678⟩,⟨Z3593,Z7568,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4056,(R (R Z7809 u47 47) u111 111),(R u65 Z206 65)⟩,⟨Z1090,(R (R Z5351 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u102 Z1959 102),Z6442,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z2916 57),(R Z7148 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4445 u32 32) u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1211,(R Z5566 u112 112),Z1211,Z1211⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z6736 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R Z3104 u122 122),Z7302,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4960 u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1471,Z5794,Z1471,Z1471⟩,⟨(R (R Z2477 u47 47) u64 64),Z6879,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3390,Z7440,Z3390,Z3390⟩⟩,⟨⟨Z891,(R Z5193 u91 91),Z891,Z891⟩,⟨Z1706,(R Z6114 u74 74),Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R (R Z7031 u47 47) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3684,Z7621,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z7633,(R u1 Z5 1)⟩,⟨Z908,Z5200,Z908,Z908⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z6140 u74 74),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u53 Z2731 53),(R Z7038 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4071 u32 32) u96 96),(R Z7822 u64 64),(R u65 Z214 65)⟩,⟨Z1103,(R Z5390 u112 112),Z1103,Z1103⟩,⟨(R u102 Z1965 102),Z6478,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2922 57),(R (R Z7162 u64 64) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z515,(R (R Z4450 u32 32) u96 96),Z515,Z515⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5582 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2198,(R Z6742 u74 74),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7310,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4972 u112 112),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1476,Z5809,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6886 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,Z7447,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R Z7677 u64 64),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R (R Z5239 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1813,Z6234,Z1813,Z1813⟩,⟨(R u117 Z2750 117),(R Z7068 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z316,(R (R Z4201 u32 32) u96 96),(R (R (R Z7850 u47 47) u64 64) u111 111),Z316⟩,⟨Z1123,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1123,Z1123⟩,⟨(R Z2003 u47 47),Z6546,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2947 57),Z7191,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4520,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1300,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1300,Z1300⟩,⟨(R Z2240 u111 111),Z6780,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3207 u122 122),Z7360,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z732,(R Z5029 u112 112),Z732,Z732⟩,⟨(R u14 Z1508 14),(R Z5845 u112 112),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2609,Z6919,Z2609,Z2609⟩,⟨Z3503,(R (R Z7471 u47 47) u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R Z7722 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5285 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z6306,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R (R Z7094 u64 64) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4342 u91 91) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1158,(R Z5461 u91 91),Z1158,Z1158⟩,⟨Z2047,(R Z6650 u64 64),Z2047,Z2047⟩,⟨(R u57 Z3015 57),Z7239,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4626,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1344,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1344,Z1344⟩,⟨Z2295,Z6809,Z2295,Z2295⟩,⟨Z3291,(R (R (R Z7396 u47 47) u64 64) u111 111),Z3291,Z3291⟩⟩,⟨⟨Z758,Z5080,Z758,Z758⟩,⟨Z1553,Z5903,Z1553,Z1553⟩,⟨Z2663,Z6942,Z2663,Z2663⟩,⟨Z3568,Z7502,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R Z7768 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R Z5336 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6366,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2848 117),(R (R Z7127 u64 64) u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z384,(R (R Z4434 u32 32) u96 96),Z384,Z384⟩,⟨Z1182,(R (R Z5516 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6710 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3086,(R Z7286 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u14 Z655 14),Z4921,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1420 u32 32),Z5717,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u14 Z2358 14),(R (R Z6853 u47 47) u111 111),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3352,Z7423,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6042,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2695,(R Z7000 u64 64),Z2695,Z2695⟩,⟨Z3620,Z7582,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R (R Z7640 u47 47) u111 111),(R u1 Z13 1)⟩,⟨Z915,(R (R (R Z5209 u32 32) u91 91) u96 96),Z915,Z915⟩,⟨(R u102 Z1750 102),(R (R (R Z6158 u47 47) u74 74) u111 111),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u117 Z2737 117),(R (R (R Z7050 u47 47) u74 74) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z4092,(R Z7832 u64 64),Z228⟩,⟨Z1108,(R (R Z5399 u112 112) u120 120),Z1108,Z1108⟩,⟨(R u102 Z1970 102),(R Z6492 u64 64),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u57 Z2929 57),(R (R Z7169 u64 64) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z541,(R (R (R Z4454 u32 32) u96 96) u120 120),Z541,Z541⟩,⟨(R u57 Z1242 57),(R (R Z5600 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2214 u47 47),(R (R Z6747 u64 64) u74 74),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3158,Z7333,Z3158,Z3158⟩⟩,⟨⟨Z705,(R (R Z4983 u32 32) u96 96),Z705,Z705⟩,⟨Z1484,(R (R Z5819 u112 112) u120 120),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6895 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3456,(R Z7452 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R (R Z7682 u47 47) u111 111),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,Z6250,Z1817,Z1817⟩,⟨(R u53 Z2754 53),(R Z7072 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z323,Z4230,Z323,Z323⟩,⟨Z1127,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1127,Z1127⟩,⟨Z2013,(R Z6566 u64 64),Z2013,Z2013⟩,⟨(R u57 Z2953 57),Z7198,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4540 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1311,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1311,Z1311⟩,⟨Z2248,Z6784,Z2248,Z2248⟩,⟨(R Z3233 u64 64),(R Z7369 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z737,(R Z5037 u112 112),Z737,Z737⟩,⟨Z1518,(R Z5852 u112 112),Z1518,Z1518⟩,⟨Z2623,Z6928,Z2623,Z2623⟩,⟨Z3534,(R (R Z7476 u47 47) u111 111),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R (R (R Z7731 u47 47) u64 64) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5294 u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z6322,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),(R (R Z7106 u64 64) u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4362 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1164,(R (R Z5488 u91 91) u112 112),Z1164,Z1164⟩,⟨(R u102 Z2057 102),(R Z6670 u64 64),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z3036 121),Z7253,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z639,(R Z4650 u112 112),Z639,Z639⟩,⟨Z1353,(R (R Z5641 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2320,Z6825,Z2320,Z2320⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7400,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5089 u32 32) u91 91) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1567,Z5970,Z1567,Z1567⟩,⟨Z2668,Z6967,Z2668,Z2668⟩,⟨Z3579,Z7525,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,(R (R Z7791 u47 47) u111 111),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),(R (R Z5344 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1913 117),(R Z6400 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2878,(R Z7133 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4438 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,(R (R Z5520 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u106 Z2164 106),Z6719,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3096,(R Z7292 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4939 u32 32) u96 96),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5728 u120 120),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u102 Z2382 102),(R (R Z6866 u47 47) u111 111),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3359,Z7430,Z3359,Z3359⟩⟩,⟨⟨Z864,(R Z5141 u112 112),Z864,Z864⟩,⟨(R u1 Z1668 1),Z6058,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2713 u120 120),(R (R Z7013 u47 47) u111 111),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3642,Z7599,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7651 u64 64),(R u1 Z18 1)⟩,⟨Z930,(R (R Z5222 u32 32) u96 96),Z930,Z930⟩,⟨Z1787,Z6170,Z1787,Z1787⟩,⟨(R u117 Z2741 117),(R Z7057 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u102 Z270 102),Z4114,(R Z7839 u64 64),(R u102 Z270 102)⟩,⟨Z1115,(R Z5404 u120 120),Z1115,Z1115⟩,⟨(R u102 Z1974 102),Z6514,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u121 Z2938 121),Z7176,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4461 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z6764,Z2223,Z2223⟩,⟨(R Z3181 u64 64),(R Z7342 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z710,(R (R (R Z4987 u32 32) u96 96) u120 120),Z710,Z710⟩,⟨Z1496,(R Z5828 u120 120),Z1496,Z1496⟩,⟨Z2576,Z6901,Z2576,Z2576⟩,⟨Z3488,Z7461,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,Z7691,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z5260,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6278,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),(R Z7078 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,Z4282,Z330,Z330⟩,⟨Z1134,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1134,Z1134⟩,⟨(R Z2027 u111 111),(R (R Z6592 u47 47) u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3001 57),Z7220,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4594 u112 112),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1319,(R (R Z5629 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2266 u42 42),Z6788,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3242,Z7384,Z3242,Z3242⟩⟩,⟨⟨Z745,Z5045,Z745,Z745⟩,⟨Z1533,(R Z5859 u120 120),Z1533,Z1533⟩,⟨Z2644,Z6932,Z2644,Z2644⟩,⟨Z3540,(R Z7482 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R (R Z7756 u47 47) u111 111),(R u68 Z160 68)⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R (R Z6338 u47 47) u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),(R Z7114 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4372 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1173,(R (R Z5493 u91 91) u112 112),Z1173,Z1173⟩,⟨(R u57 Z2095 57),(R Z6688 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3052,(R (R Z7262 u47 47) u111 111),Z3052,Z3052⟩⟩,⟨⟨(R Z646 u78 78),(R Z4678 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1367,(R (R Z5645 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2342 u111 111),Z6835,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3319,Z7409,Z3319,Z3319⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5108 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1571,Z5990,Z1571,Z1571⟩,⟨Z2672,Z6976,Z2672,Z2672⟩,⟨Z3586,(R (R Z7561 u47 47) u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3884,Z7801,(R u1 Z180 1)⟩,⟨Z1076,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1076,Z1076⟩,⟨(R u102 Z1954 102),Z6414,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2884 u64 64),(R Z7141 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u32 32),(R Z5559 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z6732 u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R Z3100 u122 122),Z7298,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1447,(R Z5736 u112 112),Z1447,Z1447⟩,⟨Z2469,(R Z6873 u64 64),Z2469,Z2469⟩,⟨Z3385,Z7435,Z3385,Z3385⟩⟩,⟨⟨Z887,(R Z5176 u112 112),Z887,Z887⟩,⟨(R u65 Z1698 65),(R (R Z6090 u47 47) u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2717 u120 120),(R Z7026 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3680,(R Z7604 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7666 u64 64),(R u65 Z24 65)⟩,⟨Z956,Z5229,Z956,Z956⟩,⟨Z1802,Z6206,Z1802,Z1802⟩,⟨(R u117 Z2745 117),(R Z7064 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z302,Z4166,(R Z7845 u64 64),Z302⟩,⟨Z1119,Z5410,Z1119,Z1119⟩,⟨Z1984,Z6526,Z1984,Z1984⟩,⟨(R u121 Z2942 121),(R Z7187 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4465 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1280 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6775,Z2235,Z2235⟩,⟨Z3199,(R Z7352 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z717,Z5006,Z717,Z717⟩,⟨Z1500,Z5837,Z1500,Z1500⟩,⟨Z2585,Z6910,Z2585,Z2585⟩,⟨Z3495,(R (R Z7465 u47 47) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,Z7699,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z5267,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R Z6292 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2786 117),(R Z7083 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4328 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1151,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1151,Z1151⟩,⟨Z2036,Z6622,Z2036,Z2036⟩,⟨(R u57 Z3011 57),(R Z7226 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4606 u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R (R Z5633 u32 32) u96 96) u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2278,(R Z6792 u64 64),Z2278,Z2278⟩,⟨Z3259,(R Z7391 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5060 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5865 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2649,Z6936,Z2649,Z2649⟩,⟨Z3547,(R (R Z7486 u47 47) u111 111),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,Z7764,(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R Z5326 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),(R Z6348 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2844 117),(R Z7122 u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4425 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1178,(R (R Z5512 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6702 u47 47) u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3075 u64 64),(R Z7277 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4702,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1398,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1398,Z1398⟩,⟨(R Z2347 u111 111),Z6844,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3337,Z7417,Z3337,Z3337⟩⟩,⟨⟨Z833,(R (R Z5119 u32 32) u96 96),Z833,Z833⟩,⟨Z1595,(R Z6026 u64 64),Z1595,Z1595⟩,⟨Z2679,Z6983,Z2679,Z2679⟩,⟨Z3594,Z7574,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4064 u91 91),(R Z7811 u64 64),(R u65 Z207 65)⟩,⟨Z1093,(R Z5366 u112 112),Z1093,Z1093⟩,⟨(R u102 Z1961 102),(R Z6446 u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u57 Z2917 57),(R (R Z7151 u64 64) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4446 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1229 u96 96),(R (R Z5568 u112 112) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,(R Z6737 u74 74),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7303,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4961 u91 91),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1472,(R Z5797 u112 112),Z1472,Z1472⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6880 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3413,(R (R Z7441 u47 47) u111 111),Z3413,Z3413⟩⟩,⟨⟨Z895,Z5194,Z895,Z895⟩,⟨Z1712,(R Z6122 u74 74),Z1712,Z1712⟩,⟨(R u53 Z2724 53),(R (R Z7034 u47 47) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R Z7622 u64 64),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,Z7635,(R u1 Z8 1)⟩,⟨Z911,Z5202,Z911,Z911⟩,⟨(R u102 Z1744 102),(R Z6142 u74 74),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2732 53),(R Z7042 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4072 u32 32) u96 96),(R (R Z7824 u47 47) u111 111),(R u65 Z218 65)⟩,⟨Z1104,(R Z5393 u120 120),Z1104,Z1104⟩,⟨(R u102 Z1966 102),(R (R Z6482 u47 47) u111 111),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2926 57),(R (R Z7166 u64 64) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z526,(R (R Z4451 u32 32) u96 96),Z526,Z526⟩,⟨(R (R Z1234 u96 96) u120 120),Z5585,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2204,(R Z6744 u74 74),Z2204,Z2204⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7323,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4975 u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1478,(R Z5812 u120 120),Z1478,Z1478⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6888 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,Z7449,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7678,(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1814,Z6238,Z1814,Z1814⟩,⟨(R u117 Z2751 117),(R Z7069 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z317,(R (R Z4202 u32 32) u96 96),(R Z7851 u64 64),Z317⟩,⟨Z1124,(R Z5423 u91 91),Z1124,Z1124⟩,⟨Z2007,(R (R Z6557 u47 47) u111 111),Z2007,Z2007⟩,⟨(R u57 Z2948 57),Z7193,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4528 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1302,(R (R Z5622 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2241 u111 111),Z6781,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3209 u122 122),(R Z7361 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z733,Z5030,Z733,Z733⟩,⟨Z1509,(R Z5846 u112 112),Z1509,Z1509⟩,⟨(R Z2610 u122 122),Z6920,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3505,Z7472,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,Z7723,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z5286,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z6310,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),(R Z7095 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4352 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1160,(R (R Z5474 u91 91) u112 112),Z1160,Z1160⟩,⟨Z2050,(R Z6652 u64 64),Z2050,Z2050⟩,⟨(R u121 Z3026 121),Z7242,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z615,(R Z4634 u120 120),Z615,Z615⟩,⟨Z1346,(R (R Z5638 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2316 u47 47),Z6819,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7397 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u14 Z762 14),Z5083,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1564,(R Z5958 u74 74),Z1564,Z1564⟩,⟨Z2665,(R (R Z6943 u47 47) u111 111),Z2665,Z2665⟩,⟨Z3572,Z7503,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R (R Z7779 u47 47) u111 111),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),Z5339,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6378,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R Z2857 u120 120),(R Z7128 u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z387,(R (R Z4435 u32 32) u96 96),Z387,Z387⟩,⟨Z1186,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1186,Z1186⟩,⟨(R u121 Z2126 121),(R Z6713 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3087,(R (R Z7287 u47 47) u111 111),Z3087,Z3087⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4924 u32 32) u96 96),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1435,Z5723,Z1435,Z1435⟩,⟨(R u14 Z2364 14),(R Z6855 u64 64),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3353,Z7424,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5124 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1603 u96 96),Z6046,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2700,Z7005,Z2700,Z2700⟩,⟨Z3633,Z7586,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,Z7641,(R u1 Z14 1)⟩,⟨Z916,(R (R Z5215 u91 91) u112 112),Z916,Z916⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6162 u74 74),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u117 Z2738 117),(R (R Z7052 u64 64) u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z251 u38 38),Z4104,(R (R Z7834 u47 47) u111 111),(R Z251 u38 38)⟩,⟨Z1110,(R Z5401 u112 112),Z1110,Z1110⟩,⟨(R u102 Z1971 102),Z6494,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u121 Z2935 121),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4455 u32 32) u96 96) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u57 Z1244 57),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2215 u47 47),Z6749,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3175,Z7337,Z3175,Z3175⟩⟩,⟨⟨Z706,(R (R (R Z4984 u32 32) u96 96) u112 112),Z706,Z706⟩,⟨Z1485,(R Z5821 u112 112),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6897 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3458,Z7457,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,(R Z7684 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z5244 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z6254,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),(R Z7073 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z327,Z4242,Z327,Z327⟩,⟨Z1128,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1128,Z1128⟩,⟨(R Z2024 u111 111),(R Z6568 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2955 57),(R (R Z7199 u47 47) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4542,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1313,(R (R Z5626 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2249,Z6785,Z2249,Z2249⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7376 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z739,(R Z5041 u112 112),Z739,Z739⟩,⟨(R u14 Z1519 14),Z5855,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2634,(R (R Z6929 u47 47) u111 111),Z2634,Z2634⟩,⟨Z3536,Z7477,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R (R Z7738 u47 47) u111 111),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R Z5296 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z6326,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R Z7107 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4369 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1165,(R (R Z5489 u91 91) u112 112),Z1165,Z1165⟩,⟨(R u102 Z2060 102),(R Z6672 u64 64),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u121 Z3037 121),(R (R Z7254 u47 47) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z640,(R Z4652 u112 112),Z640,Z640⟩,⟨Z1358,(R (R Z5642 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2321 u47 47),(R (R Z6826 u47 47) u111 111),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7401,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5097 u91 91),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1568,Z5978,Z1568,Z1568⟩,⟨Z2669,(R (R Z6968 u47 47) u111 111),Z2669,Z2669⟩,⟨Z3582,Z7529,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3881,(R (R Z7794 u47 47) u111 111),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z6402,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2880 u64 64),(R (R (R Z7134 u47 47) u74 74) u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4439 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z5533,Z1198,Z1198⟩,⟨(R u106 Z2167 106),Z6722,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3097,Z7295,Z3097,Z3097⟩⟩,⟨⟨(R u14 Z660 14),Z4941,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5730,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6868 u64 64),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3373,(R (R Z7431 u47 47) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z873,(R Z5165 u112 112),Z873,Z873⟩,⟨(R u1 Z1674 1),Z6066,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2714 u120 120),(R Z7015 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3644,Z7600,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7656,(R u65 Z20 65)⟩,⟨Z935,Z5226,Z935,Z935⟩,⟨Z1788,Z6174,Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R Z7058 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4116,(R (R Z7840 u47 47) u111 111),(R Z275 u78 78)⟩,⟨Z1116,Z5405,Z1116,Z1116⟩,⟨(R u102 Z1975 102),Z6518,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u121 Z2939 121),Z7179,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4462 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1270 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6767,Z2224,Z2224⟩,⟨(R Z3182 u64 64),Z7343,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z711,(R (R Z4988 u32 32) u96 96),Z711,Z711⟩,⟨Z1497,(R Z5833 u120 120),Z1497,Z1497⟩,⟨Z2581,Z6902,Z2581,Z2581⟩,⟨Z3489,Z7462,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R (R Z7694 u47 47) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z5263,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R (R Z6282 u47 47) u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),(R (R (R Z7079 u47 47) u74 74) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z332,Z4290,Z332,Z332⟩,⟨Z1135,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1135,Z1135⟩,⟨(R Z2028 u111 111),Z6594,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z3002 57),Z7221,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z599,Z4598,Z599,Z599⟩,⟨Z1325,(R (R Z5630 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u106 Z2270 106),Z6789,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3244,(R (R Z7385 u47 47) u111 111),Z3244,Z3244⟩⟩,⟨⟨Z748,Z5048,Z748,Z748⟩,⟨Z1535,Z5860,Z1535,Z1535⟩,⟨Z2645,Z6933,Z2645,Z2645⟩,⟨Z3543,(R (R Z7483 u47 47) u111 111),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R Z7758 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),Z5312,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,(R (R Z6340 u47 47) u111 111),Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R (R (R Z7115 u47 47) u74 74) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4396 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1175,(R Z5506 u91 91),Z1175,Z1175⟩,⟨(R u57 Z2100 57),(R (R Z6690 u47 47) u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3072,(R Z7264 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R Z647 u78 78),Z4682,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1394,(R (R Z5646 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2344 u111 111),(R (R Z6836 u47 47) u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3323,(R Z7410 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5111 u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1572,Z6002,Z1572,Z1572⟩,⟨Z2673,Z6978,Z2673,Z2673⟩,⟨Z3589,(R (R (R Z7565 u47 47) u64 64) u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3885,(R Z7802 u64 64),(R u1 Z186 1)⟩,⟨Z1087,(R (R Z5349 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u102 Z1955 102),Z6422,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2885 u64 64),(R (R (R Z7142 u47 47) u74 74) u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u32 32),(R Z5562 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6733 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R Z3101 u122 122),Z7299,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4957 u91 91),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1469,(R Z5789 u112 112),Z1469,Z1469⟩,⟨Z2472,(R Z6877 u64 64),Z2472,Z2472⟩,⟨Z3386,Z7438,Z3386,Z3386⟩⟩,⟨⟨Z888,(R Z5179 u120 120),Z888,Z888⟩,⟨(R u65 Z1700 65),(R Z6106 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2718 u120 120),(R (R Z7028 u47 47) u111 111),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3682,(R Z7611 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R Z7672 u64 64),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),Z5230,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1803,Z6210,Z1803,Z1803⟩,⟨(R u117 Z2747 117),(R (R (R Z7065 u47 47) u74 74) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z303,(R Z4175 u120 120),(R (R (R Z7847 u47 47) u64 64) u111 111),Z303⟩,⟨Z1120,(R Z5412 u120 120),Z1120,Z1120⟩,⟨(R Z1998 u47 47),(R Z6530 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2943 121),Z7188,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4466 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u111 111),(R (R Z6776 u47 47) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3200,Z7356,Z3200,Z3200⟩⟩,⟨⟨Z719,Z5007,Z719,Z719⟩,⟨Z1505,(R Z5838 u112 112),Z1505,Z1505⟩,⟨Z2602,(R (R Z6914 u47 47) u111 111),Z2602,Z2602⟩,⟨Z3496,Z7466,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3828,(R Z7704 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z5278 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6294,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7085 u74 74),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4333 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1153,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1153,Z1153⟩,⟨Z2038,(R Z6626 u64 64),Z2038,Z2038⟩,⟨(R u57 Z3012 57),Z7228,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z606 14),Z4610,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u106 Z2282 106),Z6796,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3260 u111 111),(R (R Z7392 u47 47) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z5075 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5866,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2658,Z6937,Z2658,Z2658⟩,⟨Z3550,(R (R (R Z7487 u47 47) u64 64) u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R Z7765 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R (R Z5327 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1891 53),Z6350,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2845 117),(R Z7124 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4426 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1179,(R (R Z5513 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z6705 u47 47) u64 64) u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3083,(R (R Z7280 u47 47) u111 111),Z3083,Z3083⟩⟩,⟨⟨Z651,(R Z4714 u120 120),Z651,Z651⟩,⟨(R Z1415 u32 32),(R (R Z5650 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2348,(R (R Z6845 u47 47) u111 111),Z2348,Z2348⟩,⟨Z3339,(R (R Z7420 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1599,(R Z6028 u64 64),Z1599,Z1599⟩,⟨Z2689,(R (R Z6989 u47 47) u111 111),Z2689,Z2689⟩,⟨Z3595,(R (R Z7575 u47 47) u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4068,(R (R (R Z7816 u47 47) u64 64) u111 111),(R u65 Z208 65)⟩,⟨Z1098,Z5371,Z1098,Z1098⟩,⟨(R u102 Z1962 102),Z6450,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2918 57),(R (R Z7157 u64 64) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,(R (R Z4447 u32 32) u96 96),Z493,Z493⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5570 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2191,(R Z6738 u74 74),Z2191,Z2191⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7304 u47 47) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4963 u91 91),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1473,(R (R Z5798 u112 112) u120 120),Z1473,Z1473⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R (R Z6882 u47 47) u64 64) u111 111),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3417,Z7442,Z3417,Z3417⟩⟩,⟨⟨Z897,(R (R Z5195 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6126 u74 74),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u53 Z2725 53),(R (R (R Z7035 u47 47) u64 64) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3716,(R (R Z7624 u47 47) u111 111),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3735,Z7638,(R u1 Z11 1)⟩,⟨Z913,Z5203,Z913,Z913⟩,⟨(R u106 Z1746 106),(R Z6146 u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2735 53),(R Z7047 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4080,(R Z7826 u64 64),(R u65 Z219 65)⟩,⟨Z1105,Z5395,Z1105,Z1105⟩,⟨(R u102 Z1968 102),Z6486,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2927 57),(R (R (R Z7167 u47 47) u74 74) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z532,(R (R Z4452 u32 32) u96 96),Z532,Z532⟩,⟨Z1235,Z5586,Z1235,Z1235⟩,⟨(R Z2210 u47 47),(R (R (R Z6745 u47 47) u74 74) u111 111),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7329 u47 47) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4980 u32 32) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1479,(R Z5817 u112 112),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6889 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R (R Z7450 u47 47) u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R (R Z7679 u47 47) u111 111),(R u65 Z31 65)⟩,⟨Z970,(R (R Z5241 u32 32) u96 96),Z970,Z970⟩,⟨Z1815,Z6242,Z1815,Z1815⟩,⟨(R u117 Z2752 117),(R Z7070 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z321,(R (R Z4203 u32 32) u96 96),(R (R (R Z7852 u47 47) u64 64) u111 111),Z321⟩,⟨Z1125,(R (R Z5424 u91 91) u112 112),Z1125,Z1125⟩,⟨Z2009,(R (R Z6558 u47 47) u111 111),Z2009,Z2009⟩,⟨(R u57 Z2950 57),Z7196,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4530,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1305,(R (R Z5623 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2242,Z6782,Z2242,Z2242⟩,⟨Z3211,Z7366,Z3211,Z3211⟩⟩,⟨⟨Z734,(R Z5032 u120 120),Z734,Z734⟩,⟨(R u14 Z1510 14),(R (R Z5848 u112 112) u120 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2611 u122 122),Z6922,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3527,(R Z7473 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R (R Z7724 u47 47) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5288 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z6314,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),(R Z7098 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4354 u91 91) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1161,(R (R Z5481 u91 91) u112 112),Z1161,Z1161⟩,⟨(R Z2053 u38 38),(R (R Z6662 u47 47) u111 111),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3027 121),Z7243,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z637,Z4638,Z637,Z637⟩,⟨Z1347,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1347,Z1347⟩,⟨(R Z2318 u47 47),Z6820,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7398,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u14 Z771 14),(R Z5084 u120 120),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1565,Z5962,Z1565,Z1565⟩,⟨Z2666,Z6944,Z2666,Z2666⟩,⟨Z3575,(R Z7511 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R (R Z7784 u47 47) u111 111),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R (R Z5341 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),Z6394,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2871,(R Z7129 u74 74),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4436 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1189,(R (R Z5518 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2128 121),Z6716,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3088,(R (R Z7290 u47 47) u111 111),Z3088,Z3088⟩⟩,⟨⟨(R u14 Z657 14),(R Z4933 u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1436,Z5724,Z1436,Z1436⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6860 u47 47) u111 111),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3355,Z7425,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5125 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6050,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2706,(R (R Z7006 u47 47) u111 111),Z2706,Z2706⟩,⟨Z3635,Z7593,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z7647,(R u1 Z15 1)⟩,⟨Z917,(R Z5216 u91 91),Z917,Z917⟩,⟨Z1765,(R (R Z6166 u64 64) u74 74),Z1765,Z1765⟩,⟨(R u117 Z2739 117),(R Z7053 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u102 Z258 102),(R Z4108 u120 120),(R Z7836 u64 64),(R u102 Z258 102)⟩,⟨Z1113,(R Z5402 u112 112),Z1113,Z1113⟩,⟨(R u102 Z1972 102),Z6498,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u121 Z2936 121),(R (R Z7172 u64 64) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u57 Z1248 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R (R Z6761 u47 47) u111 111),Z2217,Z2217⟩,⟨(R Z3179 u64 64),Z7339,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z707,(R (R Z4985 u32 32) u96 96),Z707,Z707⟩,⟨Z1487,(R Z5822 u112 112),Z1487,Z1487⟩,⟨Z2560,(R (R (R Z6898 u47 47) u74 74) u111 111),Z2560,Z2560⟩,⟨Z3462,(R (R Z7458 u47 47) u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3800,(R (R (R Z7686 u47 47) u64 64) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5245 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z6266,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),(R Z7076 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z328,(R (R Z4261 u32 32) u96 96),Z328,Z328⟩,⟨Z1129,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1129,Z1129⟩,⟨(R Z2025 u111 111),Z6578,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2999,Z7200,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),Z4546,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1315,(R (R Z5627 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2259,Z6786,Z2259,Z2259⟩,⟨(R (R Z3235 u47 47) u64 64),Z7381,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z742,Z5042,Z742,Z742⟩,⟨(R u14 Z1520 14),Z5856,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2635,Z6930,Z2635,Z2635⟩,⟨Z3538,(R Z7478 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3858,Z7750,(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z5297 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z6330,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),(R Z7108 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4370 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1166,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1166,Z1166⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z6678 u47 47) u111 111),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z3039 121),(R Z7256 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z641,Z4674,Z641,Z641⟩,⟨Z1363,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1363,Z1363⟩,⟨Z2328,(R Z6828 u64 64),Z2328,Z2328⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7405,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5098 u91 91) u120 120),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1569,Z5982,Z1569,Z1569⟩,⟨Z2670,Z6969,Z2670,Z2670⟩,⟨Z3583,(R Z7556 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3882,(R (R (R Z7795 u47 47) u64 64) u111 111),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R (R Z5346 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),Z6406,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2881 u64 64),(R Z7135 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4440 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),(R Z5552 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2173 106),Z6725,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3098,Z7296,Z3098,Z3098⟩⟩,⟨⟨(R u14 Z661 14),Z4944,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5733 u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2465,Z6870,Z2465,Z2465⟩,⟨Z3375,(R Z7433 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z882,(R Z5168 u120 120),Z882,Z882⟩,⟨(R u65 Z1689 65),Z6078,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u120 120),Z7023,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3647,Z7601,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R (R Z7657 u47 47) u111 111),(R u65 Z21 65)⟩,⟨Z938,Z5227,Z938,Z938⟩,⟨Z1789,Z6190,Z1789,Z1789⟩,⟨(R u117 Z2743 117),(R Z7059 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,(R (R Z4137 u32 32) u96 96),(R (R (R Z7841 u47 47) u64 64) u111 111),Z281⟩,⟨Z1117,(R Z5408 u120 120),Z1117,Z1117⟩,⟨(R u102 Z1976 102),(R (R Z6521 u47 47) u111 111),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u121 Z2940 121),Z7184,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4463 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1271 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6768,Z2225,Z2225⟩,⟨Z3183,Z7349,Z3183,Z3183⟩⟩,⟨⟨Z713,(R (R Z4989 u32 32) u96 96),Z713,Z713⟩,⟨Z1498,Z5835,Z1498,Z1498⟩,⟨Z2582,Z6906,Z2582,Z2582⟩,⟨Z3491,Z7463,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,Z7695,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z5264 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R (R Z6284 u47 47) u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),(R Z7080 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z333,Z4310,Z333,Z333⟩,⟨Z1137,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1137,Z1137⟩,⟨(R Z2029 u111 111),Z6606,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z3003 57),(R (R Z7224 u47 47) u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4600,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1336 u122 122),(R (R Z5631 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2271 106),(R (R Z6790 u47 47) u111 111),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3246,Z7386,Z3246,Z3246⟩⟩,⟨⟨Z752,Z5055,Z752,Z752⟩,⟨Z1544,Z5861,Z1544,Z1544⟩,⟨Z2647,Z6934,Z2647,Z2647⟩,⟨Z3545,Z7484,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R (R Z7760 u47 47) u111 111),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R Z5313 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z6342,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),(R (R Z7117 u64 64) u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4398,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1176,(R Z5508 u91 91),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6694,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3073 u64 64),(R (R Z7269 u47 47) u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z648 u78 78),Z4686,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1396,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1396,Z1396⟩,⟨(R Z2345 u111 111),Z6839,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3325,Z7412,Z3325,Z3325⟩⟩,⟨⟨Z811,(R (R Z5116 u32 32) u96 96),Z811,Z811⟩,⟨Z1593,Z6014,Z1593,Z1593⟩,⟨Z2677,(R (R Z6979 u47 47) u111 111),Z2677,Z2677⟩,⟨Z3591,Z7567,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3886,(R Z7807 u64 64),(R u65 Z202 65)⟩,⟨Z1088,(R (R Z5350 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u102 Z1957 102),Z6426,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2914 57),(R (R Z7144 u64 64) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1209,Z5564,Z1209,Z1209⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6735 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R Z3102 u122 122),Z7301,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4959 u91 91) u112 112),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1470,(R Z5792 u120 120),Z1470,Z1470⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6878 u47 47) u111 111),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3388,Z7439,Z3388,Z3388⟩⟩,⟨⟨Z890,(R Z5183 u120 120),Z890,Z890⟩,⟨(R u65 Z1703 65),(R Z6110 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),(R Z7030 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3683,(R (R Z7620 u47 47) u111 111),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,Z7674,(R u65 Z26 65)⟩,⟨Z966,(R (R Z5236 u32 32) u96 96),Z966,Z966⟩,⟨Z1805,(R (R Z6222 u47 47) u111 111),Z1805,Z1805⟩,⟨(R u117 Z2748 117),(R Z7066 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z306,Z4190,(R Z7848 u64 64),Z306⟩,⟨Z1121,(R Z5413 u120 120),Z1121,Z1121⟩,⟨(R Z2001 u47 47),Z6534,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2944 121),Z7189,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4467 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1288,(R (R Z5619 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2237 u111 111),(R Z6778 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3205 u122 122),Z7358,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z722,Z5010,Z722,Z722⟩,⟨(R u14 Z1506 14),(R (R Z5839 u112 112) u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2607 u122 122),(R Z6916 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3498,(R Z7467 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3829,Z7710,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5281 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6298,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),(R Z7089 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4334 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1155,(R Z5455 u91 91),Z1155,Z1155⟩,⟨Z2039,(R Z6628 u64 64),Z2039,Z2039⟩,⟨(R u57 Z3013 57),(R (R Z7235 u47 47) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z607 14),Z4612,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R (R Z5635 u32 32) u96 96) u112 112),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u106 Z2284 106),Z6800,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3261 u111 111),Z7393,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z756 u111 111),Z5077,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1551 u78 78),Z5867,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2660,Z6938,Z2660,Z2660⟩,⟨Z3564,(R Z7488 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R (R Z7766 u47 47) u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),Z5332,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6358,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2846 117),(R (R (R Z7125 u47 47) u74 74) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4428 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1180,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1180,Z1180⟩,⟨(R u121 Z2121 121),(R (R (R Z6706 u47 47) u64 64) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3084,(R Z7282 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u14 Z653 14),Z4722,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1418,(R (R Z5651 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2351,Z6846,Z2351,Z2351⟩,⟨Z3341,Z7421,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5121 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6030 u74 74),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2690,Z6997,Z2690,Z2690⟩,⟨Z3596,Z7576,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4069 u32 32) u96 96),(R Z7817 u64 64),(R u65 Z212 65)⟩,⟨Z1100,(R Z5383 u112 112),Z1100,Z1100⟩,⟨(R u102 Z1963 102),Z6458,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2920 57),(R Z7159 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z512,(R (R Z4448 u32 32) u96 96),Z512,Z512⟩,⟨(R Z1231 u120 120),(R Z5571 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2193,(R Z6739 u74 74),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7305,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4966 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1474,(R Z5800 u112 112),Z1474,Z1474⟩,⟨(R Z2480 u64 64),(R Z6883 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3418,(R Z7443 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z899,Z5197,Z899,Z899⟩,⟨(R Z1736 u42 42),(R Z6130 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2728 53),(R Z7036 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,(R Z7626 u64 64),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34687 ok34687)
