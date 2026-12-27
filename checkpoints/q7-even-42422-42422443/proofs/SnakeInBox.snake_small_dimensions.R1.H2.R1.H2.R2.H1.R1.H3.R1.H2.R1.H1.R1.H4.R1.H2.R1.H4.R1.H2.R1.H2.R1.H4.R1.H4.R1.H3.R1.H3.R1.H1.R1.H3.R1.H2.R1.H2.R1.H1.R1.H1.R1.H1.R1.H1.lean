import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27244 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 11745452195) (lf 11677679662) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 1117005965339295822) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 118756785979406) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1135043453861691482) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 1044957169407819798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981044251920580612) (lf 95666437472300) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120639529) (lf 1144040757645852716) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 15234973722) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023655) (lf 103365233573926) (lf 2023655) (lf 2023655))) (node (node (lf 15033704600) (lf 113258758275150) (lf 15033704600) (lf 15033704600)) (node (lf 4228259873) (lf 8412634134196832010298) (lf 4228259873) (lf 4228259873)) (node (lf 123709890961569) (lf 7674512144379207122956) (lf 123709890961569) (lf 123709890961569)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3211601) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 126455917625396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 1026933972255146062) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 6789149498030877360148) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113809185431691) (lf 3506553) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538661834773) (lf 15033303136) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573325) (lf 1117019159479058534) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 107762474844186) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 810743599364210734) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559987) (lf 1035923578652622894) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048106303450790821912) (lf 15235055652) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136904835801273) (lf 103366441533496) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88253503491431971867082756) (lf 125353251864666) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 9298122885732774887482) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (lf 3162391))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 139650460008506) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 1144039658134208596) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194661) (lf 6493947550754970746902) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 138555109113976) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1022425976594284558) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 999902482107170848) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 1026919680013271092) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 9371954891426951331886) (lf 68723570860085) (lf 68723570860085)) (node (lf 1558312547387064394) (lf 12348842040) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 14020088513050675347516) (lf 14899707964) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15503515811) (lf 1144039658738401380) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878649892996) (lf 1135009369001164858) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 7674539167076483022862) (lf 1892455) (lf 1892455)) (lf 3375405))) (node (node (node (lf 1646725) (lf 3506533) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 125358150811726) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 1117010363386036310) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 96767089967126) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422724115) (lf 688135) (lf 3422724115) (lf 3422724115)) (node (lf 12819259559) (lf 1144026463994478636) (lf 12819259559) (lf 12819259559)) (node (lf 119311441748167) (lf 1022408384944848918) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 127554087092256) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214780943) (lf 112159112200268) (lf 2214780943) (lf 2214780943)) (node (lf 516143) (lf 98962086985780) (lf 516143) (lf 516143)) (node (lf 123160269340878) (lf 15235416144) (lf 123160269340878) (lf 123160269340878)) (node (lf 14093884496544902529086) (lf 118760544075846) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416524455) (lf 688172) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1026932871938129996) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 7010555459613533536270) (lf 62129454243941) (lf 62129454243941)) (lf 3473717)))) (node (node (node (node (lf 286731) (lf 3260741) (lf 286731) (lf 286731)) (node (lf 12550758539) (lf 11677859886) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 963883577471844430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129196200) (lf 14899331086) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624369291) (lf 3506545) (lf 13624369291) (lf 13624369291)) (node (lf 11289668610479358230546) (lf 136353804124246) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750412365) (lf 9371972933313251541088) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 7010483408616565243930) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 98966046916740) (lf 8926167084) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622809) (lf 8264979110216524578862) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 1022424878290599968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440164409) (lf 7969849220534656024624) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1335331) (lf 8926216276) (lf 1335331) (lf 1335331)) (node (lf 3825606689) (lf 9371864826031473524794) (lf 3825606689) (lf 3825606689)) (node (lf 8302034753247350751392) (lf 87970325725196) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994347) (lf 139650057355316) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535388872717) (lf 9371981930616901648462) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 96766955749396) (lf 1941675) (lf 1941675))) (node (node (lf 927820697673220230) (lf 3391869) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 126459138850916) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 9372063008604333998182) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 122060555894810) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 95666437783598) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 963865983809404974) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930391) (lf 936839988602601510) (lf 136904298930391) (lf 136904298930391)) (node (lf 9187586568371679461560) (lf 14765457464) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 810740302977712260) (lf 138546787336199) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55531042021443) (lf 102262098313274) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 81373390077966) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408159))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 13690945612) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 138546787516500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 84672461881366) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 360455) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 95663149137964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 15234875406) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131061) (lf 104464342564896) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107127819) (lf 1116991671687872519) (lf 6107127819) (lf 6107127819)) (node (lf 8389107757) (lf 1116988373153480750) (lf 8389107757) (lf 8389107757)) (node (lf 12765696388194831515674) (lf 16845865020) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104664395965) (lf 14765506622) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2751782949) (lf 1144040758115811430) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 927853679062138956) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 6493974567954688507918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359023))) (node (node (node (lf 1384601) (lf 3424615) (lf 1384601) (lf 1384601)) (node (lf 3288719377) (lf 138552290541646) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 123152819290202) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 999902481436082198) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 16577454231) (lf 1008923970718318636) (lf 16577454231) (lf 16577454231)) (node (lf 122610110881943) (lf 124809334931478) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 96768029491236) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228079639) (lf 1026932874152804428) (lf 4228079639) (lf 4228079639)) (node (lf 69823216705583) (lf 1144013269855010868) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 15235481688) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678910) (lf 118761215164496) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15637749925) (lf 15301640236) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 8486529206778466173004) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 96766553096206) (lf 66527500754985) (lf 66527500754985)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 102266661453876) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107553867) (lf 113257214591054) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 6493974571253223391252) (lf 892971) (lf 892971))) (node (node (lf 9887797105876965343236) (lf 3424627) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 15301640282) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 1135030259722092640) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 87971265249306) (lf 958563) (lf 958563))) (node (node (lf 10256777027746147745798) (lf 125351036813319) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 7600977388355065577518) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 1044959918857977888) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872496543863466033208) (lf 108863462883376) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3422871587) (lf 8926396500) (lf 3422871587) (lf 3422871587)) (node (lf 1441185969645944864) (lf 9371873833230728282170) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1013430876934635680) (lf 7674593209172499939340) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260685))) (node (node (node (lf 303109) (lf 3359063) (lf 303109) (lf 303109)) (node (lf 34637904994319) (lf 117660227125306) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 117655261069396) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 103364025614356) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 139653278580836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229322190992) (lf 1022407284762116108) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 127553684439066) (lf 2023635) (lf 2023635))) (node (node (lf 10268893333) (lf 95665028186117) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 9371909855430677545006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930377) (lf 936845487771353136) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 107764756545596) (lf 1040507) (lf 1040507))) (node (node (lf 1026919682362613892) (lf 1135030260460388448) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 97926681079912863791333380) (lf 8412724206189379584058) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 7010438366023221690382) (lf 134705812644005) (lf 134705812644005)) (lf 3178789))) (node (node (node (lf 79791760605869320014184452) (lf 3408225) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403384938639) (lf 13691125836) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 117655261102166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 7674566193072293806102) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 12080701492) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 98963563118636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308434414017740820) (lf 1022425976996937748) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564565) (lf 999913477223612448) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403070090) (lf 918836587491065914) (lf 10403070090) (lf 10403070090)) (node (lf 138551150198964) (lf 7527109350565335220276) (lf 138551150198964) (lf 138551150198964)) (node (lf 16913268957) (lf 1022431477910601798) (lf 16913268957) (lf 16913268957)) (node (lf 1139548161054572732) (lf 8560226106682844512324) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3288670245) (lf 139646903238768) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 112156226519116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 999887087736193038) (lf 128108608413863) (lf 128108608413863)) (lf 3522863))) (node (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 7583703081) (lf 15033172052) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 125351842578522) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 104463671476246) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 917511) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270038) (lf 7516930092) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122609976631495) (lf 15234940950) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114800375) (lf 104464611000356) (lf 17114800375) (lf 17114800375))) (node (node (lf 1288063580436086798) (lf 1117004866700378188) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 17114325179) (lf 8486529193584326639668) (lf 17114325179) (lf 17114325179)) (node (lf 193520556703776) (lf 1818723) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162371) (lf 14765719640) (lf 3162371) (lf 3162371))) (node (node (lf 1400875) (lf 16912449580) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 9371981929517390020684) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 103363622961166) (lf 66527500738601) (lf 66527500738601)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 117659824472116) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 8412724217184495861838) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 6493992585651732906004) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 3408249) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 16912449626) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 9371981942711529554020) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 999902481704517658) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 7516553223) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 927837188266770478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865689) (lf 1022421580024102948) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456441) (lf 14765391920) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8338730055520019054755) (lf 138547391594580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 963872580879171642) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 101164465455116) (lf 1876195) (lf 1876195)) (lf 3195157))) (node (node (node (lf 1351813) (lf 3490135) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 126456320278586) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 138546787336276) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056363) (lf 14765162516) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3408255) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 139653412798566) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839167571) (lf 1044959917515800588) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 999895885037305888) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 1135002772535476270) (lf 10805780629) (lf 10805780629)) (node (lf 4094124085) (lf 1135002771931217966) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454570648) (lf 11812167728) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2089211) (lf 999917877149237308) (lf 2089211) (lf 2089211))) (node (node (lf 10847144904496058220550) (lf 1117018060839911524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 918844288368394372) (lf 9371954898024021098554) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229092) (lf 82472901722126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162407))) (node (node (node (lf 1646727) (lf 3375461) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 13825114190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 1008923971792142422) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 999889287296352278) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 13825515598) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819308695) (lf 1008908577555300396) (lf 12819308695) (lf 12819308695)) (node (lf 12618104419557713788950) (lf 15234924564) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712114405) (lf 122060555943968) (lf 16712114405) (lf 16712114405))) (node (node (lf 102264984453258) (lf 102263507779642) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 7600977391653600460852) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 15235334214) (lf 140202833862871) (lf 140202833862871)) (node (lf 1720444884832141422) (lf 14899773508) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7046832169) (lf 12080021548) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 1144026463994544204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 90169483231246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309875))) (node (node (node (lf 9597722763) (lf 3506539) (lf 9597722763) (lf 9597722763)) (node (lf 97318457376912) (lf 16643981396) (lf 97318457376912) (lf 97318457376912)) (node (lf 131406606491791) (lf 1144040757645852762) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718415) (lf 999913476552523798) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 16912449543) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 125351842578476) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1022425977399590938) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 127554355527716) (lf 17114783975) (lf 17114783975))) (node (node (lf 794657) (lf 113258623828046) (lf 794657) (lf 794657)) (node (lf 4228358193) (lf 1144013269855240244) (lf 4228358193) (lf 4228358193)) (node (lf 123710025179345) (lf 7674485122781442850828) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 15571075176) (lf 3514795) (lf 3514795))) (node (node (lf 3020251147) (lf 112161863598126) (lf 3020251147) (lf 3020251147)) (node (lf 14564270279) (lf 9372062994310682837068) (lf 14564270279) (lf 14564270279)) (node (lf 136904835916005) (lf 104463134605326) (lf 136904835916005) (lf 136904835916005)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 12550791339) (lf 123156980039726) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 963883575995449422) (lf 14564335817) (lf 14564335817)) (node (lf 1117020816129425576) (lf 122060555796494) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 125358687682646) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125265038) (lf 8486529217773582450784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 14899396630) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182981059645284720644) (lf 98964972404780) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511308765289616048152) (lf 139646433361964) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571222) (lf 16845586458) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023639) (lf 999900284157624368) (lf 2023639) (lf 2023639))) (node (node (lf 15033704592) (lf 1135020364721520718) (lf 15033704592) (lf 15033704592)) (node (lf 4094107697) (lf 918836586081779770) (lf 4094107697) (lf 4094107697)) (node (lf 123709890896033) (lf 81373255860236) (lf 123709890896033) (lf 123709890896033)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 12080513076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9371972923417646891086) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 91269397528596) (lf 1958125) (lf 1958125))) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 29140480991253) (lf 136354475212896) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573321) (lf 1135033558256975974) (lf 123709085573321) (lf 123709085573321)) (node (lf 111830139851395718072385586) (lf 999913476820959258) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 918829990421299246) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559979) (lf 95665028497454) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048137830297584074776) (lf 1022413883576811558) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933528) (lf 104465953177656) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414894044026257412) (lf 126452763508826) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14161633475) (lf 9371909862027747311674) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 118756651761676) (lf 57731139018789) (lf 57731139018789)) (lf 3277079))) (node (node (node (lf 581639) (lf 3391835) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 113263388508236) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 1117019159478976596) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 7010456384819777716246) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 95666437472263) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 139654620758136) (lf 134702591025301) (lf 134702591025301)) (node (lf 117661905731730) (lf 936826794463068174) (lf 117661905731730) (lf 117661905731730)) (node (lf 8389599349) (lf 103364830920736) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 1026919677798285319) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 1026916380069101614) (lf 68723570860077) (lf 68723570860077)) (node (lf 1558312547387064346) (lf 15235219512) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1711436586065756220) (lf 127555966140476) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 15503581351) (lf 126452763590758) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1144016568390123578) (lf 1630279) (lf 1630279)) (node (lf 65427989127207) (lf 990876589946519566) (lf 65427989127207) (lf 65427989127207)) (lf 3440941))) (node (node (node (lf 1253521) (lf 3539301) (lf 1253521) (lf 1253521)) (node (lf 3288719405) (lf 126457662455886) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 1135024762163953750) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 999900282412793878) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 14362001415) (lf 3422773267) (lf 3422773267)) (node (lf 12819259543) (lf 1008919572671741996) (lf 12819259543) (lf 12819259543)) (node (lf 119311441748119) (lf 1022425977131155478) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 6936768495413189017636) (lf 2023543) (lf 2023543))) (node (node (lf 4228128791) (lf 963882479369502796) (lf 4228128791) (lf 4228128791)) (node (lf 8523341871) (lf 1026919677798547508) (lf 8523341871) (lf 8523341871)) (node (lf 139653010940118) (lf 124809335472216) (lf 139653010940118) (lf 139653010940118)) (node (lf 140204310257855) (lf 14899789894) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15637749927) (lf 14362001452) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1135019264605634636) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 7674638246268285353998) (lf 66527500755045) (lf 66527500755045)) (lf 3277113)))) (node (node (node (node (lf 548875) (lf 3342661) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 136351119769646) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9298122896727891165262) (lf 1663051) (lf 1663051)) (node (lf 1117020815994978472) (lf 127552879132686) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482931) (lf 138552827412566) (lf 1482931) (lf 1482931)) (node (lf 62127843434573) (lf 1035951067114553440) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 7674566195271317061658) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 98966248267908) (lf 117656670355500) (lf 98966248267908) (lf 98966248267908)) (node (lf 136901614280873) (lf 837765195719196718) (lf 136901614280873) (lf 136901614280873)) (node (lf 1777753) (lf 1022425977802244128) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 8560145030894435418160) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 125353251864660) (lf 2617548835) (lf 2617548835)) (node (lf 11806195463340117327904) (lf 927843785336537146) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1013431976714764448) (lf 6493992581253686394892) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 26941189349391) (lf 112162668904506) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531386436) (lf 1117005965339525198) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958115) (lf 101165002326036) (lf 1958115) (lf 1958115))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 15301738596) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008921229322191048) (lf 1135043453861691504) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007251) (lf 14765211674) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 95666437832750) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 963865985285799982) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509721) (lf 1044959919260631078) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531562716496056) (lf 14899675192) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1026913085091496068) (lf 139646433181703) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55531042054213) (lf 1116994970223067194) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 5682272792713718054926) (lf 130307766132933) (lf 130307766132933)) (lf 3522847))) (node (node (node (lf 1630343) (lf 3539291) (lf 1630343) (lf 1630343)) (node (lf 96218744414351) (lf 123158993305676) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 1135043453861691476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 6493974572352735019030) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 11678031918) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 95663551791148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 16845488142) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 107762877497376) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107389979) (lf 1135006071070359604) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 1135002771931398190) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 936853182742134846) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104127525053) (lf 14899724350) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3288670247) (lf 1144040757645852679) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 8412643151291691417676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 7010483402019495477262) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408175))) (node (node (node (lf 1646745) (lf 3457383) (lf 1646745) (lf 1646745)) (node (lf 7583703087) (lf 139651802185806) (lf 7583703087) (lf 7583703087)) (node (lf 131406606508239) (lf 1135030259721961562) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449927727) (lf 103364159832086) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 15301910628) (lf 14161191059) (lf 14161191059)) (node (lf 16577257623) (lf 1026938369496236076) (lf 16577257623) (lf 16577257623)) (node (lf 135804250415303) (lf 124809469149206) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 101166076067876) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228079631) (lf 1035940073407561804) (lf 4228079631) (lf 4228079631)) (node (lf 8523341883) (lf 98963563429940) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 15235530972) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555360443547838) (lf 14765654096) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12416589993) (lf 15435874348) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 9150611993433217990732) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 999900281875922958) (lf 66528037642341) (lf 66528037642341)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 112162266251316) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214667) (lf 1117005965339344974) (lf 5302214667) (lf 5302214667)) (node (lf 909411) (lf 6789122476433113088020) (lf 909411) (lf 909411))) (node (node (lf 9887797121270329483268) (lf 3539315) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1532083) (lf 15435874394) (lf 1532083) (lf 1532083)) (node (lf 62127843418129) (lf 1144037459111051360) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 999895884634652698) (lf 958547) (lf 958547))) (node (node (lf 118207768879251) (lf 126452763508780) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064487963) (lf 918829989012013102) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526963769431) (lf 15235022880) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543862660726840) (lf 114361021104176) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 87650737709102135901454371) (lf 7516880903) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1441185969377509408) (lf 1026922976333430842) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 827491) (lf 7674638245168773726220) (lf 827491) (lf 827491)) (lf 3293453))) (node (node (node (lf 565253) (lf 3408215) (lf 565253) (lf 565253)) (node (lf 34637770711055) (lf 12482986042) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849541) (lf 1117010363385823316) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859787) (lf 104463537258516) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 3539325) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025196665124454420) (lf 15435956326) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008921229322158224) (lf 1022418279878557708) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023603) (lf 6493992592248802672672) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 95666438012974) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 1008901980485795886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 1044959919931719728) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007707) (lf 108864268189756) (lf 1007707) (lf 1007707))) (node (node (lf 1368103) (lf 1035953267547095140) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8486511182484352008250) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 7305586271203111387150) (lf 128108474179749) (lf 128108474179749)) (lf 3195173))) (node (node (node (lf 1187975) (lf 3473761) (lf 1187975) (lf 1187975)) (node (lf 131404458745999) (lf 136353133035596) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 1117010363385856086) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 990879889018322966) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 12483338298) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 927843783054671916) (lf 12819308723) (lf 12819308723)) (node (lf 1761367) (lf 936830092997951508) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 114359947362336) (lf 7852564533) (lf 7852564533))) (node (node (lf 12483518610) (lf 102263507550266) (lf 12483518610) (lf 12483518610)) (node (lf 138551150198964) (lf 837768492375031860) (lf 138551150198964) (lf 138551150198964)) (node (lf 16913244364) (lf 1022435875957178438) (lf 16913244364) (lf 16913244364)) (node (lf 1139548160517701820) (lf 114362363281476) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825541157) (lf 139646433361927) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 1008918473160163404) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 87970459942926) (lf 131407143297191) (lf 131407143297191)) (lf 3309873))) (node (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 91882494582086001678942224) (lf 15301640276) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439694991) (lf 126451354222682) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718439) (lf 999906879482658838) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 16644087928) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675349635222) (lf 123152819290156) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122609976631447) (lf 16845553686) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130791) (lf 990899681167441956) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 1135019265209892940) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 1026919678603984948) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212121) (lf 1859806) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227907) (lf 14899937368) (lf 3227907) (lf 3227907))) (node (node (lf 3154485291) (lf 17046683692) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1117004865827897420) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 7674701296663068655630) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 12080332852) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980291) (lf 1008919573745631310) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 7231862348601457147924) (lf 811083) (lf 811083))) (node (node (lf 112159850864772) (lf 3424633) (lf 112159850864772) (lf 112159850864772)) (node (lf 12550824083) (lf 17046683738) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 1135032458745348196) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 103364428267546) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 136348368306220) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 9150512897748741242926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297584173128) (lf 1022424878559035428) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905641238745) (lf 14899609648) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1351717) (lf 139646903238740) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8265105217603160948794) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 103363488743436) (lf 1892579) (lf 1892579)) (lf 3227925))) (node (node (node (lf 1613957) (lf 3178841) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122137102) (lf 12483166266) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960662733) (lf 123152819290196) (lf 130306960662733) (lf 130306960662733)) (node (lf 1663147) (lf 14899380244) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 16643981424) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 15234859020) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 96767761055776) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 918833288956182580) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 1144009971320176686) (lf 4094124077) (lf 4094124077)) (node (lf 1117012018962432152) (lf 16845766704) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056379) (lf 118759872987196) (lf 2056379) (lf 2056379))) (node (node (lf 10847144907794660253702) (lf 1117018059967332359) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8412634141899923931268) (lf 1026922977138868282) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 5903651735997144842254) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211559))) (node (node (node (lf 1187973) (lf 3391845) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651726) (lf 117661569302606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551622) (lf 9298167937122211463254) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 138554371768524) (lf 7305658333195195957270) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1204243) (lf 13825531982) (lf 1204243) (lf 1204243)) (node (lf 16577454265) (lf 102262098051116) (lf 16577454265) (lf 16577454265)) (node (lf 103367511405016791359471638) (lf 16845537300) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114357) (lf 14765260832) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214813719) (lf 1116994971095728186) (lf 2214813719) (lf 2214813719)) (node (lf 4228341807) (lf 8412634130898297126964) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862863) (lf 1022435876628267088) (lf 140202833862863) (lf 140202833862863)) (node (lf 14093884496544902529086) (lf 127556503011396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7046897705) (lf 12482723884) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 963882476483821644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 7305658328797149446158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375413))) (node (node (node (lf 10403029131) (lf 3539307) (lf 10403029131) (lf 10403029131)) (node (lf 11879694480) (lf 16912449620) (lf 11879694480) (lf 11879694480)) (node (lf 8781650092566125297862) (lf 136347495825498) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718383) (lf 114359276273686) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801122323) (lf 17046683653) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825639465) (lf 1144039658134208556) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068439) (lf 1022431474957811738) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783959) (lf 8560081975002093977638) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509830169) (lf 113258623877198) (lf 6509830169) (lf 6509830169)) (node (lf 4228358177) (lf 7600977394952135344186) (lf 4228358177) (lf 4228358177)) (node (lf 123710025179297) (lf 5903624713299868942348) (lf 123710025179297) (lf 123710025179297)) (lf 3547567)) (node (node (lf 3959808043) (lf 113261375242286) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 9372081008709192351820) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 107761669537806) (lf 136904835915977) (lf 136904835915977)) (lf 3473729))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 11745452171) (lf 125356003328046) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 8412679181188222074958) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 14765113358) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092016033906830) (lf 1026943867859796064) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 127553416003606) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83572884127876) (lf 102263507337260) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622837) (lf 1135043453861691436) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 1022407286104293408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 101166881374256) (lf 2039929) (lf 2039929))) (node (node (lf 123156108083344) (lf 1144027563506122759) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094107681) (lf 9150503897146556252218) (lf 4094107681) (lf 4094107681)) (node (lf 123709622460577) (lf 999881590043754508) (lf 123709622460577) (lf 123709622460577)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3260753) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 9150621001731984375886) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941731) (lf 7674638249566820237332) (lf 1941731) (lf 1941731))) (node (node (lf 113811198697611) (lf 3219847) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538930286629) (lf 138553498501216) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085573265) (lf 1144040757645934694) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023669) (lf 114359544709146) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 927837189676056622) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 1116988373153251374) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297449857048) (lf 1022421580158320678) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521933496) (lf 107764488110136) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414894044227608580) (lf 8926396506) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 1008908577555562554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 14765096972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408153))) (node (node (node (lf 1171591) (lf 3440987) (lf 1171591) (lf 1171591)) (node (lf 105015240155279) (lf 13690896460) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 1135033558256894036) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 7674539171474529533974) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 360453) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 139654889193596) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 1022431474152505358) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131109) (lf 990896382364074016) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 98964972896308) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 9298194936729743179822) (lf 4094074925) (lf 4094074925)) (node (lf 1558312547386998810) (lf 16845832248) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1711436586065690684) (lf 107764890763326) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8486285992611741450374) (lf 1117019160351539302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 9372062984415078187066) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273252903) (lf 999883789201260558) (lf 57731273252903) (lf 57731273252903)) (lf 3457325))) (node (node (node (lf 1384593) (lf 3359079) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 13825343566) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609573945543) (lf 1144031961552912470) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584210991) (lf 101165136543766) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 1089626) (lf 10134659219) (lf 10134659219)) (node (lf 12013854871) (lf 1117005965339246636) (lf 12013854871) (lf 12013854871)) (node (lf 122610110881991) (lf 1022431474689376278) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817079) (lf 7674638258362913259556) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228128783) (lf 112159112249420) (lf 4228128783) (lf 4228128783)) (node (lf 1040447) (lf 98963563380788) (lf 1040447) (lf 1040447)) (node (lf 139653010940110) (lf 124809469689944) (lf 139653010940110) (lf 139653010940110)) (node (lf 140203773386943) (lf 127556637229126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879653541) (lf 737324) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1144026463994593356) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 999895883829346318) (lf 57731273498665) (lf 57731273498665)) (lf 3309881)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 138550143057966) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 1008919572671840334) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 5903633724897170210836) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 139652339056726) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192783) (lf 9298194964217533874272) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 990879889286758426) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 8926216236) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 9297996778346138517550) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332287348821) (lf 1022435873407041568) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164312) (lf 104465416306736) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2885984291) (lf 126452763508820) (lf 2885984291) (lf 2885984291)) (node (lf 1441185969646010416) (lf 9150512904345811009594) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1013431976714698912) (lf 7674584201973245181964) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195149))) (node (node (node (lf 106501) (lf 3473749) (lf 106501) (lf 106501)) (node (lf 34637904994343) (lf 113262180548666) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124496039062568972) (lf 1144027563506401358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056431) (lf 999902481301864468) (lf 2056431) (lf 2056431))) (node (node (lf 927837190414786694) (lf 3441021) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 64324987297813) (lf 136354743648356) (lf 64324987297813) (lf 64324987297813)) (node (lf 8265082710607389065360) (lf 1144052852273938544) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007219) (lf 1044957169676255258) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 1008901982968873006) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 9150548926545760272430) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043081) (lf 15235072038) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121530463204868280) (lf 999903583497863228) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8412526037914533249156) (lf 123154228707424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 1135009369000984634) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 5903633721598635327502) (lf 130307766132901) (lf 130307766132901)) (lf 3359011))) (node (node (node (lf 335889) (lf 3318163) (lf 335889) (lf 335889)) (node (lf 105015105904783) (lf 125358016593996) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 1008923970718351446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 6789122477532624715798) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 11678048302) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 1008901980485435436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623812) (lf 1022401787740766228) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566549) (lf 108862389141536) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707987) (lf 1144013269854748677) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100906021045) (lf 1144009971320356910) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553499295948) (lf 1044959920871243838) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703836) (lf 127556100358206) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825541159) (lf 1144040758250029158) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 927853680941187148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 7674566188674247294990) (lf 131407277777095) (lf 131407277777095)) (lf 3440943))) (node (node (node (lf 1646761) (lf 3506535) (lf 1646761) (lf 1646761)) (node (lf 3288702993) (lf 14362001492) (lf 3288702993) (lf 3288702993)) (node (lf 122609573945487) (lf 1144037459110920282) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735119) (lf 990896381692985366) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (node (lf 855785096216887446) (lf 1117010363385823276) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441649815) (lf 138003608682518) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 999902482375606308) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228046863) (lf 112159112429644) (lf 4228046863) (lf 4228046863)) (node (lf 8523341871) (lf 9298167918430513791028) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 1859804) (lf 193520556769360) (lf 193520556769360)) (node (lf 1148555359906676926) (lf 14899871824) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15637815465) (lf 917548) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 9371972922318135263308) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 101164599672846) (lf 62129454227497) (lf 62129454227497)) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 113261777895476) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521091) (lf 1135020364117262414) (lf 6107521091) (lf 6107521091)) (node (lf 1007727) (lf 999887088138846228) (lf 1007727) (lf 1007727))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466531) (lf 917594) (lf 1466531) (lf 1466531)) (node (lf 62128917192721) (lf 9298276029010826690656) (lf 62128917192721) (lf 62128917192721)) (node (lf 958515) (lf 96767358402586) (lf 958515) (lf 958515))) (node (node (lf 14429659287) (lf 126450682658823) (lf 14429659287) (lf 14429659287)) (node (lf 33539064422427) (lf 7896134300734210031662) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769429) (lf 16845635616) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496542763149099064) (lf 118759067680816) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11208532131) (lf 136348368306260) (lf 11208532131) (lf 11208532131)) (node (lf 1441184869865881632) (lf 102262098264122) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 843875) (lf 96766418878476) (lf 843875) (lf 843875)) (lf 3326221))) (node (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 123157785346106) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849485) (lf 7516930132) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859755) (lf 107762072190996) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 3359103) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447603) (lf 136354877866086) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229187940496) (lf 1022431474018287628) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056419) (lf 90170691190816) (lf 2056419) (lf 2056419))) (node (node (lf 12416393367) (lf 95665028186119) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 95665028546606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 11811971120) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007675) (lf 990906279847919676) (lf 1007675) (lf 1007675))) (node (node (lf 56628003282983) (lf 125353251962980) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907840311491) (lf 1008908578629353530) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705543946405) (lf 990874390923231246) (lf 134705543946405) (lf 134705543946405)) (lf 3260709))) (node (node (node (lf 1253511) (lf 3490145) (lf 1253511) (lf 1253511)) (node (lf 7010555477762724118670) (lf 138552156323916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139655) (lf 1135024762163773526) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 999887088273063958) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 13690830853) (lf 14027071633) (lf 14027071633)) (node (lf 12416606359) (lf 102260219002924) (lf 12416606359) (lf 12416606359)) (node (lf 48934106488855) (lf 1022431474555158548) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 999917875270189088) (lf 7852433461) (lf 7852433461))) (node (node (lf 12483518602) (lf 1008908580038639674) (lf 12483518602) (lf 12483518602)) (node (lf 16912982202) (lf 8412553066105004310580) (lf 16912982202) (lf 16912982202)) (node (lf 138553499295948) (lf 124809469542470) (lf 138553499295948) (lf 138553499295948)) (node (lf 9335178535360133824700) (lf 118760409858116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7046766629) (lf 1135043454465704056) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 1117004865827668044) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 6493992582353198022670) (lf 135805189808295) (lf 135805189808295)) (lf 3227955))) (node (node (node (lf 1812045835) (lf 3391851) (lf 1812045835) (lf 1812045835)) (node (lf 97318457376912) (lf 15435874388) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609439662223) (lf 1117019159478976602) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911055) (lf 107762206408726) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 16643981319) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287171734) (lf 1135030259721961516) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 118211661586583) (lf 1022408385213284378) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 14765293604) (lf 16712130775) (lf 16712130775))) (node (node (lf 270361) (lf 1144026463994478597) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 9150611980239078457396) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212113) (lf 2056414) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293443) (lf 1818844) (lf 3293443) (lf 3293443))) (node (node (lf 3020251171) (lf 98967723868206) (lf 3020251171) (lf 3020251171)) (node (lf 13490512069) (lf 1144026463994773580) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 990896381156114446) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 123157382692916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 9298167932724164952142) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 990882087907393556) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 1144039658134306916) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811091) (lf 999903581216161818) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 138547391594540) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 9371873826633658515502) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103971162662587912732344344) (lf 936838889090973732) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238713) (lf 127555160834096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894308389) (lf 117656670568534) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 963872582355566650) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 7674701295563557027852) (lf 1859779) (lf 1859779)) (lf 3277077))) (node (node (node (lf 122887) (lf 3211609) (lf 122887) (lf 122887)) (node (lf 105015240155307) (lf 136351925076026) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510062301325) (lf 125351842578516) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023323630321834) (lf 127553281785876) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 16912449648) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 1022398488803180558) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 999900283083882528) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 98964972666932) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 1008901981559586862) (lf 8389107771) (lf 8389107771)) (node (lf 9150593986187843141784) (lf 936849884207251512) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072701) (lf 122060556173372) (lf 2072701) (lf 2072701))) (node (node (lf 11745419427) (lf 1135032459349426276) (lf 11745419427) (lf 11745419427)) (node (lf 1026930679425286276) (lf 9150611983537613340730) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 6493947546356924235790) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227943))) (node (node (node (lf 1253509) (lf 3424613) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715618958) (lf 13825163342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364581849158054887438) (lf 9371972927815693402198) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1957999) (lf 999890386807996438) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 688133) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 1144016568389681196) (lf 12416508055) (lf 12416508055)) (node (lf 12618104419007622332438) (lf 1022405086409916438) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 1044957170078908448) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214813711) (lf 1135009369605242938) (lf 2214813711) (lf 2214813711)) (node (lf 516155) (lf 918833287546896436) (lf 516155) (lf 516155)) (node (lf 140202699579599) (lf 124809469624400) (lf 140202699579599) (lf 140202699579599)) (node (lf 1720444884832141374) (lf 8560226107782356140102) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11342766245) (lf 13690830892) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 9298122895628379537484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 7674593210272011567118) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391797))) (node (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 97318457376912) (lf 17046683732) (lf 97318457376912) (lf 97318457376912)) (node (lf 8191291231262545068174) (lf 138546787516506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 122060555862038) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801155093) (lf 17046741118) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 126451354222636) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 1022435873004388378) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089207) (lf 96768163708966) (lf 2089207) (lf 2089207))) (node (node (lf 10805772432) (lf 1026933973664432206) (lf 10805772432) (lf 10805772432)) (node (lf 4228325425) (lf 918836584202731578) (lf 4228325425) (lf 4228325425)) (node (lf 123710025113761) (lf 6051198665889813790732) (lf 123710025113761) (lf 123710025113761)) (lf 3383707)) (node (node (lf 3959775267) (lf 11677630510) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 1008919572671791182) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 108861181181966) (lf 136904835899593) (lf 136904835899593)) (lf 3506497))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 126455514972206) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 8486466157483194499150) (lf 15638143177) (lf 15638143177)) (node (lf 9150634525732254580904) (lf 1044957168870948878) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 3959840787) (lf 14362214486) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 9298185957018279116896) (lf 1712209) (lf 1712209)) (node (lf 111225344864161882050265136) (lf 6493974574551758274586) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 810731505810817156) (lf 112155286667271) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622825) (lf 810743597954924590) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 1022408385615937568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295481) (lf 103365904662576) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 123156108083344) (lf 117656670355540) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094042145) (lf 9298077849736501100602) (lf 4094042145) (lf 4094042145)) (node (lf 1013431976714764496) (lf 82472767504396) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293449))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 26941189349415) (lf 138550545711156) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 9298194954321929224270) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 8560081965106489327636) (lf 1941707) (lf 1941707))) (node (node (lf 783705509597364358) (lf 3375485) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286613) (lf 139653010145376) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085556937) (lf 9298276032309361573990) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056437) (lf 118757591285786) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 927837185984806919) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648939) (lf 1135002771931168814) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622509769) (lf 1022425978204897318) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521802424) (lf 118759604551736) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 125906229436579) (lf 138546787336197) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1026922976333479994) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 14899314700) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359007))) (node (node (node (lf 1237127) (lf 3473755) (lf 1237127) (lf 1237127)) (node (lf 131404458762415) (lf 117661435084876) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132676) (lf 136347495825492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 990876590483390486) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 1089580) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 810743593928343596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369429) (lf 1044959917650018318) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131093) (lf 999903581618815008) (lf 8121131093) (lf 8121131093))) (node (node (lf 6107127827) (lf 98963563118599) (lf 6107127827) (lf 6107127827)) (node (lf 8389107765) (lf 9371981913024715604014) (lf 8389107765) (lf 8389107765)) (node (lf 12765696388194831515674) (lf 15235252284) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675347516) (lf 122060556189758) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1384489) (lf 1135033558861054054) (lf 1384489) (lf 1384489)) (node (lf 56630151012419) (lf 9372080998813587701818) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563847118798918) (lf 84671925010446) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522861))) (node (node (node (lf 1646737) (lf 3408231) (lf 1646737) (lf 1646737)) (node (lf 3288719401) (lf 136353267253326) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967751) (lf 9298276023513268551766) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 7674692293861860409366) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 15033475168) (lf 10403094675) (lf 10403094675)) (node (lf 12819161239) (lf 136347495596076) (lf 12819161239) (lf 12819161239)) (node (lf 135804653084887) (lf 1022435872735952918) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147495) (lf 8560081973902582349860) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127759) (lf 1008918475643289676) (lf 1812127759) (lf 1812127759)) (node (lf 4228341807) (lf 1116991671688134708) (lf 4228341807) (lf 4228341807)) (node (lf 1144037465621446862) (lf 1044959922616074328) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1148555360443678942) (lf 990910679236673616) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416524453) (lf 15033172012) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 8412724216084984234060) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 8560081961807954444302) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 139649654702126) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107537483) (lf 1035941170838716494) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 6789077440436839301140) (lf 893003) (lf 893003))) (node (node (lf 9887652990688889487364) (lf 3391859) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 15033172058) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434513) (lf 9371981940512506298464) (lf 62127843434513) (lf 62127843434513)) (node (lf 1007733) (lf 999887088541499418) (lf 1007733) (lf 1007733))) (node (node (lf 5838675991) (lf 125353251864620) (lf 5838675991) (lf 5838675991)) (node (lf 1116994424494424216) (lf 9371783754641110941742) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426882133) (lf 124809335013408) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164280) (lf 107763951239216) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422855203) (lf 7516880901) (lf 3422855203) (lf 3422855203)) (node (lf 1441185969646010400) (lf 9298086856935755857978) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1013431976446263456) (lf 90169349013516) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244301))) (node (node (node (lf 172037) (lf 3490133) (lf 172037) (lf 172037)) (node (lf 26941189316623) (lf 12482936890) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301387) (lf 9298276019115222040654) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958091) (lf 8560136008302017871892) (lf 1958091) (lf 1958091))) (node (node (lf 927837190347636870) (lf 3473789) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025198314593337380) (lf 138553766936676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 1022398488668962828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 14899429402) (lf 2023651) (lf 2023651))) (node (node (lf 84628054252200188107210772) (lf 1026916381478387758) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 9298122879135705120814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043033) (lf 936845486160740400) (lf 136903762043033) (lf 136903762043033)) (node (lf 1024123) (lf 104466221613116) (lf 1024123) (lf 1024123))) (node (node (lf 1026919682161262724) (lf 1135030260326170720) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 1144016568389943354) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 6493929531958414721038) (lf 134705812644037) (lf 134705812644037)) (lf 3424547))) (node (node (node (lf 598041) (lf 3375457) (lf 598041) (lf 598041)) (node (lf 105015105872015) (lf 126457528238156) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 1035945568885227606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 7010483406417541988374) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 12080685108) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 1144009971319816236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063486623764) (lf 1022413882368851988) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566517) (lf 990906277968871456) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707979) (lf 1144013269854748679) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685099188) (lf 9298276001523035996206) (lf 12685099188) (lf 12685099188)) (node (lf 15034196172) (lf 15235317828) (lf 15034196172) (lf 15034196172)) (node (lf 1139548161054703804) (lf 108864805060676) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7046766631) (lf 138547391594608) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 963882476215369804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 990879888481452046) (lf 131407277777063) (lf 131407277777063)) (lf 3457327))) (node (node (node (lf 7379454317793767374980) (lf 3260777) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 737364) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 1035953265466703962) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735087) (lf 999903580947726358) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 1089648) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270054) (lf 1135024762163740716) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804250415255) (lf 1044959918186889238) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 103365099356196) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288063580436119566) (lf 112157702848519) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 12819325103) (lf 9371954894725486215220) (lf 12819325103) (lf 12819325103)) (node (lf 193520556769312) (lf 2056412) (lf 193520556769312) (lf 193520556769312)) (node (lf 9408965512754617893054) (lf 127557308317776) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15637881001) (lf 16643981356) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 9150621000632472748108) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 999902480899211278) (lf 66527500738633) (lf 66527500738633)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 12080283700) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521035) (lf 1144027563506221134) (lf 6107521035) (lf 6107521035)) (node (lf 909387) (lf 87970862596116) (lf 909387) (lf 909387))) (node (node (lf 79174300680324) (lf 3375481) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466515) (lf 16643981402) (lf 1466515) (lf 1466515)) (node (lf 101553310987325458780586000) (lf 9372081019704308629600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 101165404979226) (lf 974947) (lf 974947))) (node (node (lf 14429642899) (lf 8926396460) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 927837186790375470) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 1022408385884373028) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456473) (lf 1044956071641022512) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013838499) (lf 136347495596039) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1116994970223018042) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 7674674273965792755724) (lf 811043) (lf 811043)) (lf 3178773))) (node (node (node (lf 1220741) (lf 3473751) (lf 1220741) (lf 1220741)) (node (lf 91277957880799342247591950) (lf 125356808634426) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301381) (lf 136347495645268) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056395) (lf 114359142055956) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 3383707) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 138553901154406) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1022435872064864268) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 91270202834976) (lf 2056403) (lf 2056403))) (node (node (lf 14563877015) (lf 1116988374025961518) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 1116988373153300526) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 15235153968) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 114361826410556) (lf 2072827) (lf 2072827))) (node (node (lf 10846892702916925472774) (lf 125351842578439) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 125907840344261) (lf 9298167921729048674362) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 999881590177972238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309861))) (node (node (node (lf 1384583) (lf 3514795) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651750) (lf 139651667968076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523139599) (lf 1144031961552732246) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676941) (lf 87970996813846) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 13690830855) (lf 14027202705) (lf 14027202705)) (node (lf 12819308711) (lf 963872580610506796) (lf 12819308711) (lf 12819308711)) (node (lf 12618104419557713788998) (lf 1022435872601735188) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980582645) (lf 118757993938976) (lf 16980582645) (lf 16980582645))) (node (node (lf 102264984453258) (lf 102262098051077) (lf 102264984453258) (lf 102264984453258)) (node (lf 16912982196) (lf 9371783757939645825076) (lf 16912982196) (lf 16912982196)) (node (lf 123710025162959) (lf 1044959921408114758) (lf 123710025162959) (lf 123710025162959)) (node (lf 2089087) (lf 14765555780) (lf 2089087) (lf 2089087))) (node (node (lf 3825606697) (lf 11677319212) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 1135019264605585484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 7674584203072756809742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277107))) (node (node (node (lf 5033271307) (lf 3457387) (lf 5033271307) (lf 5033271307)) (node (lf 11879694504) (lf 917588) (lf 11879694504) (lf 11879694504)) (node (lf 131405532684431) (lf 1135033558256894042) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 999907978994302998) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 16912523388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989973884518550) (lf 1144037459110920236) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804653068487) (lf 1022413882771505178) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040055) (lf 14899511332) (lf 2040055) (lf 2040055))) (node (node (lf 270353) (lf 1144026463994478599) (lf 270353) (lf 270353)) (node (lf 139650796044462) (lf 9298185932829023305780) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025212065) (lf 15571116136) (lf 123710025212065) (lf 123710025212065)) (node (lf 3416479) (lf 15571058792) (lf 3416479) (lf 3416479))) (node (node (lf 3959791659) (lf 102266258800686) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 9298276018015710412876) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205487591464) (lf 999903580410855438) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3408193)))) (node (node (node (node (lf 1335435) (lf 3490127) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 125356405981236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198019) (lf 9371954909019137376334) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 90169885884436) (lf 614443) (lf 614443))) (node (node (lf 5301985295) (lf 3473785) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579237) (lf 126458870415456) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858317001) (lf 9372063007504822370404) (lf 114912858317001) (lf 114912858317001)) (node (lf 811059) (lf 104463939911706) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 139646432804871) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 1008901980485746734) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297584173080) (lf 1044959919126413348) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 136905641107641) (lf 999902483717783608) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 55528894341157) (lf 1144031961552699399) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 9150548933142830039098) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 107761535320076) (lf 1859747) (lf 1859747)) (lf 3293461))) (node (node (node (lf 188423) (lf 3277145) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 138550948364346) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 1117018059967332436) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 5903651740395191353366) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 134702859493557) (lf 17046683760) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134467) (lf 1022408384407977998) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 101165807632416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 98961684070407) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 9298167915131978907694) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867454455960) (lf 1044959920468590648) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1711436586065756268) (lf 14765490236) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 127005338427555) (lf 1144039658604183652) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878448541828) (lf 9371981919621785370682) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 7010456380421731205134) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309863))) (node (node (node (lf 1384581) (lf 3457381) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 123159127523406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551566) (lf 9371981935014948159574) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211047) (lf 999895884366217238) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 1089620) (lf 1812111379) (lf 1812111379)) (node (lf 16577405079) (lf 1117004865827602476) (lf 16577405079) (lf 16577405079)) (node (lf 122610110882003) (lf 1022407285433204758) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549813) (lf 14899478560) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228128795) (lf 927853682350473292) (lf 4228128795) (lf 4228128795)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 1144037465621446862) (lf 1044959922079203408) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1720444884832075838) (lf 114362497499206) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11879653543) (lf 13825065004) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1008918473160212556) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 91268994875406) (lf 1908841) (lf 1908841)) (lf 3424565))) (node (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 11879645328) (lf 14362034262) (lf 11879645328) (lf 11879645328)) (node (lf 8781587041621250719886) (lf 139646433362010) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856913489) (lf 14765178902) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182836929063844724740) (lf 17046683655) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639541) (lf 1135033558256893996) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 138003608715290) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 101166210285606) (lf 16577781975) (lf 16577781975))) (node (node (lf 123156108083344) (lf 113258624057422) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325409) (lf 918836584605384762) (lf 4228325409) (lf 4228325409)) (node (lf 123709890961617) (lf 7231790286609372577804) (lf 123709890961617) (lf 123709890961617)) (lf 3178761)) (node (node (lf 3959775243) (lf 117659421818926) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 113257214541902) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 114358739402766) (lf 136904835899561) (lf 136904835899561)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p27244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c3f350cf91661ffc1c650418e5e41043a050a78996429a866c4e10d7d432e0d98256a18f067c86350c985060aba42fc2af10be221c3f050c78da6164c326826303e60d142d3821d10ba22743e150bf8db642fa862c7cf0fd9430e2ab858ea183027c4c150bf806e00e414590be8f9322dc3e450bf860a0b3285ec5a31aed42ee0e48d2aa147428c02850b980b6017c13a50b79f721fd285acff3085521a637a85290e45206e434889d103542ce14982eea16305e476f50af910e217a3c1c8950f06014224dc49b2123424402850ad90ba227445650ab848207123d0c8a30f4142a6299806ea13304fc84c488f9156223c35150a78a4a0404852c83d0f3322943cc452587d61492851c78d0f0142861ed8484a13f011c02482f6a13b1b4c448c89d11221a8a3eec8ab0fb93ff637784d71ffa171a84dc8210f1b22943c6509981a601ba84bc35905dd42562018722a12703540374b55868e0cf45aa478580a21e1441f50918f062254411508f937e2704037508d819601ba845cf7f071942260a1806e82ab1cec0a9c155003a054a843cf870d9a183c39f45498636420c2a4508585ee0bbc0768135023140b632883490e890a6e14d8299205940ee39c867b2075420e3f888011095420639c86f90ce61da27dbc57110833edc420475f8e661d7a80ac1790ae120d644e883490e71884341901510e5207e42b881ea0ff20043f8486b910e21aa3afc35f0ebd22d645a87e70eb71cc43ad869b062d41f6428856ea0f73ee44534fc78e6a0d740a590730632187c7e35079897a150283bc7350296151283ac06d04fd41ce1ae8f828efb21040bc877d109e15c2838c647201941be4558850a0db1bac3338758a0d7032405450698bc21a12833c60303d60c3a832c4f905ed418e3c280508fcb21343f25061897a13623b6c73b06e61db2303c5d10c0d417e3be87c0a0bb19843ac487790ee188282dc6fb0ecd416639786ed0eb91dde3bb88a8a0af122c34450138e66103c3279012a0ab22dc42050538e621d7a828c06700d605fa827c3d503053e4e336875e90ab060476f47798e5e19441a482630e8a0e4445488ab0fed14e63bc88548a6b1cec7c9427b8a6a01ac29c427784f6019413b504d8e760dc47bd504b8e761bec1b8876aa0931cec1b8876ea08f193c82145078e060bda280c5070d621402822c421083e00a2821c7310e7e41063e8903f8e621bac333875a8b9716542e5503d8b3619d41ea86ff0bb940ee1b98768a0730dd43b4503783c607742dc50358b36167c0e250338efa21cc31048498ef22122818c64f1f571cc4818873f114e1df442088b51f5540c6208866d0e621a34349875909621502817c8ab108540b620e841b005140ae3ac84b18962210a814c02502a10e8e04483a301ea00a2813c26f0d0940962f085c8a047401c45d50218b3a167c014501f8dda1d6240ac88710291d4e2a586590ea54076342901b915222ac44050199efa21fa80bc7c9202b22dc43f501391721ddc42188b50efa229c39f86930a814046330900f8e621d6a806c26f0d11402e2cc86dd0caa16e2804c20304b51f467f788b48ef71dec3e84ff98e623fe2803c89d10d140160fd8234a00707cc132823490eb21d43105001813e38227ffc14b1d1d3ff64358887106d3fee067827c9ff307cc1b182630ec31d847f682349fef184430f86890456117a7fac62b0c463fd23acc7310eb13fd636e85b89fe7210445b88129fe321047f7c8b7114d1f3e44387ce9fdb1f3c44388bc9fd702bc056801d00c604623c2c87d0f093fa614b86bf01e20bc27f3c39907b10b4601c81dd032a06b2163c2c70d5a0b42075c0d3030d03a607580e90d7d3f96146832e9fc71c0c08c4fe185160bc27efc0370db6042a0c1c70103053f7626f84e70d7d174e2cd85d30c793f6e0ca81aa873f012c1cf841907ad3f6633a84190c793f5e02481e100dd13de27b84f10d7d3f5609f817c9fa7012c1fd806e9fa33b843408ed29f9f166c39c86f90d7d025e01a80968f6722943d94003827e0612000c00b0006000402883cb0efe2036451880c8fd31fa445587a89f9b1cbc7e585450632210434a87478efa229c3a34fcb8e5e1f9c3f7877d0ef2229c42485430a8a1a4c30787469f930d9c04f816e9f8f1a842a34fc58e6e195436e874e9f8710140374fc181ca04227dfc0630a6d3ef640b86210ef221e27ddc67d09093ee645b87e69f6f22dc42744b18eee22e2255c4ab00ce12c27dac4890ae13ece39883690cde07ec3af8f9b06353e462c986d30c9a3e427d8c28d059d3ebe2cc85b69f5b1c0c35f4fab8e6219b420887590d3215023ffc77b0ffd3ea61ff87229f4f052c18f4fa585261afa7d1cf7d109d3e863a28611062d3e7e367865106961d027cec73b05260cba7cbc7311f2d3e3618c86951f193e5e7cb877d114e1d0c34686950eba0c647cdc8b91f3322ac3f44f978e621f9c45a83190d361d727cac283062d3e4e1498203065d3e460cf85a89f1f12242b64f8d863618443a04f8b8e622104421877d0eee229c45c873f0c1a1d6243ac8ab10e93e2636482ff0e213e1e39984bb0a813e161cc83f50db20ef27c1c73302960c6a7c0c2630cde0d8c1c6875b1eff1fd47bec8b71169060e2cd8677038617720c0c18100c6060a7bdc6fd0edd180e031806904fd1806300806d0c05) (q (ReplayFast.packedGroup 6 0x42ac2038726a2c31ddc44c515f828614fa8aec1ef0c09456e36285e30e1d41f6286886d914a41f2433c827108920e620884bd10ce21b4817881f1072151c230816709b9456625e850f1f0e135c41a88448fe30dac3f88842a2af020405750798c9641e2843d0871f4d455645c9153a05e3e9a7fbcff71ef145467f88740a29f19443a0514d875a3d5a452d02f0eee22928a5c6db0595452608887a10ee9451e0bc856ea28b1b747d751438cb21d328a0c08120d544fe04080a8a27b19ec89dc6f10ecd44e633d905aa26f19ec7bd5135908215ba899c5a522631334417c82f10c144be2a7874ca25b193c39f512b9fe21d0a894cff10e7d449e06580aca24b207442351238cb21d3a890c67920b5447e28a856ca23b03540bf511b8a7215b288cc4bd221b103c2a050f58cf2156c3b350e59ba6058c6dc50e183ca06c2855c6d70e49427e0f68604a13310442a05087899a204442250858d8e14543865079875a169281cc1fb063d40b637890038cf21d9a7fec0c901593fe60f9884c88fb18bc23e4ff79e561c2c7b94fef87320f6a7f5c50f0e193e9e2078f868a931cd42a44fa18ce23fda3b0c7310ec13e563978fa09f1b0114886472d80321cb27c0c29721c922de2ca8ffc9157427c84248a58e5e421a451c72f1f1922763988f808b6f16642db489b8cde3fe244ac7351f4d224e2ca90f4911b1ac487048878e7240e2442c7351f2921f602490aa90f707ac84c48798e623fba43bc73320f121c6397902c90df19948014865808e3faa42ec0cf04fd0c6e39a831a8b4b164c2d240ff805e03fa2e3c5950b8d068e01881a2834300c40d043b180660ec21d7c033075d0ece01983b2811f00b40474091805a0242049c02d0125044601f8110837301040dc41b7808206da081c02f0205069601881a4837701040dd4101805e04021e6c04307990f3e02183ce8797010c1e543d180860f423aec7310eb917262ca85c890b722ac42d47af916e1eba3c3c8b70f0d215e45b8864906322dc41847a7916e1e9a404c87d10111ed643e87b48f2321f43c8482590fa21ba403c87d10491e2644a87888ee722543b94801912a201a3dec8950f791e6e44a879a8f8f20043e347ab90021eaa41cc857107120be42b882e902f215c40b484d910e21da415c8871109064e44e8192904f227444d47df913a1f7a408c89d1055202e44e885c8fe71fcc40548058fe6209a3ecc7f310211e9642687a48faf213443847d3909a1f4a3dfc84d0f7d1ede42687b68fab2294402477191461dc23dcc8a30f711a8e44986a28f5f2234351462190f618823d6c8790c410a263eb82888f4b1f6414447898faa0a220c9c7af03251e1e3d68192825f1e9409740518f1201423c0c78700a11dfe3c080508eeb1dfc028400f8eea003a3b9c773001d1fc63f888011182403a812c65f0b2a4092421c36b02960c6435087310636187c34d8619201e22e445588430a8d3e4e3988f92862f1cd418b431f8e6a0c7a18cc73506310c7639a831c8e7f1cbc39f47458e5e1d122a2c7330a89150639985408a871ccc2a145478e66151a2d3c5930b4d16a62c985a8a1df0114877506b808a41aa3b6c67b0ed9416e39c905a9fc7011c7f15117819e025a81bc599206d3f9e0258fe68ea71cdc3a951158cda407a7f2c73b1fc93f6e0ee8fdaa22701ec04b41c5809207121edc04b07b50f6602583d887af012c1eb43dd80960f723b5c7390ed51da639c87688ecf1ce43b3476f8e721dba7bdc7391ef506ae01c81aa866b1cec19a47518e6e1d420ccc59f03310e962ce83a4821300dc0844105806e0412055c045015502be02280ae8bbb166c2ee4fc1806e3f0208cc047023102b602280ac814f011405340a9808a02a204cc0350131026e01a809a820f00dc083410b806e042a2dcc5990b7116f62cc85bc8bb7166c2ed45d98b3617622ebc59b0bad06a601c81a8836300e40d841ad807206b20d7c039035d0eee01d83ba877300ec1dc43bf80760efa1dec03b07790f0601d83c0865f1cec19743318e760cc2199c73b06653e7e3978f9e8b7716642dd45bf8b3216fa3aac7370ea91d3e39b874e8e9b1cdc3a650f3808a43ca81ac04920693e1601d8f84a223052c7e58f829b1f085c1098d8ea21f05e475d47718ee2003a886c0a70106442e042863ca213014407f87990f01441e705815d1d61441678e8f150e163c12881cb4f04d632aa1d0c3db0b3a0e8435f51018d7e03dc87c50ff8c6a082410386bf21fb12fc2608028a1f73b0c79b856b1e7543e631a90f8a14f049c01990a6a1f318cc0459020a1ef3b0c79083891e0d43d633385c8a1e7032c23190eea1e31aa43578722a1df021405450ed8c9a067c10e50e780961402871c3891dbd0c2618490e28b6f1b647d485b6a1430454873472d80421084850472b8e561a9439650eb8282061a854c531215143a609b81350e4d439e2978500a1cb427c01180ed038a0bda871c30700dd3a367468e5302ce373a837c0190036054282fc17915491d1e3978746915341bc45448b58e5e22d23f3d05f0fcd438635584e30e4d437e36586490e831cbc3a050dd8de240ea86dc7e10f8b221c3e250d982f2344a86bc4111f0d435601b80390db63ec23a1c72f0e853e560fd8f949fdf12f42a148b58e823fbc45a481d910e2072869c365208143460bc8ec28e8f) (ReplayFast.packedGroup 6 0x602963cfb9258b1fd41c752c38d023de2960c06d00ca12ca95fc5e107614af60728104a38f034c8e3827ca577060475d501d8c86407295cc3e70f054ade32186cf068e1d023fdc6fd0ed510fe380867703861762218c82b0ff50bd6218843f0c790bb617a86b305d94ad609380dd09aa0442079c0f30d7d4ace33a87010bb14ac614586bea55f065c0d652ad89da0462955c0e702094aa616f82d50d7d4a9e17286bea54b16cc1de52a381be0402950c07b01311e7e3db879ea53f0e647f785f907790a5e14b8028a53b0f54304529b80f20314054475b9efa3ee43ad52998fee1fd47cc8f7d0eb54a5e39a8697109a1fb445e875a8d2f1a5c34f9295a01e4a4e7cd8316a52307940d6501da03a1cfa947d04524b54a360f381aaa517034c00152898b660f02943c079012d4a16413870ea507130c35f4b678da21b4c3628b66987312f425c8c388c1b183480752818d360c5a93fc7010bb949f61f78d5ea4f709140535279a1fa140a93bc1fb047149d603c80a69fdf0fd47f75273904e22ea938c18b034149be19c834513b50ede7d783b71fdd49b6122926b819209d2575c6490ca22baa3f4c36703f63f243f4831aa4d33e8c2b852678e760a4c7d65265827a042a8e2c141238a14da929c29324a5498e1b28f92a4c30e0c75f525f818e02b292ec6750382177292dc6750c79496603d8150a4af02040a84dcb82ce372a92ac6df069a0a343a7862906650cbe1978a94a49f14e42b7524b86e6080c81d86b3066948ee3618742a4470a4c1b89223244d487e1498371066147f6286856ea3cb192c8fe51d985060ce418c432fa43e212c83f832f23b228ec1ae91e4a43f0cbc8ec921f0a8547968de89ec9863018c13e432fa3ca492c2a58c31065e212445f8abf249e48ea929c36f04060cd291dc36524762a1a928c40f0859493e42488bf065e492c55f83650aae3e4c532524d8bf22aaa921d0632485492e19791f503022afc1b289ed1d920dbc13b8a0904c63aea924cabb248b1b943ae432fa3ca1cdc922855905261bf41b892270c6218ac19783350e921afc923c0f5098600840a85245a3ca0dc437e82930e6e489c44390810c6218ac33c832f066a15843a486bf09e60bc417b81e11f01490e41f8520a4831b5c39152098dee482291dc6ed0eb948c60e182f6a3cb2af42a8923b23ca212c424907f116248c492088a3178548b60a5922ca4830d9491952318aa248ec8f2884b20fe221c51d9231141148ee91d8abf14ee48fe1b2923d914a48cc45c884920a6185c7c3523b8aa2156414986fd06e2489c44390810c620cd44558f8100d20784178923981da04627c0cf81038a007c0a852378d32185c2a0477986c21de291ac36103e647428a5c305229548ce45f88b120a61d74306868d0e7d228e0a5835d114548c619e922f83f641ca916c33d06ba472a915c18102a63a42914c679244f1bf4912c3710ed1488e318833491470cf4451521d83f63e0a8c6c50b2319482636d9208a3bb212c424907f117e4872618d1dd2446155c61847618cde1d82911c541081e2942910c6750dfe0f542eb51f7833e1b4c2d351e5a3ee155c61891e4a3bb477490fc4bb14ed0db61b6875ca43b0dac829921b8eba186434d831ea42b0db490a52198c921cfa90bc341110948563379052a2970a2c8a552139f262e2a908c6cd0e85483e36f874e910f1bf433d8886a41b1b5c393520b86ce07ec44a5209860a1c9a903c28b060a0b22902c6e10d7d480e0a5831ca3ef47dc0a58b9521ae2e2a57cc6490ca22be2900c4bb0a8547fe33d83730edd47f61d685a8a3f70a3487f8fe4a3f310443388460a3ef150c2a284bb08222ffa8fac17915410ca619486be8c431dec31051f38e7e1f443ae51f1a1fe0cca8f7c4a10832468633a91a0a3db195c8f5c6e11f5d47a630d8540a3cf1bc43b551e5a3b2150a8f1c6f30bb947863378b1889b3143c26c51df8c9e45428eec541082229928edc28d066147660a58a3a9ff319c47fc51d78bbe17628eac4410c79474e0a5831f0c3e41da8e8c09f0ce208e28e7c7af114d30c625e84bb18614736208809f0ce2117a8e5cfcb06314726066844aa38f01a40bf51c580ce06128e1c063096947061928152a37f195c1de51bd867607dc18d51bb8cfa18f28dcc75d1f4615ba8dbc28d0d7d46d63a191b3915215ba8d8c3f103b6424424c51af86ca1d728d6c6e50d863e2a8d5c8b923531ddc39f51a78c921b2c39f51a5810602ba8d1c07d012d464e25d9192a3430f5423d519f8cea1aac35283d50bae1c6c27f519d8d7e466e1ce83b8a3331be43398766a32f19441a487409f173e2c2a0860f0c2e1cfc3e88758a3271b344528f8b0a8222e48c951959efa15048c9c6170eb1464642390af0b49463e1e184d6a31b177c391518b8bbe0f0c2eb51899092150a8c3c5df0a161c328c2c7d10e81460e0cb81a8a303032c12d517f87320f5a8bec15b09b145663a0907b063120b61d684cd0856205441645fd8d861ba48ac850f1f0e0f0c42285fd0bad45ee2a59142a2f317742eb81e30c1517ee29885fb0e4545de0ad8e70a2eb03b47f15173899638ea8b8d02f0a8145be32a86dd0e9945b61fc83fb0e4545ae42b8896a2d3101c7b045fd904e177c38645b78bfa16da1dbc657076e3eba8a2c6552289459e1d69086a2cb020405351638dae))) (q (q (ReplayFast.packedGroup 6 0x190c4fd8fab14014cce37b932ea5f3166c997519f8b36499a4fed16b14060834506919f13f9496e2f5870c93fb28048c989fca33f45ac501820d141a190c37586e50dda281c50589ff0db627d4999919f06ca4adc4fd87d11f2545ae330916b0dd61b943768a07141627fc92d8a0d25f24cfe453933d9efa4c2a92dc59b0dae499c500925b2677212445f930b86ca414a8b5c6610eb222f43e2882b117240bc3bb92f9141a45ac50586d7102e22ec398868f1196233439d89fd140212ec2a085430c3605144488281261614344ff86f523e1205e19b834d13ae27d41378647204e1a242ef849113f2196440b821d0c3e280499ccf8713f945ae330875911721ddc97c8a0d11821ffc45d8827117a20ac347916b066e0d344eb89f504de191c17f83950d1215ac388516b9f8a28142f586e5041a280c347916aa66f1c4499ac8971efa46ba92dc6ff1196233439d84b70d7a443487f89f90cb2496a7ecc59b1fb1496e2cd90990a8227ec205925aa2e73d648b98f72a66715642ab8a01141e3eac4fd533182963aaa997c73b1f494cb67be906ca657071417747ad85f21eb2982c64d05fe067c98253298bc2197c8135327a32e275a992c20d14194c2e45f8539041a451c501516ba6161c32779c70d22d6171a42cc0a708fd0ac617f820d14061a3c4fe85150e2a4c64450420d841a1b7450289fd05621d4c4fc83ad0c961b7c4fa868f14023bcc42c85a8a63b41547d34ef3833e275a158c20d0dae282c19b86dd140a1b7c4fa89fd056227dc4eb864d0d222822158cef30d1e0ac450447dda01e186418b42b185061cd417f85930bd61904387889f113242bc3ee888f0b4a132415844c78fbe209c44882b1098e1c4298ac82711054676137821ca1930bfc86450878dfe175a813c647204d08361068a08902f066c0cf85b91409084e4228540841b084c505917b13f21a3c322820d1f8a28142f589fd14020eb425d840f102d0836106874b13ae09dc1378f189de71b9c98a8a068d23282c2f5868f069a3bcc4fa8883033e202c2d3420d866e45ec1098a0b0e6e280410690870bd6179c5028a070b323ebc2dc819b13ae1a444fb834d13ea09dc17f826f1e0a079c1878701052601ac8ce469193ae179c503869113f2103c399864503ee275c13b826f043a34d481987c0a62b1ba437289ff141e15648cc5087841a275c13b826f1e3908368bd89f91402103c4fe84bb041a211c2a0420d8bbe45ec4fc8a01081e1ccc109820d140e275c415840f066e1914779908713ed1a463308690a323156c8cc508783ee09bc99186850d23283c331869123313bce13786850cba19849138a0e841b20ac40a85df0c8a17042ca865f109a3bcc21689d7041a1a12779c60110561f142ef83a70b7e066c8434213a2f627e44fe8a010976103c109874f1de60e9c1d68a051f5e16fc2a08a090bbe17e40cd8847140e1f14415865f210f191419b89d704de088c21486869de745ec4fc8ef30ca6275a779ca0922f627e4500840f13fa12ec34788591de628142a09087108e21242858815117e10ac24589fb0dee1c8c2fc8a0720da283c7d4c55b20593bce25d868f0b4a177c2f08a070de61c8c285908690b3103c25d885920aa1502109d17b13f2280420789fd09761a3c31f8655140a28241d682130de6281c2f08817a322150210bd0af108d084e4fe917b13f2195450283ad13ae3bcc3a5863f1402103c3478fa904ee3cc47878213042e16a440b842c90c310ac40bc81710c13ea61e084011f513bce8bd874d0caa275c5048ef304ee09bc4fe89f9140a0eb437b830522c60f047874ef393fa27e450283ad1412275c4fa819f0dee3bcc29883c104ee09bc787530f83d206c2779c7231de64c3620083c09de71c8c39381ef03623bca347d315261e1a3c4fc931d14061b048bd468f8d1e28223d6c6f721551a3e9868a0d0c8a3f144fe83370d8e1b545008a0b13ea103c1a689f713ae07dc3479323141d1a3e98e8a030de21a3c32e86630ece1a462ad89fa8d1f1a4434786930f5a21242a053238cc20d7c94b53218792445445e881d08b54c7e13b826f1d754c762b4931b93ae282413b826f0302443a98cc179249d42de85b838ca62f1ce437e92b0a62b281436889fca6270d7c3ae531183ee0c5a987ca0d261b1b344fe530b8a2a27f2979c6610dca17ac979900ea5f74bec45e5309851a3ec4164813b0209216e42d8880a50b4a1445d53078bd64c162d393010e1d4c0e2f585a4a603216c44c52ff8282447297ec5e10b494bee4158684a5f3190c97889fc9fc31bdc1828fe0a5ef1b3c1a08740a5eb40643ac51fb8e7647ea979d0190d054bc6366873e8e2f4bb409b811909c60b8c38b52ef895612d40658484a5db03bc07887178e361c5c35f4113804600740899278a5d70aa40d0439f87b60f5c1cf925aa5d303c407786bea5cf01e40628096a5cb19dc12b52e3818e05f2956c1372559478e30291e30c151146228862708914b8622284350c794b7e14c820706654b7620284b48907132c1cb83ae88fb11f42414e77808600fc73b47d38ce61dba139c7810fa609ca858d2c921614b6e443827c8f2b0ebc3f98794a5b3035c25a52d780c614f296ac43d09694b4e06884b2a5a301b40348536986301a461852cf84fa07ac0f6872aa59b188c317844ca5971bf480152c98ad2) (ReplayFast.packedGroup 6 0x4629e0c3f907ad4efe072811885b70b6c16986bea77b07bc18753bb81ce4e8295cc04325714ee636d828d1fb94ede009801b00dd0ade008801900dd041615b810481d303a40824fdf80c6019c29f44ada5d24eb2161c40301aa12b215bcfdf01d1041e08382b705861afa9dac6750bb101fe250827a80fb01f403f863ca76713a49d753b1880604dc2748536a69316cc1dd52a588024a920eec1dd26914e2e017812707de4e2a9d7c1372471118e231846f0c791dbe33c876e910b0ce41ad888489b71ba425c86c70e22225c41884daa3ff1b0c3a0475b8aba47fa2d8c35f03ee1d6a238c47108ee18f211fc23f049218f2111c0df055203fa10dc21b0c22088a0bfc57702fd0b462d882d0a75b04dc2748118a757062c020877f0f021ecc3df81a104c606da9d4c02703594e9e08090a50a394e9627980f102314e8e23990eea74304f40824fbf80ce3efa9cfc1ef03ce16e29cec475227d3f0e06b8fc2a737090c0e2801f01554e6601983eb20c54e5e161934ca72b02e40495393860a4d32810c081204142560bc909515394e4667e856b19f54e3e05a8cc4a1770c146ec4d1f9056211a5f7c5e117dd345e68b90bb1a3d4e36095812319ad4e2e831879d020149d60629274a52316642cf9290a71304f429f5387820a0b2a9c2c2cb05e24af609892bca70716642ce937a9a2f07540e78d169a3700cc0188d1aa70304ec955537f8b3216741df537d8172030465a41038f32040a9bdc443077d0b061608dd89a67357c2b58d669a5701e40554d239a4634cc0e58d2a9a4707640e78d2291a30fe44684d5d9aba15ac6b2537999ae15ac66a537781be429a9bac06500c60c3a9b9c06b00da0c3a979c64125e54d462cc859b26a14dc62c1874ca6c704e40855351a6a24d8c9b7c5e70bd62aa29b6c0e702114dae2b98d72a6d30ff49ad4dd98b32167c6ec53679f721f6a684c5a31a114d9640487a299c7010c01f8ce2a6c716642cd93619566178c55551338c960eb4899535f9a9e132c6b4535d88da4a6a9adc5990b3a0ef29acc5990b36457484f8d548faf1f5c3c048d18b36167427283da919b233c468806e9197232c466806ea6af35a46b0856b1a254d5621b83fd07754d4e2f08d76a6a316642cd934f955a2aec2f08ab4a69b04ec085534b9472178451b4d3f9a7e0e2469952d58b3216748b6c3ff0779425654f85e115413fa606892d49c031abc35484052129377e35786a922d937660f381ac9b53042c66c4d559a26350c1c48d36999735546b284d519d526ee2cc859b132f01ac03486049293212c83f83188f0b10442a2475581ae12ca303c6dd0ea90bae33086e5201d0b1601f82c51b710b963c2851c858b01046ef80431bfa0b9416e8ded05d61b6c370893f1c02181c1fd83f51c160b146fd46078dc21b6c0208ddf008637f44a18dfb0c0e382c162c70b1292265c6ec84cb058a36a249fc13709da13f61fc853a85d701046ef82dd1bda0b940218dfd1f8236a427e8e01026e13b41fc853b1f0a1b6438d8dfb05a20bac70544fd9f8236a40208ddf05ba37b417280431bfa24fc2658dfb07ea13f249fc0411bbe24fc1548dd905a216c436c8e0b0e16265a27ecfc11b520b940218dfd1f0a0e644a185af09fa382a303c1e30c0d252638585a31375250e1cc83bc8b6b202441f44fd85ca01046ef82dd1bda1c2c4cb894909960aa46fd8dd90b6a0ef2175cdd90552168c4a142e589fa374c09980411bbe010c6fe8ccb19920b9c17582e505ba3fa427a811889fb01046ef82e705ba37e41bf8dec89eb13d427e86bea54f1e6407f45d58ba217543914fe39fc64a9a9a4c19503514d1e149870105e14d162df81e91f5d4c0e3629302a673033c06b844aa39303548e4532781a643aa98fc145097a151a97cc8a71efa498a90fc347242106c60f381b0a3bf108c2a7512186ca4912825c51510d941261a6920e9fe3225c3884f8b8dee0bc24ffc6ed097a3e2a4fed1df22311a3e8c28758856328241588a008a2704cc08c42b185621ac44fe8a0f263e144c34788a720aa104499c468fa63e0834506868f264d27e639f8ff1213127d62ae912093af1ddc95b4817a32e406c81346918e7e4584386451393f619e42ad904885630ac45068643209627fc50089fd141e144c25e868f0e7e229c82a8543028a487a289d04b13fe28041588a0d0c860cdc347874113fa283c25e88a720aa150c0a292228563280482589ff097a1ccc4fe8a0f0d1e1cec1068a0305621bc436b92f913ae09dc1378d371a6a1afc140828d111e1ebc44889f511021f0442283451e0e0c8440b865d0ed10ac6500904b13fe083450184bd0d1e282c37485130d223f1450285eb0e1a2264817910d13f219643a782b10dbe27d2348c9fd141e275c13b864704de1a4469b8a050dba1bf4997504b93fa283c8258559263f280c0c08179263e275a9a0c6fb0ed5412e4fe904b141d3b3e0bc8ecea5f31b8c37792f9140d4cb698a8682a33f19e47bd485790ae229a8b5c8af10561a0a4fed16b14060834506868f0c861cfc4538f7d13fa41b450349fd8cc245ac501820d141a229c7be901f13fe27f435888cd119613049a088af0aae20ac32183d52442177c34184872342497482249fd8cc2229c7be901f13fe27f4996919f140d4cb699688a6a6870f5437f84fea68345ac501820d141a)) (q (ReplayFast.packedGroup 6 0x20ac11a868523af06cc8eb54a183660be417744c78d8e131a3b7c55b0edd523620c948ca93f09bc1c84f7b8cf60dd47bd549d82962a62a4dc4bb0296103c2a4549983661762212c4250d11525e19d89f082b300840ac43b9873a0ee226cc6e909b10ee620083b882b300940ac549581e60562a49d3751fa952468e89201205e1f2a75ec653109909d60f582749bdf0e1c73481611bdd37ae75e8deb1cc5415e3319056a91f179c342548d8942120264dcc9b0bc6328aa43c6d1075a521ca45c4bb29154c1e3209306a917103c2a3548990b61a12a43c2170b515216067809aa907188c3178446a9031994342547f8de6176229ac36f0a6951f6a2b945f077140a60109028a8f701444028496a8f3019ca3bc06b02f951ae374850f0e212b3ea358acf16053b8e1a28ee2a8eb07840e254738c821784994885b23ed09560d9825704aa19f489f5471826e0462a37c60328db034c0be52e583864b92a35c26f04c62d32918c701246106fe2f38c98833319dc0df8199261e1762a34c0f302a1519e25d8546a7b34f447d783fb27b1519606b827e959f09ac567506b84ae41ac12f4299853250c419a54638c1216e29ecd3450c123eba7fac6550dba515c01d945f0b321afc07983a3073a18f4261946305de07749ec8ff4a8c71b7432a945f273e06a41878ff5022a4f6417b545fa8ae01b4200945ea8c340dc0e2545f835216e27cecf9d0c623deaa2ec647043d20e633483c91072172aa2dc0210985223e39984bb111d4c5698a870ca8b3032413f54578b7e4d140d453878dca1bb4619505986ca41628b8d01f097a45c445c5309a04e40cc43f528d8bd6190485787c510564c0c10f84290d153ec6146930901ce3ec494682caa6130a3498481ab00d2079c9c3545583de0fec3055453826a0462a28c1c30e0210fc17785df05f21c3aa27c5df0d093f961018fe4a89b09ac97d544ba2ae02bc0418332a8933b0c74d815d1be11886338826303e6188289cc5592271511e2f593f4a88b08040de8198a887192436585a6a8831b9436187f70fea1ddc7be860d0e814fd633293f48c43104431091d0a87f50c496f543d8bd64a1694282eaa5f7198432082eb0bd64bea864c339033e4c449b390c8a8670ce432094330fce4c42a1dc34504c650e60f990eca86f0d144f05423a44e18c4a1154358de21da2a19c19f03ee4672a10c14b20a61d7430c8617284141a61359068a863007c0118150a85f188ca16c6a50ed14bde93982eaa42f0d2c0f982651f3e43b43e388b2a30b4614807507ba5ee41ec90b531185060cfc988528f8b364a3a8f8c73b23e1429609390a4820f04ec08353058da64c1294ec3fb253943fe39d90fe8743012c1d045b587ca16d29fbc64327ed4fd632193f48b630cec2d853b98e764ee295ac3e525694fae37293ea89b7143c26d411380ba044a990c66d26410ede32b83b68d2f184c34b51678da2459a849c0472125088e0928222a40b166490253d983c64f629cdc0c927354bae091810089070f94241529f83a64baa8adc401253d17ee37985fa8b2f1b9c8ad41938b2e064a3c3c5970f0d50ae1ff853aa7cf033c9f353bf88da449a098c131277d4ec62bc93b0a69310049a442c38b0a0b0a3adc6fb0eb549c60e49270a6071904981525d8e024972a14c1e503552be63218af891271bac449487d83be21f242ec1eb10b927de15889f6a81b0314a06542782724aaa162c03d0589250e1fa89429a57031469547d38df21f4a8bfc3f522fd3f9e1fa8fe69fb700e47ed541d867209aca0e4deb82c237aaa12c34704d6433c95b542386e23e72147c291051d508618d8699283f1fbc4248546a1931b2486453a7824e4e9aa0ec35b216e2212a0dd2850eb1506637e8768a82f101c29f50658306070c832508983d642229f3c1e504fd4e5e20281ed0c1516d6090839709aa0ecc2da85208a3f04ec9cb451b87724f9c1de404f8a36013c28f541587de030c3ba541381a2026aa08c4030a75503e1fb846507b94e5e9cb80e8a81b01e494d867d014d502e89f867d22c95026036806704f947ae0d491eb0355442e036806704fd094610282512215501e065846d227d50163138480a80719f423f528988024a22889c0cf22255006318863b09094ffe068843d25414ff60d5802725493f0e0f68fc281130224043863c851f0a3c01450938266424a8dbc73b236d4fee0648f8ca7f3103421553f784de465c80d8688a7eb09ac34253f38dae45ea9f8c6ab0d621c9a9f7c7390cf61d9c357863ca5af04e40be425d80ce4b5a12ac25d0c6209529f6c5f9087d181e32a86069bc3027c6f051bfa37e1132224c449089a195c4a152fd8c824bf29f5c6c30d1d22de1e485e1116d3b8e0cf8ee2a7d30f242f188b68a4713e408c439ba0c620fc29140f587724f441cd847a81e703d4079407380e602cc04853e78cae16e29f2c18b036d4f8e01983e920c54f8623a929aa14b0404852852087a30f443ec8050a7bf15dc0c050a380ea02f485193cca7bb11a405453db8b02050429f536588a602a295ac4cb072e4ad49b283b2a7b3173c30453d782864ef29eac40107794f4e2218098a54f050c39084070a75203e953880ea40b0a2c90253d187320fd41dc53cf87fe14da9e6c0bd085202429e5c07501214f2637d855d0edd4f1e1f183caa78b07bc03753c3a5d2) (ReplayFast.packedGroup 6 0xd1444e4b3f95ea426c11a4b098322324a351c4b12131131e1af86e50e62131a34bc7eb0d2d187630e86a3112241fc34bc8bb0fb9131e17f828306722c1c263861d8c3a1a5a583c35f1176491257ac191154e0c4e1898a34936312c49004313a7d62a3a11ac191183e08d44d88bb705262bd4a8189b1176e1b1c1898b6d192e2cfc17f86e505d609ac94288c10bbe179c3ff8c8d071a488419b8565183a512c80043138d8e190c1898b6f16122d0257ac36f24a614d40a283370aa23d2457a8365192d2bd6a7d88a720aa0d949008c6c936354144d88c6b192e1b9433087f093630d746b84313a3560baa11acc1f062606449988bb7046a0d9455342358e760a2c60f81910e06541c11a89af1362325c59f866105d6513445e8c871056195c37090ff1fb232342f3902715e90c4e0c886c706262edc78483592a060d947f28c97066e2c1aa83c36f0aa23d22784c19106262edc2b2828b1e960dbc78483372896382411a8c1d013e2cfa11ac191084608d43729193151d08d6636823516813c267848aa49ae30cf4a7d88a71efa531c1758c6c86270d742b28d7106263c246358c9727d7052c8ee94ba9e131b1c3218b070cc24faa60fc1911e112c1e6368b07183d541619e833916d9540e1b0836516813c266498c691e123242a80c5651ee953fe79d8f31099638c2a7ec651069246125dbcba5176e3c245dc54ef8d56142290ec5030a0212fc1ec52059db63ca41c48f1886271b1c19e8c6b192e3074372875d08220c4c45c4f098dca464a5d9c5e7173709ac80e44db89963c920c8c19117362ecc5508aa50d8e3c2428784daa16f3ca49a68e3897672e6c85b8aa0973706445d99205173619648248a349737221c2a88b9b167d48166488bb5213719648244bb383222a3c25d8aa50cb21b7c3a78337110e487450141918d8e06445d98aa10c862a3c39f88a720aa28d484d922297671cf42a8831129f20d4c79f4bb1959a3c620c8d4ef0d8e2a843218bb103221cfc91188a7028a41549004bb1910e1cf42a88b33173709ac13b8f1896130bfca1244f1a252435a0c8cbb5110e2c24332826b0dfa1ce4363864303221cfc80e88ad0bbe17ac2f3882717622ecca359205233253cc2788b9aa9f71b1c3a154f986722872a77c73d26631544188815326622a3aa5ec32b0c7952461ae831aa107420c900521d86b6052ca5e921c9d8b37d473681611d891eae0a592010a92524442583870f563f222a4c41102960d742a44313897640bc44783130a8d4c561fe83c0a16f28744f382ff04de0d7485b4ff5838641aa566c26f04d62b32784c7390e0a239c4748a1d146a2a0437d829306e2279c42f8a9d0dba43fc19a82991fe9136e39c86c70e0a287451a82ff13ce09bc42f9315153a2a7c2cc86dd0ce61be41498371209a136ca778a0304ee0d847845135a26a435a164c2c90a3e0b3a26dd2310306419408683c309b62a02a7bc089292953d617f8a1c90bf0bfc42f5307a82e101c98354f38ce6175aa78d147029621448179200a90309aca4054ed87fe0f027decfbd27f14c5632f85e70dce4c52a4dc1f706760d74a4d54b184d653b2898c5150d8e52c42f59131215e1a6444f870ca9df3f7413d54e78c8a539c7d354ed8cca1a22a75c03b007216fa42fc34510bd44c636383ad226252c2a74c5df2441459e25d9166a2bf4dcc8af54e79a3e415a26cc4b909b153962ef843f177d538e413946aa9c3143c7f587e58fca1332a6fcb3b038631e2a6ec61d0d3e0c5a3c9c3030f2602423c5c7710f15536e0a58a9aa9b31bdc36d83050e51535636c945696030eb49fc47e58bbe0e9c7d747938fca1e4a57dcafb0bc22c0284dc145240108e637985d6846b1b34321873f115e1f3c4568811114e415445987ff04d6199441593f50d124804a6a83f1097608dc86b8f870c3e08e411a80b7039e125c4118783213604b4a6bc125099d5356020803d0475534e206884ca9a31b34a668742a99f19c442654cda98e229aa65c70d098a4c0aa64c5df087d531e7dc9055067a3f1aa62c04900961772a47c26b0cca52dc93b815d0721511e32f948ea25701b40e24b07a256435a568cb0704c62b42578caf104c62cd284dc26b0cca20241c9482186c24742404c15d0a82187c11c461ba136125a2f9c65f0bce1b9c2e443b1a15e52c20c8c6cd0c861cfc21188a720aa3e1c33284bb0c3e186c20a841103210a2606f80fe846f00bc01984d083230bfc36686430e7e22b440888af10561f3c453872f288e4fd413585f30e161c1c34484cd099e1ebc1d880e10faa202414488210322125c05b8236a987179c373870ea983195c2dd54bf86c250927cec3711f3952f68c487eea977052c9005499a93208d2a22c2952889522e0a5948b21064762417c82f0b5152263688645291241e233fc3ad0da2164c2078645215e205442690790cfe10aa903c6db240d52e607c84cea96f0d6c0fd831aa96b1654334884c9fd71b1c7f55315a62a409aa35c6c728d552ce33194a6a9630eb498154afa0aa3ee47e354ad83860bba218c431204d52ae38081c305e5515621f945503053fae3748feaa60f01a4305485f8c8e067c2f593070b4e1a6c42f54a98c8217ac34154a789161a0aa52c6630bd619041d6848b2606216e42d8682a16f0cec85b9310a3af19943e7882b10de475c81354a38f9e)))) (q (q (q (ReplayFast.packedGroup 6 0x19ae370866b0db62ab2335c66b0dc229ca610c8ad104e22bc43586e70d821ab435285c929421c3a602c6c10d56426a335d56d0cd52e9e1b78535057e2be2575c33d0e8519aeab7866b23321b845488ba7032255bc2ad85590cd619ccab086e10d8212ec2fe8c0515d627e22fec6c10d4a17f47cb860f176722b439f4ba78dc255846108bb30d8214545d38c6f82f20cf48da4c21aade0dc4335956f0ce650b257cc6ad0d4a52b2502c847103a47e2335ca052ac21b84360866b0dca19bc1b194fd13d119ae57c956e882b010c02085ca836b19ac373859509761cbc32185e72ace1a4439f901d235201040da8519115e22b4113886b10564a144268811104e171c3418415046e4f1ca0a4af9aac21b843608af903222ecc63885150d2231ba5d9c5152ad2558257cd561140a1b8436086a521ea2aa4ab88bb30976308457c89f8aae31b845484bb38cd62eca502d5710dc22812ab8c8872ada55be3708ab0a88351041c7556d8dc22a4437291932ac155ae0bc91b3242155a60bc886ca6334c6445846918dce190c2f38690aacf190c2f988570e7d559689291ccaac71b9428a91b8aac31b7c3708aaeaa8f1044aa34b1d8cc6199458e47d7915e20ac9fa420f841e10b22fbc7d70bed0a7e14f948aa37305e41b291b8a3cb3e9c10b91e4aabf435c82a955d909e451aaadc661261555661fc83daaaaf06f410082569f6b05e47da555584d6415aaa9c777225944a632786990d1a44a48865551a03652c2aa7c6c32a9b1b9432191f2a78b10149e2554b9c120584741554985fe1b2438755478cda45c2aa2c26f20ad550e376905caa831bdc394553f8eee469aa9ec6e50eb154ee1358390aa73414c45288b8a7b30f549ec51a98d8e190c8d48feaaa6f0d9452055358dae1d32a99c71f09c61afaa98cf151c52132c787552f9d963b5c2658e169e470e0479151bb840646ea84cc4bd213154b6a2190ad234d3e6e1b58f9aa8c71664a314bb78e6e2eda14cc2070531525e19e9496a89b0d8ca26411380aa044a8f2c6d123c9172e37585caaa571b3489650798da241e28fbc64d23ed3f4e7e9806f008a11f29d5c031275554a62ef85e30bae3292980c64d0bc647dc9808596aa4f156482d54f38df253ca18fc359063d5496243844caa471b7c8a1551b80d6546aa90c6df22f5463e37c918f29e5547e2f385e316e545868b091a6aa3b1954a7551618bc645827dec40d1f79546e03184aea65b197c2f3932caa33198c2468682aa2f17ac5585161a2c242123f2c6550dba14543638811104e1f92a8ac3a70bbe4512996d32d21091f963f29084aa2707ec18b50578c8a415aa54c663091a52a2a81c6ff2a05544619c8a16aa1f0ce415743bb8672289a1ccc399077554362468688aa1712443228688aa131984341460d9132225c3bb8f7d0c19534e32794d2889f18bc22755078dbe1d4292dc6c524b550864138696979712342488bcaa2ab455480746a38d4653ea7cdc8431f365082a82c311069d540e1ea8508a9f719b480754f5a9ea050c2c554f58b1650442c654158d0a1a0ca0a870ca3df155c8f7545f8d8e517a07cc0f9058d421e33b90868e8f1d1c18b54e38c861cfa8e7c593239e469aa70c3d307494f1e40693c6a3171034341918b08b546a68d48898a99f07ec99854cb8e6a07dc75ec40d1d79522e372905c90f321e4258901ea3f71b7c1a691fa86271ccc3ac88bb062622e2a31c59b0c0235daa30cfdb05e5517e25c94e0a6cf0a0c0fb819f063a4d9c159544b86d64c4294ad46105e50da61b4866f03f64a5214fc5eb0c821b9436388bd1176512c85788270b4e0a7c38742139122084aa25c5eb0b261b9439886c7117a22ec8578827299622429cdc11700514cc6338840d20654a1620894cea46b1bf4917c7690ed619e42b0460d8c1a1cfa8f4c3b507491f767be8fb90fb946be1ab8534a30f0bbc0d990fea25f19b43ac50ff8bc6224a84dd221230e4d0a2e5c6670b9540ae7cb8844a0033e5c4564c838bd6320a7cbc6e90a1e12e441a882709ae462c7f54f399f9648ba784c1a928be518a76ac1df27350a5e06380a8852b0a5414b4e3986be3e5a385cf3b1e861c2c7904d718df61afa64bc5b10f813236312874c913b0bfc372889c990f0ae435f4c6b9f32537443a4c5b8f9e2082167c039006e0b3a5dbc6df256106460c886e5151e2edc5d8d155235d1ec61a687b083232a9c0c8854f110e09dc5d88aa0967f098c91a4867a8d6219c7d347b18dbe2cfa143d02b1f4d0a1614382850ee21ec40d04c5984de4bea60fc14b23ba150a60ec35d29152ede0c88a4a96db1b7c8974b4190923e9a59fc54f0ea12ba62878f70959b2b3457982631679187671c8f7109963d5a189c891205e47a211ac7310c39064611a8191167e2a0437283650eba22ec41394f528d506465748705046a09ec0c88181167e0c4c1a683650ac62a0428786e50eba3ce476a88bb070a538a574cae906ca2cfa574c705046a09ec3638b3f0dca0604574850f1dae417c82c86c711721ddc8cb89e695d3316462d8ae90cc253f259fc191154d2c262cc86dd265d2bd63308643230926c6a7c8a34846b064411a865915ea26c48248aa7143a0d9417f86e50d8e4a142ef85e7153e10fc5a049b196122cfc3728af5151e287417f8b4124a6051437289b1235d2d0615889e7113b) (ReplayFast.packedGroup 6 0x510a18cd05523290c0686b84b1225d0a1628a819083ff42bc83c400f8f4a003a071cc2b188a0a1461b81ff06e62c1433586df0d8222e481792010976150430b860f0b261b9439888bb1122038c86b8fa7117a20ac857829d157a17ac61786830d0a169c28b80c3092e063c3c48822850b30dc0ff86df175a0a145d38300850b30dc0ff86df175a0c0461b83730cd61b7c1b7828519460d9462c8afe86031b7c3358373186e2ce4a268c7c850b41b463388ba83ff0dcc372866b1896311c1b986e5188a1b7c6258b070eae0c443f88377050a202c335843f0bbe209c1af829d0d82491438788b9060240bc7cc949d06360c64308861f0d4216942a38033075226a40ff428598a60dcc62286ab0dbe2c140c88c4b160e209c36086e50cd6178c386850b200e199c2e383c31fd6202c1af875d11723e64352828509fe155c87f8597039a199c2f186e50b8e105414e8843134e30541e3949d03ff52448de81ff06310a164218c5483ff18440ff82850b4d314e1b986e50dbe0d7c3ae88b91f32312c4218c768fe30dcc6258b0718a631841b986e50dbe319c3f88c7698cf209c80383730cd61ab435290ff2942165a630c37318a62c1c4138c6106e61b7c3728c4b0fe252746334c058aae3012633cfb3167131861b986e50d821ab4a284c5386e62c1c413866706e61b9436f86c10d5a314ca288ab698a719bc5064c4b8dbe0cf462293eb153131161b986e50cd630cc6228c4718660cf4622cc45145d311e86f88a71efa4c4a622c6df186e0dcc3358c2b117a21ac6228b27289a3122622c3730cd61b7c35686a50a6a2e9c1b782bf230e3112621c6610cde2c8a61bc3730dca19ac360864906ca47ca617c6e5291649cc92d4b058cd630ac5828c2f18671b7c53d4c2faac60dca615d12106e5309619e90de98270d7c5cf4c018dda2a225fbc7d120a52fce32492f097ab154c2c3420f8c3e083a5d5c3d52a06468492e811720892e7e829875d0c324a025c6c3ad1f792d3e1b893c8969352bc4534b3783f64a12592c5430d4248b258dd15121ad27fe352903a8f2722f490a417b817205ec3c945f789760eb4268442d881e12ec32583ad0e62164c8f28fa722ce211c42290af102a21344089079085a10ac33384d103aa0fc405e81270bed22a699d90d690ef22fc829437390ee1b6c36f8c8106e622a4330866b13fe2c1482949ff8dbe21dc36d8c810cd627fc582d53f117127fe43b83730db641b463a921506d62cdc5d38baa9153426c43bc3730cd61b6c43b86491152311c57291931f56318437588a518562acc45c904f242a2d22454c8a906e61b6c43b866b0c921b044ff8c33234e3eac4538c011efa41b4621904f242a2c92454c87706e6198445288b9261521de43b83730e6219ac2c986db0dbe312c6558c950c8219844548c2f0822123486b9171108e2124633881d1056213445f845b2a323e8483683c30bbe2d3c8438ca695db19041d6840f1f4e124485a48a98db621dc36f8cab0cd61b844548601194e17842a88f76915319d41b986db0dbe32ac330866b0c82312c25d86a511522c14a649027267a21fa454ccab0cc22d3c881836320a622f445c87cf105640bca4085410bbe187ca4c487786e61b6c36f86a510ee22a4655866115da319c80f88bd10562c6c6538675171a2d3c1b191d716092e3636d86df1636329c58294c9204d2c6e33586db0dbe4ca45824aed8cd61b6c36f88a91956312c43b86e10aae2bb458d8bf723de2cb63008f78963712ec33586e10db61b0435586a5075a44cc285934309fe18044a18f5a95db177c2f09221194d22a61b986db10ee19ac45491a7115e229c8578f7d15da2c6c98586670cc22fcc65094e920f12c6e576887706e61b6c8f78b1b0cce19846504b1b86e619ac99f91a695db0dcc4548ae50cd6469c4538f7d0db6556c6304ae58dda464a454c37306ca1b6c360837310ee311c330866b0c9222a45ea840f208645c46218527186522a636d86c106e621dc62386610cd61924573834929fa41049c391ef1885149e33a86e10db61aac352855726860f54293917890ef0dcc33586db0dbe1b0443b8c4b180219247d5487790ee30bc93188b9205e435a43bc3650c9213c44528c2b108322e43bcc66120a50dce33586db0d4a31c4420864910ee0dcc6158c13234e22bc453882b298e2e3481d8b1b06c219948348c250ce6475c57243738db60dcc5518c710d4a43d21b9c8770cd621043248c710db61a940bc8a670cf227d43b48373186e314c97888a923f90dce8d388a720aa2bb461984bd0a86052c5cb837315ce1de45924aed82f241f4a638b9f06e62bb43bc8b2c90ef19ac42086490db61b0443b8c4709e231ea43bc841238e21dc33586490e5e164c36d8361285a30dc3108ae6a85b31c442091c710ee19ac32486c109e209ac04f86630cd61b6c36091a7203a22bc2ef85e10f9e2074410861f08c20f0ca798c74a38f221c63848778cd6192436d86c1164a13c459b48418db61b7c6258c710d4a320444388412206104461790f513ea3254633827b02f2143476b91c71e29210636f86db189619ac655864118e2164c3528733110e2d3c1b08841185e18845824841a1ea27d464a8c6702f221dc42091fc9ea317847a853c7aaca3e9a8dad551225946a606b84aea1371b6c63d4c718db62b0a3bcc1790ef1)) (q (ReplayFast.packedGroup 6 0x19a43d240e394ee1b7c53d837301c619940c7c66b0bd61b045cd40e381c6001436f86a520762c9a071c66b000a469c457882b01c60dc4564932921022c82071c9ff000b038c0028a7c82e3198c28b416f813e281486b40f98e6a533a002c0e3000a1b7c562400f8c825464246911b1111001633591a7063e038c1b988ad114e22c441390550a723fac0078005043e26a4649400586e6001434d8699001e0c6c3358649063e1b0445790af0b4a0eaca218031115a209c7f588a720aa204407186e10db61a940b786170cba198c33283d302e2064414280f90e2a063c19b82bf078e0744136820b18ae06e42a3426d9f0e31e2105c3d5244217740f1860b093e101c7b48f61092a0f420e8c6630c3219ac32480e30d822c746148ba715f22e441ac874682e31994331861702e2151c0dc86170a8e051433280e3029609b48f78b4724a62efa0dcc0e318be2cc40a58ba7174505c607181b882df0dcc457882b063e19ac32484130d0a1a0c06190af288607440028699001e1b042d283ab006222b44138feb114e1e9c82a88110e5e038c2c9829d07a617249f187750f021e8c3dc87b7041640cc2088457098a1c241be84cf071205bc0b880df022113161b9831f01c61b8436d86c10d5a1c542658453098a2d32105c1d1041606340d044c58d0a074426294811675131611294552956070c0dd92bd1c41104e1b980050d32003c18f88ad104e3fac4588539102222bc41590af01c619ac36083d30292272c4cf8985031e149c14241498c921a1434180c3288607442d283ab006217f43c18823092e14540a4871487a71464a6b87148373315c0718c790a4e305a0c7c0e30dc21b6c35280431396267c4c283d5244219d48b491788293192434286830186510c0e885a5075600c42fe87831046125c1c4856e800b003c18d866b0c920c7c36088af215e16941d483ab288600c41b988ad104e3fac41588a70bfa1cbc0718593053a1c343879085050a146426283c7239e063c0dc8149203a1a0c06180050826125c1e98823133e1e0a002d443031e0f1c01880050f021edc81381a087a7125c1e9882323de272c3c144138e1a146482a872f0826172686b89aa88271a0c0618031282a1e043b887b708260684105903287a7125c4c2909083730dcc45688270d820c7c3868285001e3fac453905501c631946528c050371052645790af0f8a22cc3ff866b0c920c7c36085a50756003c1b988ad104e1c3c38685190e5e13148e7861902920be426582850a160c6ca21819b1fd6229c82a821f0cca038c35683d318be2cc4a5581c30262388a1e9c6650cba09b407186ab0d4a149c20c8557094227344e48b4708f61204281944507a602949cd426d8cc6185c0718b1d182e2d345d3854702962e4210fc0e318ca329429381b996fa31fa0a4c66b063e510c0c78373078e0be40188649053a1ab43528041036606e43dd87b90f661dd4938834904da087c05c90970721003e3358649063e1b0445790af0b4a0ea4a21803106e622b441388a720aa1cbc071829d0dce1c3426291cf031e172430b865f13a631fc2a381490296051c00745c98d8219ac1b988ad104e0c7c45790af0c921b9c2d2870d0a32142c5eb819107563fac4539055105621ac2fe80e30d561a942e383c30b921a0c63284ff18fe155c5be45c986e61b9c18f88af10d6171c1e185c9115a209c360870d0a1619ac8578597078e510c45387a701c60a7435586a517b202dc06180c1203a31942828c21021a0d640b84bd9808200c43c193ab1046407424e431b8cd6192418f86c1115e42bc2d283ab288622b4413882b10d617f40718373053a2fd418d8bf10dce197c812870d0d0a1a0c0e4851901864eaa5ebc6e722c12f462a88f74979f192427840f9850a064432492f1115e22b48578811104e510c842871503361a6417c80f9099d2e1e0a98325268d2d3661490d718f11e2683f83168bfb1e2483c431f8bfa19ac18f86490e5e0dcc2f585df01c6164c37086a518fe469c4578b4d2a5217644a18fdb087e09dc5678b04969b19d433b8c2d169a10447fc8b0296fb435c6164b059e1e168c77447d380fa025a2fec66b06e6178c07185eb19490c7e07186df06e619ac2f58cac8637038c18d8be50636038c2fe8b890dbe2fec33591a70296229c82a87d2863719ac5c386490d4a17f41b9831f06360644582867316fe2bfc19e8bdb200247fa582c373063e0c6c0c88b870bfa19ac35291a7114e415486b94c721ea2dea18dcbd1160a229c18d835921012c162fe8b7d0cd630945c3431b8bfa2df43358b870c921b047dc905502960c6c30f85470d420cf48ac431b82960cf418d431f970e17f43358bcf16fa2f448d3814b114e41547dc854320ee2c14350861f063d2f3e5c383730a2a19ac5e4d31917e52e1e2fe83730dbe1a945eb8b871792064414294f117c52f263398aff17ba2f8c81594ba8bfb038c36f85fd17f62c1e33992268bfb038c2fe8a568fa7038c9008bd88bfb19ac32483730d8219cc52287d306e217f42788a432792291a57fc5590ecd1f4e1b88a450ce60dcc33586a50fa6469c45688b11f2e14e457f4b058a86151425e8411179e4f245e44aff97b615640c889a9850a451a4d3c43f14711fc637292f724b51e962f18ef28f1342b4a9545178bd6529a258c221017608721e3c5f103a6) (ReplayFast.packedGroup 6 0x22d66a38d43070a344a411c823130a2de42cc8c9d0b36329418288b4930b0a744118dd91309267e2c08180930b166464e8b03033e3482411c5990d5e166c35488230c0226ec4c287269047166464e859b194a1abc3548822930b101c302935900ca05f24c0c6330b3218942ce83fd089a0efa493c00725d522d655d85e328c522863938407213d20c6076902090471c9455d85e31aed203e20386048fd73f7c3f3c40309650f36381837107991f3629492408f772ae456185e7157d09d606982748f6f100c84647ab8c863eaa2e5d06d2046172a3d4ceb51b12085475d47a783222a8a3d2cedb1ee215ac7b547a39e321e8c7a4433186ae0cc23d1c3811db51d1e38f8fdc8e13188ca0246e984c609bc49946e18dca1b1c14283191fe11b7e2a88f3e8db70cf43a246ad852a3eb234cc4bd23591a5e7028e7f02c23b6a348c6c30d2119ae7b68f6308b23822310d06d147117f68178777221a1a4c89645c9881a4c822aec66d2a79151e33986f92989149e36b91428a33441c7704517882245c226bcd911b3a0b5c6cb44cf8dae4cca25cc9910d9a12e2262c98112fe00a225cc96d208e270a24fc6cd21a5126637e90f4892b4dd400144618526070c929923120ca0bbc22bc1352471104e45c8f9928950f4e44287e7287507461ae81d1082207ec0a585490a8e0e1c62d884687a31bf41e6c5590ed50f1e2089099224a11821d5c15d1bed0e0e346900e86e71f7c34b43438dda403a18fc4b90dda08d2164c1c124fd0afe2ae8f7a84db191c984423b83ee0d0c1af88b504761a54949423ba01e1a3445a41b98c861d020dac849117e212c83f8c1280fb01f488b418f9cd605846f840e380f600a2070c005007200dc166400f8592001614e86c10cd60dcc00780e30dd212e428781b90e66001432491a7239e22bc45688a7215e204441a882720aa0afc26684cf0e221c341d480e1024a178c86b84b909ae203c1e6400583720dcc071800f0a1e12e437480050cd61b8436f86c10d4a063c2ef85eb193619cc2ec87690366463c7cb835910621f343f58845112e1c44443922716962f040fd814b1f06151c1c186172009063e36f80e306e6003c37486c10a1e1c344508539112e20c444c902f113e06e425c80050d4a41842a1814502d2056c0b3814b031e15bc0c890f50475063e36f80e303720dcc007850f09720014335818f110e488c51c8b0d178219cc13581b48477488c5c741b98dbe2a64352800503720dcc071800f0cd619cc8008bf283730dcc071800f0a1e19ac36f81b9032208ec5e48c76847706e41b980e3032219ac36f8bd7153106e60dc80050dbe1a9411d826d21ea3052136c373001e1ba436080e30a1e19ac2f1870d11321ddc90c423ba1ea303a0dcc37301c6003c28784b90dd2001433586c1037208ec41a882709ae1c3492d83c30bbe53cc639423b847619ac32486c1176508ee360866b06e6038c007850f037212e437486df18fa17ac320925b113e225c415883118ee135c1e1818329022ce20dac6710f9e207411d91f903660f0c93f418f8cd24fa20a4cded1cca058475f400f81c6001433586c1036a0dd4136800f02922f3c500414984da038c007866b0d822f3c54a800f0ce20dcc0c7826c801f0dcc071800f032206d4002837504da052435290f514b5052600286a521ea2994352800501c62bfc32e90f506e619ac36085eb02922e6c58b41498bd612ec8d3901d115e22b4458826b215e20ac40888270a72249c1e9814884db09b400281b506ea0dc41ac837301c6003c0c8866b0dbe1a941e383ab18aa00141b9866b0dbe15648cc8ca30bd60c7a1d5c593075615648cc8ca3168a28e4320820a878f43d46058c27063719cc57f426d800a06d41ba837106b20dcc071800f032219ac37086db0dbe1a942e085e321ea0c6c1368b8f029618040a98eb084db0eac2ac826c875712ec5d08b2f03f61eaa18dc37301c6003c0c8866b0bc600140da837506e20d6418d831f8cd61b7c63e8b39175a1904135948103f6405c8e8431b800a1a9487a86df1829082e39a820a836b1a94002837301c6003c0c8876f0cd61b8436d88870ed642042ac8601036a300c5948c4f013e178c7058f4d22ae0d9c9118b98836b19ac18d800506e6038c00781910d4a1dac2ac9081110e1dbc3608bcf162a30240da8c06863700141b980e3001e0644352876b0ab2221c3b7866b0b261b7c5978c5518c6302c399864115de0d8431042bf875617bc2d2400f8cd60dcc00780e317e622c429c8515228d003e15f831b06e6038c33586df18fa14542f5800e8637001415f86df182a27d462a42bf81c600141b9866b0dbe0a7436082bf063619248d384f1063e22b218dc3710a2a0c6c1e383d10aba42c21e8d4f117410f1ea788b8e863714542b4905f22690afe07183730a2a557c18d80e306e619ac14e86c1057e0c7e28a84bb102213341d584cf104e459c32491a720962294453812310a2220482a911f2402150406080df0c2e03fc3ce8807093217ac34283890e290afe36f8a69000a1b7c15f431b81c6001433586df108a22b486b8bf314d20afe9e48a8a81c730cc3358a6f234e229c82a80e3145e052c592426da3322cb210fc59301f221fc0b8420b8296104459b87ed108e482c350854683a3052c2088fc90f5240bc7cc85470d4240e20dcc6e90792))) (q (q (ReplayFast.packedGroup 6 0x276a09cc5eb1475027609c817e80f310144c04071872e0f2a02cc78d0f32249c048400b87c6418a000cd4f25aa353c2cc859d27aa000400581cf16de027402c8001001607545b781c705ba0b5c04e80711a32058c66f40718b32167c0d5405980e2348c670815b19ea05840b18cbf00b23492038c2dd1a460b744c28d16801700040e38b6f0b32167c0d5800a80b30324590400b813a345c16b82dd1a9a058c677400196de0274000800b02764aac67e815b257a339a005c0011676354c5b78943013a353c6b689cd1ab603046b389d30b3216749c68cd7005e4ae43bf878f0f320efc211844300b232da000cd4f1ada273404e8079013a00045b78d4f1ada27344e98b3b128601c409585990b3a236c017877f00a21e343cc87d9077e353c6b689cd167602742b58d511aba15a4095803b0d5e1ae42118443196a27fc0488073000e002c66292eb008a20c42868505164a158246dc09d000215ac5b78d4f1ada27344e98b3b128604ac17c85990b3a4de49bd813b077e2df459c8cb5084620163bf878d279500066a785990b3a236c6a78d6d139a027403c8d6d1a9e27344e98b6f00e22cec0008943013a04ac17c8b4d171e2ce465d877f00a21e3440293cb173633449c08cf8973727345cd813b26b62df4955806700da1274340827f19ed2e6e2298cd5199a127422c8681197a45046674b8fa706353a5a6cd6d1a9e27344e98b6f1676250c04e812b0b321674017877f0f1a1e6402c937b197501665b78d4f0d5e1aa4048800701fe0a749ad872326e500064a1809d02560be46a789cd007616642ce935b077e0164221937d16721dfc028878d100a125c6a88cb5279633ec04880730002331426a883119c92ce60178031005a2d346574943968a0b74671407981622ce49be807927a501c66a78599128602746a78d6d139a357c0608d330256274c2cc859d1aae010c5c78cb9005a1dfc028878d100a4d6c1df806708460244039849700e24d946634b8f9a9e4e0c6b64b6f96de02746a7935b00ce01b413f8d3e96fb33549558cfa96df1abc354872926a12cee59d8d4e93ff02746a78d6d139a02e49c889ff00ea00b42cc859d25721e3c46d809083c318ac31a859b0b3e07840e28fd705ae035c8c04b4d99620b046594b4794da29d41e48a58968b010c0208d26967303049c74b3786be28e246dc423077d027604e8d131a9e332459c92e2813b353c2cc859b0b3a02742298fe726b64f5496a83fd11b643c49a848db9abe11646ab409d91b6353c9b485990b3a353c9ea809d0c5618cc59d847f1aae16642cd8b3693ff16644a18d5091b702746a7862b0c6616642cd83c311b627fc9b4847f1abe2cde5318b4514c126062cc859b213d236e1e1809d0c5618cc243847f11b6353c96a83c30b32167459b93d513012cde68683c30d5e1ae466e850509aa296a4c0c59b14c6166453086af0d5234444e585e314ce0b7439448db9a9e2cdc6a78633078618ac04e848708fe236c4c092d527be1abc35c84ff165e332c52d49818c661894226937e91b7353c1e186330c560274243847f11b600ec87c8b470d5e027435c86a911b61aec01d86b5220204cc2cc859d26b64f5496a8a5900ce26040bf84ff14b63594287872314cd2d1e1e186af0d724b54072850514b6332c5a3857720a24d6a5a3cd6309aa33a25a2c5e114c92cc60668b30935735dc4d58d60967716644a14b3980d64d6a59bc0cd28ee4d6a598c14102f92cbe099923881c7011c07680e2965b10f4a094b29a392061a071c59f0b3a00d40714b2783be090c81a4b2588a60f2a590c24522c92c760638fd4962f03748844afd8cc2199c57e4b158bc6178455d4b0d8d0a406c0dc48a18d5e16642cd86a911421c92581c06902f92bde06392d695df052c8e549cb9396342a4e9c9d307e60fc46ad49d3a4fa359a4e6c5990b3a4d524e5cd070b8a34424e4cd771a5a17146ac49c183d651924dfc2bd269920fe6bb8d4f0b463482069c0d31a21208e66c93771a01025e15b80968a4b4d7c66c44938b0a4bfa241c6af0d521c9a0dfd0cf21bd034e6848d048147101c8f14003904616642cd89cd000615a40518601137645743908705060a42ec1ef840507f6100468d80d31a4235a46b08d591a9e010c0858cd9024e132c2928b69107a20fc0ce87d520c6124c24140d3814627342cc859b22ba100430083050e4226ec2cc8c411ad2353c2658da881472734069800310461abc35480a30e46274c6bb40a3860e1abc31586330d761ad42cc859b0d5226fc4e08c991aee43c4298852921520e8462e8d590b8a0f246968c23206a1294051847e81a7272c4114003939a16642cd80d30c0245743908ac9080a000c4e6859b0b32034c3008305104632246478b6f28e62bda069c8230b32166c0698c8926a6323a069c9cd104635dc0df8307139209bc69b827f01a643624e9c1bf217634842d192d51a9d000e0019356939b1abc2cc859b0d52273430089bb13a62b24393840715de2bee0c2935895f3348469b821519752bbe2cd85990c021abc35487271aaa15ec6b94ac98b32166c502c06700ca18124ffc5990b3a4f524e9c59b0b32273430086af0d5222824e6c8230d5e1aa439289cba8c606fe2cd81be939316642cd8afa837f06fc2f585e1195106fe2cc859b037e327a4d5c6811a6d26162cc859f2851) (ReplayFast.packedGroup 6 0xe43418e3d1df222041558777037109663668b1a84ab26d44b686d9046906d620a85f481c3038485f81b4846b00e401d86570b7d06d625c8903036a0fec36885cb00b6004402f827f122e0954482835f06720a0c3bc831f1172242c7cc831703e208d448986770386413c0548258846b017c03084b9122e172c12a890506be1de445e90af12060a0c19c83fb0c8206d436885a1006e170437585e10c0a541411a85a5099238ba12ac05f00b609fc25c84d104aa244a449d08b20a51a3e7be955a8cb7198434242558b96017c02d906d117a21ac1b7925304061bac25c83fb122e09fc12a90248973165c1fd819f097223ba268c20306de4b9225cc05b0072017c137827f1dd10fee0da80e10b9600e401d83fb12820b3c36c85bd129625142ef89030d9a198440b43fb87f6243c0da86d501c2172c01c803b059e1b642de85bf0bf218fc489891d15fa1bac34743fb81c2172c01c803b0972134443f8f7d11d60b3c36c85bd0bf2271c37583fa89a312e426888ea8ba33c3c2148d9489a303842e5803900760b3c36c85bd139e177c23b44b981c200e401d8f9f115e21ac41584d10db216fc32b84b889a33e7c4538f7d115e20ac2e589b508ee177c47844b98c52188c39e80e10b96016c01c803b00be09fc32d86d90b7a17e42ef84770972270c1ac90cb112511de330902688271b4421643fb8b961d6433089ce84a31bdc21f818303861c8495682f2836b172c48481b50cc226420dac3fb12a603844c490bf127a172c209875e81c309442e580e1036a1b0c372805b006e00ec02f9197115a229c4138f7d291641b4922891f0bbe1c3c386837d08ee142c13f953084a324242e580e1036a1b948c9890c836b2aec2e580e1132a1b3448d9197114e3df433088170bbe10fc83689c481c3038448d80e1036a240c02f805d061e0bfc07085d1121106d60da82cf01c209441a68905124e243a0dac91d01c3172c0da89d5133203844ae84c70b56252a070c5cb036a27544cc803b09a2252c146836f01c20be44a4894306ca3d124a4c03706ca38ca4a1c6e50d8e132c99b44d1836a0a748d741b5836a23dc479805f00ba134414e830f033e00e417f8eea89a323cc26882510b2f017402d805f00c22332268c6c50b961b944a1893b069a25441af828b0eba038445d82f9104e1c3c2cb84d09287017402d805f00c225244b788cd069a172c4a18c2f12b126067be855c92df24f41a6895292935414493c28b01c20be42e5835f124d250ea908284924f1b142e586e50eba50f445d88270e1e165c2ef891f887e270a47bc2cf11d52246128893a89a3177c21f896a836b23dc46f82cf0b961cc40da88f30dca1b1c02e805b00be018447588e5119a164c1d684bb1f4e4794422881111220a8c26841b584a20d3419b88e511a606d47d3468f868e1a3a48cc03f229124560cf952c92233e3c7d1855c920f494c149904f03861c0445548f1a0da10fc4d948e78b26427246dc6430e8920c60b38e548fb315cc3b347a79ba6395c0b38e9087770cf41dd479f9d12372c727478d82f2239a3bec9490a851b7e3be90d68c371b3432184f08ba70d3486a45d180ba00dc01d80611c563c9479584cb1e523c9c2b9853e8b97221c47e45ab86aa094223bc2f905fe24f414580e0887319ec91343fba4a6004c008815087eb0f6428443cb807200ec32b94eb0b761b64304439989163d421bcc3ad1f210b3e36e951c84a3001414582ce848701cc22c861a810b010401e8e771cba36dc042824304a236141cc86571fb60de472c8e810dbe397c10a89191222174c2d18e79087239ca1ccc03d1b6e39dc1cc8e7901960f2a1ccc3991d02174c4784399873209446c28243010a00f46db80411cba078c2d585ad1ce639642148907042a49ac72f439984a236140208e5d1cee3f6c1bc8e591d02174c4db896f0b460fd41cc8e7286f3078c1fd85d10c09094601e92e71b6d090e01e8db7048636140628476848709441bc803d1b6e010472e824f1cde090c72f82151cb2077415d837d1cc511de01e92871b6d0fd61fb83f51cf210a473943798082397401e8db7049e39bc1218e5f06f239a2128c0411cba070c7bd8043123e172c48a4085807a36dc04280c71caa032472f80411cba094416b83891cc5094601e8db7010a031c72a80c91cbe0e047374085807a36dc0208e5d1cee33b46758251010a11dc7c645d38f1a1a0472f40858156008400f8083010a174c89583d884a300f46db80411cba39dc6768ceb0496094423880a88f1b010472e803d1b6e090c36fc1df24d50f2e1fb8469095d0c6e94f879f044505fe1b2835d161d03a6932800501d104ee3d38a70827328ec09d8a3d02721b5c51f800514220d1c1a986de827704e40028a11027628dc36e8353147e0d1c36f4139863628f40bf8139147e28bc3729193146504e618d8a3d02fe1b940028a1105fe1b0436e8a37079604e438743cb8dca4cd218dc0050dae0d4c0028a110dae28fc1a38a2f063629041e58a2d0f1a155c5188ae514651e360028a110dae28fc1a38f4087971b6451b800514221b5c51f83470636290497c90de86371b6451b86d7147e192451786c10d4a43d45198b1b145905fe0028a1105fe290436086a5147605fc51b86dd147e28bc95b88ad104e530ca358a39063628c20bfca3b0277001450886c110be)) (q (ReplayFast.packedGroup 6 0x18421184af1e25089e11380e11266198c2cb815712721b3c24593f71201089e113865303e608a420684b90b2e055c115848b139e1cbc7cf88af296a46644e1422b80b6038402f827900c2004c21184af002202ac2cb8035045e0b3c10a822b1af108be32981f300b6038402f82790ce210340308013084612bc2cb8157006e00e46988e251dca34bc15682ab10ea3af444088af0d121d044e74229845e08a2113c157122e089c48e422f8972165c0ab848b0912273c48b89ad0d9e0d2c2ac899d13fa2692115c037006a00e46c08d8d1b260aa4118822f09ad08a60ab822b139e193c2cb86cf0e5e19c402d80610026108c25784b900220384055805f013e330c89688af114e534c07c827d12b2378c1b882291be50b3e02d80610026108c257801101c202ac01c82ce8457016c0308013084612bc245822a859f027c6eb422b81c2016c02f827d04d63c4a113c6450b2e1cbc367873f09161914338840d00b601840098423095e12e400880e10156165c00a805f115e229c40e882b0d121a0c2ef822b08ba330c1e1933129e6089c0e28ddc8457122c3228037007208c4115822f266234a46a58cd31a3a0b5c1548d3c837f0994a1c4013802612e20c2c03900762c12009c013084e038400986e9122d004e0ab801301c2016c02f827d0b2e01740c2855b1f520c3c4ea82ff1e0506160ab80e100b6017c13e805d059e26ba009c6790b2e038400a805f068e12b43788fa9037e190c95b88af116620ac3ff8185071a0e4417c8179125a41ec9fa89550bbe07d400994f3038906162cb81bf256e22cc3ff84ad1f520d1c070805b00be09f402e80370072061434781791c223acc15483948d1f03841b0892c837f12b47d48597068e1b3c07089330d1e0d840df468f935a038402d805f04fa165c02e8037007206140bc8e1105523aca0dfc38d037e1fdcaa98254895b165c070805b00be09f402e830f095a148e2648aba895b017c02e830f0b2e038402d827d095a132449b44ad8b2e4adc4538fb9110a52fc33c859705fe489c4ad42cf830a443a009c05d00260dc482682930a460bc20fac6fd06e242ca0abc0e12172038446386e902ae00d401c81879e0e365410c8ee882af055c167834d11a5055e0fa82cf00260d34008815700b601740c3878d1d22052c47242cf859e0d3a10fc641043d0f5e25e877c859f017c02e82cf061e12e407080150dfa489c14983710ce64caa167c4b9069e2c1c1a784b906e2005402f80e1038a12e437886d7059e1cdc03091e70ed218143158723095a0e6614982f683ff1bdc2b98fa70e46211c2ef81fe83eb1a3c0fa93f30dae0b3c015805b002e017c0308399133625844c886f121ea0f5c4bc84af131a0f64302848b0bc21f347ae83c9130d0e6601588fd0d1e07d49f986d7059e038402f80610de243d41eb86050e46142c36583991246459c49546cb92be459c4bd439980be0b3c03081f50dae1bc41eb860500b64fcc87a84af0d1e00ec33886cb12ca26944d183ad07310f5e87a8013002e018433991992102156426183d70e633f3c17085dc8d9712ec0fa86f10d1e4fcc36b82cf00be018430287230f9a142c8b3896d12c622dc4b5468f83ea4fcc167802b01c2017402d805f00c2423c497898b12d21bc44d090f512fa26d42e9c48b278d1696002931683eb0b3c47580e100ba016c02f8061119623cc07090b903e912e601588fc83eb07d41358263122d07d616784b90a96169402f80610c1607d44c883ad12d9169601d8f0e89730b3c015801700be018430581f513a23c5c2f189c329e646448cc855907ad07d62f58f1c805712e485f88c700560b3c46788eb0b4a07d413580e100b6017c13e803900762c1486345a58972038402d805f04fa00ac16781f5007200ec4da85a512b2174c4a28917218e172e3748b048b4b07d433785a5128a221483f88c10ebe26922d2d0bf097323bc0fa84b9289a23dc01544b983ea2aec1b18779157607d4135802b059e26e4070805b00be09f401c803b0c8222f44158b05290108d632083630cde41a480c903e805708d4070805b0072017c015827d1dd100ae01589cf084f09ac0fa42358056273c0fa826b0056169485f894b123a169401589cf03ea19bc39880e100b600d401d805f03e6191c0cf8279137a3c3c6ca8d350db212e411a888112e6109c43a45a58056275448e86e50056273c0fa866f289a22741b689bd129622f4002882b0971132617f8f04897300e401d94eb0b7a18fca27436985060da20fcc6d70e9d07d6070805d00b6017c03088ca805703844778661097213242e589290d1e248407089011f3e22bc41587c5215e0d2c461805b00be09e43218037006a00ac01c826f102e4fdc2d285df03f207d4342892f033e3e446c58e1907524f3407d878a8d1f03844808005217e08d449b892f0bd6205a342c039007653022e5c4b911de132434792148b4b038401c803b0d0a43b42ef94c1125d132636086cd0d9608d44c544b989720d8c47784c90b961694aa689948d1f22e43bb94e28b4b1a3c26485cb11de190c33089710dca0bac8c288b9066e1694448468f91de54ac45385f59efa1de22e5c6c30d9a2652264c8ef217e132449d88410b4b275c47744c9899222e43bb952b11bd13263bc88ee897323bc070892312520feea95831f8d1e229a18bc643006e) (ReplayFast.packedGroup 6 0x1fbc5cf875d20a61b8c376866f0cba114c3bc9245207e15a4559859b298a23ac39d854f0332154420c874b040e18f2262c337117e1de43f784c5173e484a43bc5690aa223bc43b88e50ad2153c39d874b11be23c47ec832306563a7a478c8bf11de21dc47284c5898a1de47c991e120a513163bc903f1566066647887790ad219dc37994c50b36080c39d8f930eba1bb42a887490e960d3431e93ed0a9e107414d841b1fb21afc0cc84c509823022478c7792491239645f903f14721de47c9875d20a61bb4472866f161523be43b88bf11be1de47c9875d20a61bb4337820911d72c2c472cb8b209e2e72104c66f0a6a239458c4207840e082439d8abb16561b5c40f8fa491cb166c2b48b2b065e070246fc8bf207e414c3308ab290ef22fc3f7921b10ed22460fb866104de325ca2e460b867a237a27fc33d1e7107063808675298a40f41ea92210382078c08b86b7103e10848d08485080a032c0378f8d25ba428432b860a822f488481e81e303820f543808675298a224427f9503022e04dc40487b70909237e3218745115e229c45987cf1f721ffc2dd4031805a00c4019802f1c3a35f42218e1a91b3103c8b848d38de21c9a10dc02d006209bc10d48cf81a212ba465c3fd095d231e19e835f201e22e47cc87770e861a547ca41e1806200bc0f04813a63a204a461c5b31d691a8e37686a2916f0acc86d822083c320443ef82370d420aca008c01103c11ede00887b68d5b0044356489180222eaa444c0111fa50a560088294910b00448fd487d8022424a147c011051d21ee008908890bf00447e1484180224a3a41bc01123e120860089278903f004487e481b802244021d1c01107450c260088308902f004443d429b80220a6a404c011208900a6008802880df004403742159b36085477748058e7235c23ebcbf703711e3633d867303891e2e872816d02ca395a370c5690dc1193e32791b48edf1bd4a9945ab800a16aa005c0430015016605c80588ebf192c58041718c8205c23a0c6d1179d083e308820e89e31b34278473f8d6e030a374c73b237517de36885f689af0cfc26b46cb8c96521a23cc6c508f111ce08d84728d4f032c9ee407187c201c201dc42100751a3e064927a8d0b0dbc483467f83924f922e8c4bf29c1172e00291b6859700141654085807e0212083c6a70d521aac35281068b7b057c40445bb86ce523a2d5c28b2709165e0028fb08a471b9c99645058dda45f20ccc20103311376141950e89af1b4c9b344c98d92217a25cc647233912b6399867e88f31b94a1e447381ba03fa168c00505a1002e060800a88bb3b7c7a581651c111166761837f1e41109e25e84dd23f2207441b43d985ee0bbc078945287970d3429a43b382ba36d21bec15b1cfd0d2e0a591dd20ed0c6e35286ab0a090c5e09581290e210c3e0bc8ffe842f3e9c10b9078859f0b8c35f418b83160c6a166c47908e618f2156c005059909e609a93a5255109967fe847927f5095640f8888846700449e24231805a2012117c34706922762115c39707c20eca113c3e900660304094877e840b48d42b141858b8e206c22d41578022180c7e140e982f249a43bc40e1805e00b46bd40c3827a03a2055c305000a0a4c7ed82cc80c3198c415881d0916462a02fc12d01860b9202ec64703e6099410e405b80b63b241be8ebe80b70e24791403b840a02940454039864a03b417b4035802201bc84481ed0e4900ae00880d71f864224392401785e221f417940158d9a4544a334013a39a449490040118022004c0ab85aa802300ac47e86fd06e2005c3b7801101c2016c05380152172017402f8061119623641b08de0802f016c02e803902fa038485c8035118e1e343d4401581c21ba421389168027055c070805b002200e402f8597002602ac113827d002a177c00b8939139e260c4b9868504d626f448e819f013e375200bc0150bbe038402d805f04fa089c25c80130b2e017401c803b00c2005c491896d12be09ac95b8643115e20aca58848d12ce06144b485bd0b761a9436c862315fe0c3c4b8853b22090616113801712da0384491826b002a016c02f827d0309005e00a85df01c2016c02f827d007200ec3428017122e2404487826b1609005e00a85df0d0a038402d805f04fa00e401d80170b9624ba00bc0150bbe1a142cb801704ca07cc00992b7115e485c3e7882112f9005e00a85df0d0a038402d805f04fa165c0ab8039136a1ba41ab8ee2802b038402d805f04fa089c2cb805d002e005448b90c70dd209541878522802b005c00a80e100b6017c13e82270b2e055c02e806104d600dc4b9891d218e26f41e585f9061e13244ea40378fae4ada00ac22b002a0d64070805b00be09f400880130156165c0ab8037007209ac6f38e271dce0aa4a1290c08457089c2cb896d0d0a08ba00bc0e10026165c0ab8939126624943678663102e240200ac4b90022016c07080130156165c0ab801700c242041ec8015127224cc49286cf0cc6382c18b84591ec9005600a805f01c212e484081c50456016c13e8011002602ac118826b1bce3c2c1198efa8463165c117c9b5218e245a115c039007616f4a1785ba8453188c3b4422781c2016c01a803b00be08a4113827d0ba1089e009822712fe038413589248453004c113897f01c22494135805b01c2017c13e801300b6))))) (q (q (q (ReplayFast.packedGroup 6 0x166440789aa92c34eb409b88d1276e101c4d5493792c2273449b4149871205224e7c041006636547878f051d2a073447749cd82ba056c6dc4925924a27340ae815b1b5d27366e481671c9500d6064803486fb0df476d49af935e271e911834e935f0c144d7496f84ee40ec1aa49619ca237340b38e8a9247258474a437d86fa3aaa14ac6bf05b60b8414a872500ae478a1d9c96f12460ecc74649c5a4460d4a4e1cfd11d7526f6754815b1cf90ae615c91828497092c7c649b98ab6467a4b6d43120de0544404896c936f1af417949b59ca605b46e749b38bc227aa4d7c901051651824d6d2d523a9269696a844693471144010841d237d268621f897e933b0d5c7ce44478c4a18cc223499b845e27c41a28a2693330a2c1654125807e04924c6c06d1319265603380630a7526462038609131b01a429d496f9246391a4b3c96f12ce26224c5d409186214ea3c6c1950f19262672f815b1d25260e3f3844a91a304dc4c147ef91a21fba4c3cbcb18322f2c2458be693071ce408c86fd25d1252e2d293748b4717ac2f38be8823f252c08f44898b4612242468a4292ff4dbc9a7471587f20f72389c7130d1a1c5215bc0d9056d25f62d2835292f709bc1358ac692f3547c2f58b708d9f1b3c0dc49698086010401e8dda806700bc019802d1afd24d60d492af12d104960218934823f0494706811f1c2525ce960946492e3202423d496f9d5a056c74049678d02259a1edc47d07f20f6a4b6c0810901132e27285dc8773132c1dc49679d46056c73c43db8cf2120423e841f07b51e7e01f896687731e7c1dc8dbb02da38fa4b5c15b02c63a724a5c123129525a62cf86be92cf010c0208e5a92cb01240ef806e92c73aec6f481611cc1258675d815b1cc11e2e3c58df91d920584738495f8c5208048f54945928a2a8a4aec62b0ed104960928123023639324adcd3b1a6e1afa4acc79d0f224f2a265c3b9099605940b18daa92ab25547b783e71ebd25561f883e31ec9241e37b890692a705846f249519bfe058473d494b825204747074949808a031403749458bce320a156c1e503d60ab24a1c6430d862c324a0cde91d76057474a493d84de09ac565493984c224e487b493b9d4a3b4c0ad8e7a92730e1c93045478c12151c0374189831206da49bcdc102c2391249ac03d1b65044606e811092633a140b08e0a8f33034425a42278f32089a497c6d91f5d24b60a093ce91df0fa485148eb8c4a18cc22548319dfe072c78246e189761b8230cc4bb0c311e5601394568a3f49bc508833b13b1132e7218e8902c236fa1dcc3b902d6057c0b48dac87731e7c0ae815b1b610b3e27182ce801b0034418815b1b6d0e8612691a4801b3a3c4188dd0800f429c2658007001a1e52169c3b90d7d03360c093f31f521bc436b8737126a15dc2c18581227a44ec3b591990e4e1c8c311862b05f23f5428f874f00ce033406382d3140a0b648e0921d0d7e0e842d0919b0b7e0aec482866b126224dc496892f11de23ac21492b51b4124de7a98f691c6e39ec95a8f5e926b060437886d70e9a1d4431194350ece15ec393830512670dc41a7493196b22c445bd941d179924be6fd8ea102ce39d2496cda308523d5210ac1d303ae3ba20c3c1871b1e0852495c2ad069d24a61098312924f0ff425a47b78a52430a3dac6451056205421595150d050696002859b0e024ac20d1c13f01aa08ca047c005190d013602287b6801311cc3ce87910f6a06940d1804d0012023a3f7c6330c5611fa12dc01d014d021e040808704b5144e974851284bf135406e90a484af050429b40398a6a494c149820306ea1bf433d82ef05ee095c12f8039026a03243f7913e9063057441841978b3216fca6a8023032e4a0a492cdbd1d0e05847204923821a3a340ad81611b85248651a814b151d247e2d9930e8adf213c2b7491d8296420c901491b8dae1d44252d1230a9d128e25284a300dd1226248848914c9168e5508a4b0916297a10cc2190b4627a248bce951d4a1a0475843c787920f1a489cea702b63b5a487c24d21e618f2349c60f0d261502486c6c315d5242e96391d88db72d2436d4909897a0742483c005060a1c92482c3710ff5240e36b912292030a2c18282ac91fb17848fb48f79c5a0aa4776468b8c8a1244345485b962a216c97e44258cc207dc137835f067616c4448929710fe1092479c67704060dbc0e192530d0a41ac040825e91e301ac8e148ef9cf610a46c348eb9b0610a471b41ef83d207bc15648e78ca64032472c7d110e1237e14188e6912b2d9c5ba86d5187d21de15d81a89083031c9ce4613817a4f2a18bc0c10e221c3418b91b08427185c30982128fdf4f2408c4795a79a10a43ca469b8b321b6435f4619a3120662262cb41033110b60cc875d20a6212491b434b842e46348b34199917e1d7445f819920a5082637985f9040f1b643924199840e19b430c869b117e1de42b4875703321fbc1048565112a3d1c1b78b8a8413185c10388bf207e1de4559866d0cde1bb4342834b11d5081e45f903f0ef248cc559924515761bcc32e94c50cda19bc30c86ed0d361a342cd87ef16962cac49a893116321cdc36b83d524420b242fc8b43112a23ac103932f1886130421688410cb22c4a0ccc8bf033221dc3bc903f15663e4c3ae90530dda19bc104814b11d506662628337117e) (q (ReplayFast.packedGroup 6 0x449c879876d226e09349f7865912070d5449c48d192a2438c6f547d387b61e3612282768efb100c8d44257811e284412b462f95d644dc7fe453d921e3e3212bc2570987028c965439d880614f212bc08f04ae100c4ca84ae84af0cb424c8257011e26544b0432d811e09ea12bc141011e028c8cc83db0e2a095c09b93af28561fec16c803305ce25a44c889c3140a048c13889fc84af028c8cc808f132205041dd42078b1a09ea0a0c08f028226540be4159880615fc29e408f82b2452c37880a3227618ac0ac902d0e72095c1bd83051202023c1ce820685b712ec3be4257814644f413b80a323ce470437880a3227618ac0ac800504ae14cc26182db0c460d54066902d2a6a2574468832c89871ce49e1432d8de20014392913b12020a2c17981e90f19095e2a7825685b7028c482415982b2028c89e8276840f45b4952820682b31f4c051913b065a0564816837b125a18ac89e91e70e7218bc0578021003a147c8b684c321ee1b6416d432d8c5e1f4c051913b205a0dec196892d02a62732317c7d301460564481899c82b3028c816913b0fa60dec0ac913d205a479c31789531f7e4fcc1a94953a05a44f4056462f8de21ce419080af00420074580916c86f718bc311844f089615fc1bd495192a63ae20acc0a3065a40b489d87d3125a05644e6437b9f7e1f9a196c6f10e7204dc08c802501e203bc1bd4159a27618ac8f386f10e720c941a986d7065a05644a8916c925b18bc311896f1f7e24b44c1496f8b02161496647d381461f4c482815292bb15fc255495392a6397a4a8c0f30d36516ca4a494187da0f9c7a7493182ba381a42cc123025238aa3e9c0a30fa61b5c2a9922306a621622a6c4ab0a9909c64e7838904e22c146cc47d3814644ec31187d3138e1d3c2a948d18e422b2a006c00d1d5d1f4e05187d32446216628f8f3c8fa7028c89d86232a6a27123b1d0c524ed095e051902d04ad0cb619681528ac316fc84f451993123ae212bc4ab04ad09fe0b08e66831f063c76140a384fe054c051444d9cc2058c786427f86e209fc051857b0ab64ecc3c5888722ad09fe13f827a8777270c49889630d020a521bdc69b22d909fe05193b304fe15ec2ad837b0cf6455c3b2878a86fb050c29b437b8146054c378922486a30ad41a8429592a23b4a13fc27f01460dc40a9427f8de248ba12bc4891ed5028e1bd82570af215cc051827f0ec61ce44d280c284ff095c051813d0ae615e42bd855b06f609fc14a929b2856114214ac131077109fe39c86f1286a18ac06140a384fe26544c682570ab6028c94d85790af627349d68137276e221c20394090a3227f4340894084ff095c299853106f64fcc378855b01464a6c2b985790af61ce413f93ad274a009400e80ef24464f0434d83bd2906111ca1a82950b4a04e41a983bb289109fe12b857b0146156c94d89cc81470dec12b85790ae611441ff855b0146268c4ca80a904fd0b1e228865922de113420d83bc84ff14ec09b837c81470dec12b85790ae611441d3800107fe028c9d688d1004a1b641de40a384ae0dec2bc8573259a50d49f9845107fe156c2bd89a322fe09fc1be8aeb015e02a456590dd049e019439080a30b6643dc163851e88ff525c4ed8349147d0df612b857b0ae60eca13fc45107fe268c13f80af21ba0d5213fc6f1126e25bc4e942579f7e4b4413f837d1f7e1f9c23693b1080614dc0a18257089324940a4c1490f4d0df64438fbf21d609ec37892d104fa0df4953871f12ba2b2a1bed2d11f7e09f44e8837b0e7211241be86590ac219e43e9437d9f7e4b4413e90eb04f61bc4917855106f911269688fbf04fa274413d86f106f61ce422486592156158433c84191f1a112c8ad847e88934b447df827d06f63efc2b08b0d0aa219e420c84070892268c42c47178e2e3c72586c55113fd2c1e75d837f1e092c1679288ef1d2d273e4e78efc9603130c34d4afd8d521aec35c881a8e2f3bf42e28f10889f188c227454d8a9a27fa2a3c2db0e490dee38b85730ab62bf42a38edb1e7e3aac1c3837b02ba3c647a48aeb1c091c5e2a7827b1f7e275c37892d115fa48bc96d837d8e7227fc4e8871706f92bfe36b875095fb15ec8e24aeb848a3ff249cc93921ee3aec1c28f0492bb234416c895c9597270c48b815b1276248c3408e84958f292c7488e5702d23b22525ca4b1d3e058c7244a4b82be45da4b0c8870159151e2a389610ae609ea398d0810df21cc2502ca051c51151e4b08547142326544c692da8a8f2584508827b0af626544c689ff080e151c09b837c9423100c2bc853d91e214f2502ce3d0d0238da4bec15d1bf125864b086f112fa04f42b989bf0a6e458c2aa497d92c21bc439c897c857b001415e872493ff3dac78c86811eed25f66b680c292c325842bd857312fa1b5ca9a862511a20df24fec9c3122e05746ff49d5922e05746f449cd8f4e26be4e68dc702c239224bec9610ae615ec2ad897d06fa221c432497d92c214cc2b9857b0ab61bc439c897d0eca0ecc9d682e7274a0094077922327821a6c1a9890703de028a4bec9610a6615eca1a862b07724e944be4961a5a23efc96d854f1f7e275c37892d113aa1b5c8b78961135d27568e28fbf13ae4b444ea49d7880612d24eac9d106fa4eb4078897da44625f24e9c9250d021e9c49889cd0e420e2474b49d18b36) (ReplayFast.packedGroup 6 0x195c2ff84230e361c8437a832708960ed405085510e6e030c07089cd1496028c02284df059a0c8c01d40a18e3614bc37a84070986055444480f301b202840a8420189d20802070c11f01c23b4c75d8e171d7e36247488e570c26075c01f878f11de1e6c765822311850a46681815b19e50806315876a81330c9c15e840301323f7c29f81370286015403487eb27b64e24100829123821e2a148c2bd08060c9c7f4809927b64e247ef87eb0a7e01a402a8143026e080425a8437083e27d42a887370e9200341dc84df09ce153401d4201880612d421b843b0832114407b82c702aa459435984630dd2257c49540f788de10dc20f843b0832154439b84631f1a020c3748201103e00a41a7829101ed0cae2a78326857b081c19384e709be02647ef90eb0cd215443a4827c8133060404c84e91dbe0c9c195809909da13a437a82bd13ae12ac065839d0c5e42ac2aa42bd8a5a0c9c1958fe9013213b427486f5057a134c21184371ec618dc7bc8f1b1282076405f804300664ae43ba877f0f1e20343ea86811b3e09bc9ca4681872e4afc1e7463789c6048c42c8cdb0e3e4aa2195c6370133026437a83270d02153c2618679058f055421d82c708de020423186a70656142435594f68d03026419384c3040d026604c89c30a7b028c22887a681330c9c29686690132056c0b08dc7058e032c228846f096a25ac67f843b0a790266724815d013211446dc42bd857a4992261c6f509be154436b827c874b138c27683a5098519e6aa58ede8baf175c4bf445188da0b1a0e3c1c708a104463cb87a102210c9e19381810d021a5c5868679282d1a5e8b7930713fd1a061938403030214fc33cc143240919a6565863789d2081a315c6fb0e720b3a074c36501d1174633087d687b31af41ec424387c6090a0f0c6d503c1109632284248a8f1bbc41c446186de118214ac7ef0529044608d81108a631c849eb441b883647a228dc1e710ed12fe358873e889f1bd43e6441f883e17421ffc665294500ae201802a820b04f408241858cd20612118c0b90461090e05e824286a3381476d815d1d550c9e2988721064e0ffc58643279ade35b41ff85310a5a113c96987991eea11ac3a382f5064e0d42227cd6d0a5e447431589f5095614c439c871f0e421bd429687a30a8e137c25f905b089e146c15d89328c5735bc3158f748c5f0b543b7462b8a6214bc88e95010e3e09e4236869687ff14c41ff86f50a621c7c29395350c4e188c1ed87370a5a18ac35f82b50c5b4ccc1a7462b89be138497743f58aca0fd22d1c489126d14c679481810a623c6213ec27d02a5153640d8321077100ee1bb803b0d5914c61c48eda82ff0d840bf44c3808e138c35644458dea138c5db443586ba54da1ffc72113fd0f6e3548c8c87771cdc061439d8c5a18dc242437b81aa12ca07ac3ff01e90cb635294ee84bb38ec12e8f2a8653016c5838f0c858f032c3f342a988fa433414ac6330c56120213ec73b065109ee39290ab000a0d4a12ec2a91ded095e05e8958840f3db49618f1a838f45bc1ff82c729d9023e2d1808e82b3404480c865a82833b7475c86811da1049697a8688819f26cc4f440c5937a3b62051cedf01333abc0ad8e8280ff130c03f408f97de2faa03fc0a300fe02649dd8131011e18bc006408f811e01fc09e9411014646644c88099277604c45654099811e01fc4ca813d02f9023e051913b00fe18ac3788739018501fe05192cb110e033c4c580a32332023c04c807f065a033c4c893af110e34ac46880c4819f0264047807f026e028c1968119003a4ebc4438d2b11a21ce489d862b25da445c062c9c3122e27f44ea86811261026604c807f026e023c08c801d222d026603f8137018a504404c80a3018a01fc09b86fd0ece50aca4140c5813201fc09b808f01461ce4378902d22760464311862b004a03c407792e92a6a1a6c38f916d2906095c48289028133023c04c80c508060e7424c88ce818b0264051872c813301fc09b808f01461ce4816913b0232188c315953525da153429888cf13fd01fe047807f014602640628445086a05048cc843d24ea0f6c38a8423019e0cb49f3827d0062071c0f681eb023e4b442b48125052a255412e40c5811e521403f4099865a028c04c80c50776028c047807f065a18bc88983b2818b0264047807f065a028c062820702b1031605180c4840f504c2c64159873a09ea0a0d137047a4fba062c77d040d0266047807f01460cb4889902d2536003203fc32d011e0dec03f81590146466439c876d2536503406292752006467c12686af25c24a844c88aca80ff0dec3e9890f00fe243c05186790fa6100c047837b065a05048cc92e70131243e051808f065a4a6c4a8845d076647046f78ede8fa7028c1bd872d865a081a1ddc07f040d056621e815881331cb404c437b814640b404786f1253644ec315832d0e720dec46887d3077601ec38d946891a310f44ae47d3814640b4047929b065a27321bdc0a31ee90cb6598808e84f746643e9919e84bb19aca3d80c1016e374a12bc4030b0a4b4a0a0c25d01a21632047c0a3011e095c0a081370dfa1d9c801853b07fe0dea0a0c08f1422050404780a323322644196827b132a15fc4688499227e2b2a468c08f04f615fc3b6c0a3233226441dd432d8146023c12b8141065a163425094f511a2))) (q (q (ReplayFast.packedGroup 6 0x41402b808f0062036408fc031187631a419b8c910d9a1d0c453905521ae2d3c60d410580ae023c0188bb5187627d460d8c69097607444438b3c812b53446344057811e015c04a803101b31bd436b83710ed24d04311832f0e99025601883370a1602546248c35228e2144056d02f0eee02b204ac057011e00c42858905277205e404a8c7d16d646cc90f409582f221b455e405780ae023c01889f517fe2e5419b8c3502f2052c3f488871645015e04780570dea1ce406186d70062080406c8fdd050228ec54a833706ba025206cc0cd13ea134c8cc913d02a603641878a9481b3255c5d48b8b14722c2c0bc851902de3a3c70a8e5504ce09a41e281470236246202bc031066e142c02b8c49172a036461a4057866e142cab5805681eb0dd47f040578062142c02b40e18eee21c206cc35d15de1a5463740ad8e8a1a4c3a140a186b6544a037c30b00dd023e04780310a162a8403eca9506ca01f48a3409980620604550815302f23a4451d814b1529025e18c884e811f00c455f407d8a72066202bcbc129e231f2018c07d006200d69a894628063015c03e8001074e00c44c280351142217447540358b32166c6b08035011e518a01acd6100020e9c35785990b361aa4296852f006a427c14a883f130d01f6018809900624c9c05687370a5a1bd429786d700fa137c2748fdd04fa038401a83b880fb025c05686d70a5e1bd4296807d0e6e015c01880a10cfa03d420f80350cfa0aa423e84810d7a012c21086ac814309dc0184097823e00c404c80ad0e9200c4993852d0dea14bc01a80d909d2130c4e6407d80620264018807d015a0414273932709d2137c02b852d0a5e1b5c01a827d0b4501f601880ad0292025c39b80570cb2028403e81c6812f00c404c8031015a041427381490a9e1cdc3a48fdd09ca14b43a587490e6e09dc0aa903b0cf60d3c3b482b50116025c85584330ac103865db80e082ab079415c41498aca04160828f74823f149c056410581b2026401840f7a1de08fa070c321069d036606c80ad00624c9c3a486f50a5e14b401a845c81b300c4297852d015a1d2437a80350e6e4c9c8e080d9001900d60228034815b2f4426f80ac811f2514248808e81b313bc16740ad80620d5c1aa80990dea172a050c67b04ed02663018fdf20ea14fa04bc24704821772044ce051db605947a4407b82be3d2a02bc03100f6180ca3280570806022404b853e811708f4123863c80f701ec04592ff013211443c540998062100c3aa808b00f602640228469065a025c301853e81334bfc3c540978dea14bc015408b892600c43c6855123820d42044c6d70a7d01ee03d8031080604dc02380d712ca217c43d853f09de42cc13d407b89da13a4018840325b21d5420c8277048a3eea018c03100f626ac2cc859b092635dc84a8d1280f700c420389bb15922bea018c18100610136026807b02d205ac6dc407b9b8e05b4724404d9bf239c40b38e9e8063013404c8031080e505c0348609026e050c5c3404d813201340189417026e062a026c099080e0c9c0189389282e4c1c0348143026e182403d89cd009a24ec49180890922122c551819117fa016c135903d049e2c7a044c0e102f22a8c0c88bd2809b101ca0b80690c1204dc0a193071fbe4e242118657023e038422585af009a292a03dc0990062101ca0b80690c121bfc09b93071fbe1fac4eb929d207a19d432b807b08a2142435b824b1fb101ee01887eb064e3f7c4eb843701324c1c32b8407282e01a43048675253a106437f848509be154439b87490b7e0ae435f404d8866028c1488fdd01b20e840568253135900ee1cb83e1079d00c619580990e361c8437a8407064e00ec018843b00f6181402684c302aa028404485cf0b9a022c271827c809b0c9c04c871b0292026439080310a5e01ec026844880f70c9c37a80990e3609c4018843b0e4207a4960807b09860554050808908ce025c271933312020d3a04bc1e301171bd44db850880f70c9c01884372582026403280570dea1c6c138842f0876101c7f485510e6e01ec07b89cc80f713b427483a500f65004045407b88c6020c1d2403181321c6c29786f5080e00c404b80990e360c9c0a4803b0132101c0188605064e1c6c39080a31246137c272805b0aa21cdc7ee80d90aca19cc398403181321c6c01884e3020a0c9a018c0990dea1c6c018807b03174b9c4e6407b80f60282018c32700622734261867880630c9c37a80990e3609c401d829b03c607a4390893b014613940188e171d7e3a4475b8eb50f52062a14dc081014109c61dd8550823f106487740d985c240f2018c0a303d200c40f180651496036422093d50042029c054824d05220b3206cc79f023e09c204bc0a100f6036204ac14b05b500ee04c871b064e052437a80990e3600ec2ff84070a5e025c04a80a11292273201dc0990e360c9c01d814989c604162a884450c5900ee04c85ff0e3614bc37a803b009a19e426f827d135e14f201dc3270132101c2fc803b020a195c2ff84230e361c8429786f501b2038452589cd0146248c1d0804509be139420d8a4b0dea15441fa87370eca201431e829b02f20e244908e96820b1bd408293a1097e1ce401283f481b3028404082b681430554a34403b813217fc38d87210a5e1bd401d804d0cf2258c26f827d029100ee20c809913ea) (ReplayFast.packedGroup 6 0x97e12f8ab2861729dc536830b145d0f3e1419209145103868f9875d0d9a22e407089e0876b494c15842ad855a51621c3ca89147a2424505437da4c6299a12fc25f14710dee54c8a5511b22a2a07bd03b0561032600080c901ed0506006926d12ce0502189d01b29650b06a7186cd0d8629e2138c6e5180105ae16082711d1e05ac6e842c184e23b1a12fc60b140d092e3668af4844f00049994219a9c64adc3668a16842719843368a6483f3544451741eb86b2092a0f3c339076904f62be837a81b30f6c1e740d3867a38e203cc33901b1012619d8890807b1ac41ec4035a02644a482e401186261854109400794a60eb45564001806a001c000803d00210006003899f000100f6000857b1ad5001e00390f08023060400040078d5e1aa4393841b0003000400888b4800318d400886bb000e00f49dd833305821894354874f0e4200041d385991a8e20fc071403d860a00443128007007a07ac0a18001074e18cc948804901a64ce4223840300f22332069c03d252200440038721290a00042cc8d471aee32ec10c8d2080f3351c66c82ab1a41012603c803d0c4a00041d38633009227042254049807a001c948801103d61c847fd85350c4a1aa43a78001074e16646a38cd91a4220fc5aa82ab16ed00f60088d130d521abc35c86bb1a8e0e1c4ad4011802235b2015ca7715560eb45284011800e000c35786a9002204f44df81e70055000e2948002805714dc203872480231abc3548011007a1124015403d807a1abc35480110e4900f60038049007a00ac00083a70c661894889844b00f3079c2a740498b32166c222403d8022001c015859b0b3a079c0019559007a00046898d611a4233646808d4303a6089c111402b9aaa004600386af0b36167435481430e420124069857f08060044001955900f200ac47688e902f2272a03cd3ff0e4201e400083a70b32102a069c049000e1c8403c8001074e18cc2cc86250b36167c2ce81e70006034caac81f915522aac4e489ab28ea2c9c889940308962f2c6b041f9800242f46904049800e01242bf800308060df2069c72100f207e2024c1e70b36167400380032ab21c8403c8001074e1664069885d0092272441f8aa883f300041d38599107e2a72069c0070e4200041d3859913562a84555817901a5079e9b58006807b00f45938b44800f001c24140e3955e0cf451b4007a726001a03cc6af0d721ad42cc86a903ce0aec49a40079ada1894003807903f1001e003855080f3038c59686af0b3e1aa428d872300f20f7a071d357000e00041d3852514e1001e35786a90e4e001c35785990b361aa42178722800f1abc3548727084215a400390f10b32166c22880e304be4572228c7050ad200044118d68807b010c01e8cc080931abc35a8049164e0b7457e4007800235a41f58705000235a46b08cd9000e32ea1efc001074e149457c89e084bf377c1ef870500020e9c6b485251ab2336412f8cf0889301e4392444583d2203a217ce0122b91086904934c883704fc564817c881720fc57c89e885e311b425541cd839a20c2125c24b02ca057c6e342e185c20bc21bdc46b06f500c6018807e80db519403691a887eb0d3c3a843db8dea14a490643cf8dea1b5c0fc80030e4d0f1637a8108877f1ceca5e404b8a02012c41043bb8d4a1aac28141c18b360702089c5f9125d0426085810924ca044a1dcc97b15a10c9e19390d6876b1b9417f828306be1f7496243ab863215ba1d2c4a312e1065e36c819687431c04230439d8d9a2d821a8c67704710d062f589e8865b10a47ac432b869e1d4a193c849117e1572191c64704de11dca2385df134d02369918689011a102ca9243218b262e32037c00500dd0c3e361870c80df01bc393430b8cc21bb446341fd8aba1f4491d41b78bbe241a096c5950e5e190c36185e70dce06e44a188af115a21ac41588270be6171c34194c30e1a072c1e2848f08aa04b43c0884d0f7e07ec0fe81b685ef1bdc90480c3229503e6245864506b652c4a6e80f910fd0bd633a947e85c351d417b42db8bd647da167c3f128f50b36379867700c31914030418587920612163c5e712850af647b8f1e8573116479742b785263e2a154d13d259d07360e681d71df90a6e0f381a8852b51944e081ed0e51065e3ca819680f701ec76f429187fa466a13dc9c127e109c6138815f075509c674e81651b8909a606b92dc84cf1c7438c86be84a7049c07f424b9d22374c0b58ec8848f3d2c0b18e82811f023c4da8ec4848b1cac39386d9261908f6034923884770f041df806d27510346068941323460bd2100c5df0bad069e2d681a7252907965118abd068228ea0e3c0052561064632f885a83171b94a0d416f8d8a1c3a0b6d437142d058639a88de82ab198443c41498a2a24420a3c28b060a481c37b9460823f194411d406f861a01ba082c33d14690366372835f050650847c44099897624a204ac0cb0965023e047816302c237d2047ce6d02ca36d202bd4af2ab9000e001805707b614bc02b86250c6614b49ad854f165200c48fa8d128007015c2cc859b00620cdc0478095187632446458c85023e1b3432490d30005025602b818121b1023e0188337011e30ec64880951769023e02b8551030205e4687405780ae00c4550407d9c06057475440578132015c13b90dd0062142c03e8abe80af)) (q (ReplayFast.packedGroup 6 0x4ba0e8c6612a7101be49e8af08027004c03781ff0a9607445198a9514920d7424c888714ba08340fd826b23a21dec445955483a3152c1058a2b148a12ec24c888714860744106420b841612ec12f949b0932221c10681d113bd082e53b8a2f0c8a12644438a59041a074434e820a84bf28ec24c8887145a174c10641ff838a01ba0cbc337241e147a0b6d029286251f2037c01300de05b421a80130a96054c0cb8a49152a28cc21289e4832f065c53b8a511476526c4f641978ef222e481781970296055475792010f0a29b42ab8a58832f28ac7d38a2e82db152c084ca4114ae2a6c53e80e1a93627ca037c0130a9600cc03780e114a2277450983650cc209bc1a2889305fe042452940e180660d940708a9513ca286c330826f068a042454b82ff02af422c175410984de1b5c23386f727e21c8c17c85df08620e32070c36501c2042453b8abb025b1b945d841098cc21de445c902f1f4e29e450b89e102da0bfc137889281c31b5c0708849117e40fc3bc8a7715661bcc1a5924d0e45038688684b708cd01be009854b0066295c54d8abf14fa27cc514826f00de1d2c3a480e11586132417f94e71562219c5358a8d27b2155c21785010b1e0a4408a934509450386009854b0066295c53e89f3145201bc3a4874b157e191454d840f0212163c24380e115620eb44308f9081c3004c2a58033157e295c53e89f300de1d2c3a4810904de191454d8fa70b1e121c009854b0066295c53e806f0e921d2c54d840f0e6e211c40a842b01c20e9c5469457228a0f6c14c943102ae0b6428c410993e609bc53e8a9b0a96295c39b8fa7108e20ac0848a8d01c207fc55841098c8a155c2278a6b0bbe122c331868681c3134c14986f70e460b4c0cb406f945227cc54d8fc51562013e0cf91e480670d34a1f8fc50b2e4952009c06f06f6038402785750146042495e8499110e449c16285750dfa1d9c32e9199090e0aa42a98437087a00cc0968a99141a29a453d8a3f293a004a096c25f025a0b0454a8a3b029613fa160c6430bce45ac160412d941227dc4fd833d02590aa65608abb0c86100a084d1e70552482416c810886f701bc0a942a981ae0aa2037c0e10aea2414027c06f009e2a62184d1650cf104261a9893880df013c0708575090e0dec2a9843700de2a545378a9b152e190c33082c1115e229c4158f7d0d12542417585df0bce17ac5498a910dfe47b4084838680df129c254848700de2a5454d8643073a22bc41595090bbe0c24395437b809e03842a984a1152a29fc5378a9b14ba190c36691ab2229013e1be8ac501c215d42b48abd0cc20dec2698553084610dc25084a9094e10f453d8a69064e013c1e28ac086f72a2c1bd9547094229a21bec0e10aea15a420d8553084610dc25084a9094e10f4234846b06fa29dc3d58a5888d7134c38286f500de0424027cedf1ee6369c71d9173009e016602c883c883703842a984a108d2084c1df8517083511a653e8a6b0c362afa1dfca5915ca296a000c001077d0bde00082f684cf000413340d1800203420e3c001038d119e00084ce81170004045427d800209f2231c00127851186000894a85a70004169445d8002144a13cc00104f10996000826488ab000437440c38002030a007c001001d08fe000823e81e700040794451800211c2225c00109e9112600092e8888f00047f1439f80020e7a222c0010b4910be0009266884300047c6440b800213da1ecc0010c790f3e00086be878b01bc1e243b78c8654221c3c3812a5d08d695e80a280df1bd403740e18aa6038454c8235038a28cc4438a010c162a5211aca9b03fb07f44538f7d06ca498c81f905914ba2a4c8f78a7e83fb21c44f240e384321f44aa140e181c2038c53d84bb0b1e156c53481c507b228fa071c0e1076e0f3c2c7855903fa1b3425d8235114a27e486b8741113218fc321884510962124408907f11624844071840b11460e1c09c945f1461102e36c88d3060a07921e7c55b0b1d0ede0e280e0870f221c1c34235945a0cf40a588871f9652dc4fd41fd94b229b4517835d082212f419e814b0a9218447e640e18aa603845628a7b097607f460f8a3e83fb163c53d840b14f62b1455e866103fa22a453441fd8cc229ec25d855706ca4c2c45e81fd0de619d44f891d707420ac20fec0010cc24c2c45e882b08322adc0fe82b10dd227c432b9329155d07f655b8661261622e481788bd10561f3c54591710c1e187c43c86ed06ca09ac11a94810ec216f455785df0b8a1b641db8ecc81c30f3c07081fd0b1d0df625d91ad114a22e41be441b950e1eac52d41fd914a22e4aad832e81c3163c0708a790d3229b42ab8a5903fa0d244f040e181c2190c53b40e19f5629643db8a6d0dda0d9407043cf883629041e78ac3299a24321e7c3cf2459106e2c7842114fa22944198ac3157e106c32188a709e2415453592010aae0514546850f12261362210ca7d09761b3455f88a529c61f2c3fb8881114e41549008f87028a185c1da836127ea09ac2ef85bd0e560be41c9441b85822afa205cac109762b1455e948b117622e441a902f21ae480453485571516143c2828ed6847b27cc7cf8a28838b0dc414c829306e21bf41e688872446420445582e1047a071218bc897062d101e18f839da9c64adc1ce4403952e28f41efc33d0db50f660e888871419) (ReplayFast.packedGroup 6 0x9e2258506803f05444e640098012007c75d402188da025200fc181045e002475d400b88ca45fa004c02702e6002c4b18e611e36248ca038f13003e0204058844d020e34e469a8179008236548e0925720523c1c06d80e71c52008403580091e3a4bac3ce8093084610a4787934900c500860b9800b1246258c7308f1b24ae039c714844d23823c1ca1880270042501c789801f010202c401f810720c61e74239829d05560a6c77440639dd20724033400980d63c747838e2901ba365469c8d3500c603fc3ce8093084610a40538f0f1dd2061c20083c10b420022049c791100e024c24b849d01220844331807704d9029e211842925123c3a031c0631e3a01ae0e7806785ae3bf2031cf071c520aac774829d0a62247ca984041801605cc9738962804f002c0b98923015e1132010c02d25ce365200fc3ef07c60fa478a8f111e1e11d4272917e80173c6c0bc800b1e2a007c26984f91e224af4714802f00820f940218047020e05cc01082e50736009c1424041818202e405a8f131b2a4d746f44021803e13cc0338d3b00423c140e681db042a3c741688115088d009e0098f188043007c2798d3b026a09e416e82d5000a3bf40e78f1d04ce4ef200fc067023201ac00f8f13004211b404a85751e3100860338119026a018a00fc067023204d4005801f0042009c02080639bd205740b28e95015e3c32020c0c1026a04c4714802f00c6041c0b980a7015211d402082e70651010678880430306089478a83ef00d201ac77e81cd0f021efc0dd867f0e2e3ba44cb86090b6616b490494d4803f019c08c8063008e007c786815f02ca3a546f4808128164594aab8028803f002c78a83ef0182019c08c81351e0a04c4714802f00c601a4023810705ce3bf40e680410f02418c3df879d003e37a40ae8e95015f05cc8e08938803f38a408380af003e020474a822305123ba414e81a8815f029c01482250311019e0058f15008e05cc0768e9502ba057c6f48f0d00ce11b4789856b05b20ba416480e5004a34ec2248a71027654c436c93d50e55019e0768e9502ba37a40b980e51c5203c407780db003a00940058f15008e34ec05480af00ce032c789856b07de047426984fb274e3c64a988013077a1a6c09d411d808e221c16485668017041c69d8137023a048c78d8f0d1e0a4ecc9d684e9274a3a54011801d01de039417482e7038e057471481cd1bd2002c05788870ace15cc78c400b805e34ec23684751e263c44005879d04463ba40d481af0d362632058c0b1018202a42368f128247047416c8f0c823b057c74a93b31e35041e69d812b025204740918f151e0a398471480e502620b7c16a810709c60f3a117cf1b0aee3c620bec005110a20dc1ac82ce80ab0d141178a2680a70154029817c86c72a2c1058ac514d22a6461c83630d450d2e1b0953a848319f433b8fe683db000c3788fc5215609dc0f6880f04820d2a1adc52900fd0d4e44086868697466433984ca868f004c2c543318bce17845de430ba1d2118a184c04721cd02861ad876301410c1e22f881d0f25074e21281d281b3188c06c42fd8006482217bcff30ebd0b4e7e289e8858f197c163423184de27720e9c6610c8e0cec0fb804904de46f425c838d0d120e440e983f1025208c2167c1450c310b260098590858b1b0c3728af48583004c2c442b98676097a158c7791efe097a154c4bb07550a463ec801284bf05e4a4f424783ee0a0c19f891c8433164c2f588728417079498d8a0283fb123436f41e594024c944fb8a090c860f7a0e8c35f17c9043e331903281c72a5455f8f9b147502ae0718037002615cc44389951dbe02ac9d794711d5e096c0ae8e0881c7004c2bf8573006e26540e880ab132a24fca38810f04b6038a0e8cedf03a2079476f81531d5e1cf40af827d2a9e0aa20e8c1d103cb494c1b793af048d07460a98eaf034f536c52041418ae6004a087c995127e51c412d847c80f701ec75740e38cd629ac1df8a5c81570c2405140378dee004c29985290afe15cc39e82c5034e1cec1498905018602ac01b87210e3e0c1c1138463248e0cc40a0827c806f14a429986f70e76030c0558573120a1cf42a984230afe15a40e8864301c60ac410c88fb11fe2a6c5468a7d14521ddc7958edf1eda13c417d810f006e030416740e38a5214cc37b873b018602ac39e85530cc20ac40fe80e306c654e453641d1920a09f2055c73b060a02aa0d3c2c5002614a40d3830503ca01fc0e882c883cb004c0d383050e7a0b14294857303c9069e39e8013058a14a40d3835304be01fc1bb81d104160ae212fc0130e7a15cc29482c5034e07960f2825f157e479c1ac8a0914760a4454a41a78dee0b0439c837706aa16aa055c2930dee001448380ab1202118c10481a68593283c3058a4082ff1d5c0bf42c58dee004c299852905920dbc29a925324720b1410642c9910e0b2418282d303a309f40e8830a8593221c16482d3957e190c52083df15350b2618588870d9a0b2413e81d1886a074420342c9910e1cf448385df058209f4330901d1a2a0e246a242c58e3e0ada160c35505ed0a460fd911084fb2afc12fca8714ee2b9454a40ab85261bdc00283050156118c179420da48e09f2105c33d068e2d5a0ffc67523424d0c1ea82c909822022097cfa7109222fc3bc410f81fa0bf40ba810f0a22)))) (q (q (q (ReplayFast.packedGroup 6 0x196439b8a2915ba03a45c884190cfa0f640f8819f068a12e43e1880b11fa53948fb40e980ea013c53e8a2901fa2f0c56e80e9108e4802074c641215e20ac16d8bc527e603a45dc40fd945201d407e8bc3178e2b7448a85df0bc2269a07ecac514fa494c0a29201109222c411e4015a4a614d40a28337002903ee3998411021d02463fa81ce80eb29f4514824713e5013e0d0818d0da6164c39981d514fa12ec027897712ea2b845c4864d033e0a0c19f81f703f6053c87684b10442076407d8075012203f43c782b309ae1ef43f087db029a42bc7dc87af0b524c441d487730f0e08b40dd414f867e0a0c0cf84bb0bbe1b4c3e187c50fbe058445782af0dc60be43838f9f17f242ac5fd40fb83ee0cfc141819f0c9a12ec36987830eea1e3c3dc821701f608a411087c30f82202c0b08fb9063a053c1e981bb0b52064c1d487708377170c0dd422980ea024210bc1f7067e0a0c0cf864d0da6135c45b814f012107ee25d83f307da08a203ac33f00ea105c0fd404f94fa063402789f283ab063453e8a5713e6067c1bc86cb10c605143e3943b0769068652b821714f906360c68b5e824f12ec1d685f7024e13320c6c64b16d20eb4207894d129e3e9c10b916723ca211c42281d507e62054408842b24a217dc05e81270efe1ecc0c684ad16f106360c6820f034107fe2c5858d0a16121c02241fb897607dc141941f063907b650989dd113a294a0c4c6f70311078e53b81fb006607fc0f18a730caa1b740f6828f8526494c1b788f328623c240349037273e0bb48ba82ee83ff078c53981ff24a607b2113d253010107fe32a86d70066089c0ff8a70844f29bc53e822710920d940cc422794de051436b8543096e089a0ffd3f302d9078e0f181fe8513106422a41e38066078c0f685a1001243844f08a1706de067c1b28ef084e71b1c36486c516c509b69329363002509ae39e855484ab40542fe885084670cdc12f422f9f362922114c6d1105e1332111c979144908560308852833b435c68f811882df2e042638b5a80bf1b142f586410dca22f445d90af1056209c0b093030b4e542432d925b02de12f41f5819d00bd08464c7899316ca30f403c8b94841b0eec232831a84131c0c0e341ff94fa07ee44381ed93c20206137808083cb0d841ff41e384de2782083c529026902fe0668ed28037198400d40798d8a1b941af833905060bfc0f3807921920da43ee810702561fd444b819d071a552405f85ef04e5074e60f86a106d6474a050c40d013e19c40fd873504c6194c59f80a10f961a7c43a41cf86ba0ae2037c06f0101041e141835f06720dcc26e406387aa155c03181070a0107362ef81c9887e082a031c55700c506be0d78a7d0ab23dec53b81e5038309ac04041af8a5229e428586e506ca07040e481af112e3df43ae41af8dca3e241878a17035e29ea0e4ca790dca142c517870300f2285c0e48a7b0e6e030c0e688bb1182209c38687130d2a0be44cc833713c207dc3c441cd86da40fca7d820b14ea413c52c41c98dca1b0c306830e83830d942948a790dca142c2ef81c1201e072445e88bb1172230453d87c51056209c7cc87ff1f12285c0d78a2f14ee238403389e0835f29dc0c381ae839314a453c86c30bbe070437294fd13c10706333866d14ea488452c41af8fe229ca031c3d500c5068e3188629019610820cac19b097106261069252830f0d347e240e984de046206cc0d9022d006600c80e8814f0064053417d803205f20a0c019068d04d600c82c08253006414840ab803202aa009c019002500de00c8036824b00640d14123803208ca08ec019106d02a600c88168053006401440538d9a193a00cc0530031025e3308124808f025c2b640458c9602a200fc6e52371006e2d8887f08ed006600d8019008a011c00f41198cc6543208bc6f1019a045c3b4835b00fe00c40f68938822f1bc490641158de24902031d221207a078c37f8675298a497408b8063098214ac1d24107a44240f40f18309022a128c0ff40e5813e039207fc277159e0022078c26313d903be135820a81d3001414783ce81cf14347b340e5aaaa0954058c663081a122c22f40af8cda027c18340a98976103c41640a78aee050204ac14b1f963f1c42488b111450236330864704de07dc2d8833b009221fc04640938dba45ec32a81130bf61bcc8cd8b08811f221c105406b892203a2020cec912fa3a7a00bc2290e9900060208a35002e287414194f900020d745408a35151e24841eb401780021cdc09d83050516279c00286f724120c2c06182f312023f6c0ca8209002e2a841378008808300040358041154d020613b800880d700040c087370eae0d942b18f4b0276246c36b91c10dee0dbc566827706161462000ca71151e0004490908300d500060408aa706ca00044608779154100060408aa70276246c36b89e70dea000c39382f9066e0d943bd80930002280c33782631125000609d8081154e246c23384c10dae1bd4001872706ca060447487370cfa080c04a827906de0a6492983a324ae00043a5808e812b1cdc7a591c105b2140400680c50e961142049caa706ca297c2b28b3f1e960dbc501408193ea1bec52f8a71151e12ec2088541108e212c3e7907f00d603dc59f89e680d7248451a835d237a279a033c66106be074c8134063a09e0702020c3712469) (ReplayFast.packedGroup 6 0xf0c06740cb8dae1d4431187370de20334a1a811706b644ec39182790246470406583b2819f177c11c80ce812f019c7b5403793ca003c54d403183021cf40ac842309561b5c3a880311eea1e940018566806303340188afe806b108c01a8a69006e299c36b810f14d61bc40668097002e1d343a88623022e44ec08384ab14be00c601887a4820f277c13787370dae09e406686f102ea0d6c8e0951b052a045409180f781962492073c35b0025025e04b82250381025e01b8a67006a29a40878a6b019a1bc436b873700ce108c10580f70cf644f408b812904f2054c255893a806f00dc04b8a6a806f019c01b80e713be239c4419007010200e447981b30be6298a073c0670c8a28b4443820b2962220443f888b1f321f243ff85bb0676277a01bc6610cca023c5354035806a043c53580370cca3dec105403780ce00dc53386c327ee277a046c82b00b900de01b808d14d500de0338423006e12ac52f826b00a706047674037806e44e4105806700a6296201bc6f1006a019c211807f01ce44ec31180370b0e162c06a88cb095e16dc530914d14b100de01b85831ed9039e03f8a5b0e7a019c21184ab14be15540738a58806b019c52e803514d6041c52d855904aa297a083d119109222c443889de80cf019c2458a5d0916041c52d88a720aa4462083c48b023229ac083873d0846122424381770ab22f520bbc4230912122c08c8a6b0ab2041c285852914ce1a448cc8a6280cf041c2458066820f122c2118489090e29a40838a6702ea04645354175819a0d6c08fc0130b210466245810f801e277a083c48b020e29ac0a689de820f122c04bc15713bd023618f8067aa56296202ec6832962073202ac7570869003e083866106ca003c3fa8f7d24c640fc1a1808d021d003e1b28107001e0154545834900ba1a342e8405d820e0174536405586ca19841a181ad02ae01541b28661068622e43bb88bd10d61f14323826f0dda025c1f88349256e437c1c8838d043605d40bb81db06061f8c41281b520c5015645c8f99117a20ac3e787c5001e0d9408381ad0bbe055c13788f91582019c10b8a3f023e05f4aa094d90db20d5c5138055155e14d408c417da75e089a08fc2930dee0bcc15b81b306de21bc105405d8692092a007c1ad0bbe0174483800f00ba041c36b8fc5010206241a7400f80ba0d940d685df04de003c3d6838c801f020419d805d068a047c1458337035a177c00785352695003e39b86f30cee51fc7ed800e823f06b42ef8a1f0bc2288437981c906ca19840838a19068622f4323826f03e607ec0f28675142901761b2810702ae1984138900f117a1f1402e80050dba28941a2811e80bb055c0838271035a177c02e897f039207ec44d8a6703664aca08fc157155a06b44bf85df144a10fc08cc1bf041501760ab83650cc2041c138900f117a20ac47a87c511723e640338a3d035a177c8058655030e0172083c1ad0bbe055c137866102320d9408385c10bc240fc45e88b911821f14435882b1f321ffc20a907100ce121c08f817d037625fc51e81872016195436e805d944a066c1a2805d051e082a0ddc26f02ae06b42ef811906ca041c2f0903f11821ffc33088bd105641c4243811f02fa1bd40f8817907260be4855417d958229a455786d903760be41c981730f6e417a08fc365020e239481f410786ca04640d685df02ae09bc33082210452488408f821d069205f454f8557045a0e441c6817305f2041c0dd84870d824fda116c6610fee1fd43bb8f7d0706465a0bec3650561047e08f81ad0bbe08a49108a3902ae046411086f506ca07c43bc88c10ffe097c19b8345144229d4549828d02f9047e0ab81ad0bbe046411083650cc2047c19d81f72532087412f81f08453046453181ad0bbe072411280808443299c9108ab4843b29a49108ab68233046410581fba4c63fb459f411983f606b42ef843f0c8e09bc1b29263117a22e4460882b0eee1ffc08c81f1042e06ec36086d9232e2abc2f08ab6842f0be41828055071907ee0d685df087e055c3238ab503f62b041a4849f14f107ee0d685df087e25fc32a86dd02ae23d493188bd117223043e2882b1f321ffc0338a3d07960a3a0f8c44f000106ee37a8724835b0d94323826f0cb617d443f408d811a296c3428a8482b30004552415782b21c142ef81ad02ae0cdc7e289a10101055e04085df0e0a26840d685e70bbe1b94323826f0cc2402c0cd81570376403c45e87c5105608740fb832282af06b42ef85e704de061c21f8a2105fe0d940ab41ad835a02042f385df08fe06ec16281d5887e2ada0ddc43f166d06b60ea81bb00aa06b20eac36f010106ee0408fe5066e06b604085e70bbe10fc55b836505890566372864704de0d940ac41a1887e293a0cfcab100ea2a6a0c9c887031b0704105414f829e2a340b0ca87029a278a0a7c08d150d05364438080821f02044f1408d811a2a2c518833d06be29b436685d0811b28c4046810f150102364f18425148e19642a5808c821f556c46087ff11723e6445e882b0f8a238c0878a3100ce278a087c3652ab623043ff875702f215a40c089e304de08cc29a82770ac63ae207ec583002503a6a1f81ac80eb03fc03a8a29157e2ae4a3989f280eb013c07e865900ea0a2410187370cee0f6420e867704060dbc7fa4075834e01d45e1804f01fa)) (q (ReplayFast.packedGroup 6 0x10dc22084331e6e090c6f8823f04c9016609580590a3900e679d83e500863b0c0958d490ad243ec79f89390072032c6f88423086e01cc79894ff0f1e200403340cb9e4238c40178f3b04d2035c7a1870b03b6490c49394fe817f02d401d84e909f23ccc76184fb017e43ec9ae8f3f1be24ffc0ae8e9a817f38c479d83e509a63cfc05f94ff088603261228013027502fe9d380db01be496474d40b589d202d487d80bf00e301c4060c2d91e5d02fe76182d9280e3cbc0b28df0816b13a46a48279000a02a679f8029802600a2038cec302be3a6a028c0c1017202d479b8d9b26ba37c201dc4f31a9208247e0402d824213547988f4307ce00b401f80bf1e0e02a411585b510061fcc406803b00e217042e285e908a63c040648050815300fc7a18f3109aa048405f8f070a160f9c01683c30196203441d85210e1617c43ba80b901523b0a065c0bf1e0e0f9c016803b00e217042e285e30bca114c780924301933b540598df0817f0f9c01680bb03b21dfc3ba92430faa203411585e3007502a628580a90812023494540af816a4b9c6f8408d8b063cfa043c2572545019e1cb83e1075d01860f485b327f9014e37986ff0a7500e617893bf08da10ec06440019542056401c8001114e06e43668a708003000451a8159298e2a3a01cc001020a056201ac035154e000451a80d302b100d60008920805300044d88a1d146a2a840ac86cf114e3ee41ae892123b100060008aa10102279a000c9e7154200040078aa6800314d419b89e7154200040ac8f7b00720e840d98a9f00522a8c36185f310ae453a014c039037a3dec33d86fd06de494c29a873b06ae001422280f501e64e9481480290c06021a018c03100a6018401a866300ce19140468ac51582556c45e882b0d06555410585df0bce0752046c08d015e556c45c87772a56055c4f040af811a01841fd8a78811b014c53e806100a600d433180670c8a54ac05f88af011a1eea030c031006a033c0308a7b206229ba030c035019e00c43318061015e2adc1b286eb22aa2a62057c3fb019d018606780cb0dea00d4033840d015e082c33b8061117a556a067c03100a6019c0728034819700d40298031081a019c07280af0416032c0678a8a8197019c01a803100a6039420686632ab622f445c881d10561ddc22d83b72a560f0c2ef80ca81cb198c5628a7d0d9a4fdc4f940cf881a44542e480af117a2adc166820a817f1914189952a80a700d4072808e806300d420680670c8a108c39e803100a602fc07c810f095605640678593226252a4440887f205e153c53781e301f628bc2a283151e69033e39e810f02b219140678a730a462aa437c8673042a3ed2067c73d021e056420680ce821f3f140878a9114e604644bf86732332549c053807f15d22a0a08cc6452966454c440410fa94a078c0bb8a2e81f3014c018803500ce191454b8fc5155a043c53c40bf80a600c401a8067017e2a5c53c8fc521ae0bdc55640bf80a600d4033842301f2046404bc097017d04660948607023104a67e2817481f3014c7e2873d02b200d407c8a7302922ac207cd131295229f44c0887e80a7014c36e8031006a019c32280f9155a29e454b810f875a204c9fc40f9821e014c3a486dd000a1aac19b8031006a04a40b894a51102078c7cc813901f2023a094c0670846287c17f8f291ed611849b984ae821f014c01a8129021d05de39a840d0cc61914a52821903ee2782094c6dd025205d655894a514f904a636e8119801e556c45e882b02e227a2087c0530dba1b0401880350cc6019c3228aad14f22b0c1d6955b032222f40468ab480a7014c3a58423021e04644ae937100250466029810f00ce02fa087d1df00a5041e00789e080a71cf401b8159084612ac033805281ab222c3ff81ce806f0cdc01880350cc600dc02e8ac30e9a45bc54b8623155a27bc2c980d5244e28f206ac1f729961fb4839405d801e27ba01bc0350cc6019c322803701aa556c45e882b0d06179caad88bd1056003c02e89ea81cf45bc4f440d5881a198c322916f01aa27cc4f4821f011d035639a808103ee08644438ab0806f00d4033803701aa29040a689da81ab1d34311916f081a0d3406a95450102220481780e7156244e49258a91263e2a0a073c4c9244e28a206ac74d0c46489c4f940378cc61914007955b117a20acaaa90570d06082c13085e713b613444f54031806e1b5c018874c81970d445a3403780ce108c04b8037017f029c7b640378e7a056401b803500ce01ac39e8159017e205406540bf8c8a4fe406a80bf15610356206873d02b2033e33187b50197214c80a40bf875a29f201bc73d00ce108c06680e7017d00c6311873d00ce108c01880370de2033409480bf895605640bc80be806f00d403386550c4610343228037019e1ccc32a86630c8a003c5588a7d00ea0c840fb81f314820f2c10540978956257407e40318caa188c36b8035081a019c32284230062025ca8d80cb021e0b0c06a84af080a033c00781071561043e01880970846546c06586550c4600d420680670c8a043c2bc80cf001e2ac453e86d103fe00da087c031012e108ca8d80cb0dae19543118035081a198c0338645019e003c1378ab1020e177c3438883101641e453e410790d21c8c54686e30de62ae42f08184819f198c4f9955b117a2074415845b2a12) (ReplayFast.packedGroup 6 0x60c0e180270079033e0c080711db5001e0038a78819751bc00440c9a81e047a063cb2f05c1018e81f926318e6018c6084069a47201a47c040c3a4ca09b49b1858a814b138c1044039850a1b1c372803909761b84140831905f20b2c41494b88137027c5c540978bbe0cc44d3404f809e327a029ca4900622a52023c6e50ad212ec18082850dc21b1c18c82a9008e0dfc064402f823600ba00cd55b1555005639b80150dca1c1417c8fc501860014011874f2246188c31380c70026029c01d850b028653b404b81af011a1b1c38888971efa026c240847b083e029402984e10031026e1098758812f050c01187570076029c27e899508f6026c04b8086818f030c00291230a9e008a061c00b0186023200ac75703020054063817305f2033c06580d1071e1fd47be82eb14761c1417c838f0fea3df4175903f0dca002c3fc882703ce1f7401b8695000a008c15d870f0e96177c2dc94551565034606787570302005406382f9066e3f14068833b05a611e44f640d1946e11e451d40cb8eae060400a81730dca0be406540cf818e03361aa847f0015031e0c08757002a05cc37282f9018e03340b9870505f20cdc1c787f51efa524c175834d157903360c081730eae0be400a9441066e1d5c00a81730dca0be406340cb84160db446087ff01060e4a063c53504160db446087ff072614d4041403f86be276a00ac365002a082c13a89f304c6002200ac435002a0c14561835902e60be41e58fe5158a27cc19b86c3232e22cc3ff839504de2afa00ac359086a00fc1b29493018e29ac55f803114ae4fcc56286431536104400a8a7c818f04fc33e946d1faa031c804403f86c2082a017c03f005e2c5a020c1eb008103262628316818714d428f40c19b4a06040538da680eb31fc03a8c9c817f3fdc1038aba817300840744097812e0cb46d340b792fe4d8455d40b582de2faa059c04f17d902be81d808c815312344ef40a1952a003c4f2408b8eb6082a02dc42d11723e640cc884903a500de51180371452003c4ec40378eae288c0c98a28806b022c13b402d804649942c84023aa46023402d802313ba003c4438a5680470274011805b2a0e001401b808d066e0d348b78035005a556c00788bd13de27a41d889e0805b2ac44f98a41158600b453e81f704de5224946865f113e2ae47f5818307aa053a01ac05b22de028401a8a9a8143556c00788bd13d2278485781b720f10276443808c80b70234a838337069a221c0714035aa0e548c01a8a5713e60d34520949b14f900d601180050e9a188ca83834d2a461cdc1ad913b1f52033408b81150b2200dc15a830d04f2099c13d812302a608c407b402380b6008c01a809986ea0232011c28b22de1cdc37b89072412030c0f7880f120206ac0118251011b09dc0418008806b00143a695071eea016c0c0828b0c460cdc1a6916f0e6e0ddc01a856301c61594381840b209e05e410086011dc1021e5298a5113ba055c52b405baa0e0d340a9805a8107082c07780f080b700143a6862328320a2c02d8181158e3d2495e82ad03d5016e04180090302548c39b8035158e016c7ba87a5038e23c49d24083800a00240c08737158e04dc02d81c709c6118a02dcac705be016a039c33b0141019e0cb847e80a713ac02940598da2049a028c6390345010e1398894807715fc07e40398e660262016d517158500a637a80030e4d00860328b028017002c01080431d8500860058d49004237c405b80b31e6e366c7a0857d01a2414409e4021a5ce002c6cd80bd1e6e02340c0400b804200a40c792c9001500867a0800b0ad201cc01c8f330042060487d402180e63cec0148e6b0ad2019c236929b0042366c1fe840529fe00b201cc00b00e600a473580391d8643eca0380588073002c23a8569018e4f8442082972746366c92f8e9b010600e41fb80208073352479b8f3f007209041ec844127a100e603980291cd6019c718811b1e6253fc2148086801701cc79d80671c623cfc0148e6b01ba002c129829d007200042bb8f40807301cc054400b80ce002c7188029022239aa005c0731e7600a473580671c62037408d803f09a63d0426a8f3300a204043ce803927164e640058f3680733d0401d80391d8501460398f3b005239ac26a8f3309a6019ca7f850f013a0144551403b82e601cc79d80291cd613547998f41031e056c0b184751d363cbc01d9156813b3d040538f3e80e701cc7a085731e7d01ce0c08ec300e305e4000406780ce00a473580711d3602740638072813b3cfc033809d1e8100ee575824f00760022039c1671be101c6a1380668017002c798406780e2019c79f8073000a4db2033c067002600a47a080670b22501c0c74073894a1542038ce9b1d8600a40ad8e6a80cf3b0c0148e6b277601660ad8e9a80a70fe4029955880a345fc7f78f8522b6175417a4043817202bc6cd402980523d0201dc1cb1e0100a60148039a7be3cfa014d0d11d8600a49d98e9b00723c840ae815f275a37c4797801d0d1e0e24004403980524ecc0384029807204c476180390052115c74d815f018100a679f84591e5e0b8c165802880733b0c02884d309d213e427d8f3b1e6604ac02183e5007638c401780b51e4202fc6cd803907123c1c79f805900ce0b9428e883d05f6040a033c0c929fd01667188f3b07ca3524211805929fe))) (q (q (ReplayFast.packedGroup 6 0x6c01489f5029d00a6212864718ae1bd406a950b0cbe01e200dca4716fe27d40fb833b17ca0744330801b0b6201242ef87c117c206548054027802e014a001c6d700ea001c39b8c4d17be2e9463486530e6a07dc19d842504de31b44fa80d906ba303425582f9081a198c039848b00da31ac59985df0fee206489e8115071609e4001827f0161006600b801921ba01ba00cc0a1002f001c00c80290dae1bdc01383710a9e005a013c027000e00ac25d8001007a2afa014c027003201d4046802d15862a241b893c90061009e003800100560d942624019805612ec0148019004e00cc262910d108e212485788bf009e1c141af906d1472010c03b8379011d009e0158019004e00ce0148108804f001425d8737098a44341ac835f02fe212401380448053001c0008075000e1cdc04886d7110e0584019805f04120c145b68029111a19540a34091805612ec04884bb081e150482a884f000e26a2048c03d1575023e25d910d108a204442388150da22bb41d691e5046e083c4a38412810f0cec043408d800e1ec401b402b805605345284087a95e024203ccc79092209bcaa2868b2962305c2ef94df276901de4f4800f177501d603c84d300ea0d640038181040a01da03ac07906b2021ca0c800709a6158c003860301d601d2043c0070c0603ac13b807906b2134c33d86770cfa442c124855f12e60f74335816b14ba29ac532814502a901e603c809d000e134c2b18f4a80f301e426980070eae060403885631dbd01e603c8a9b010e0dd413b408793ca0024131808e80f3026407f807901320dbc0d3407980f2001c038922a80f3078c25e854320aa213c00380010a1a001c8a3800080ef3d2c76f83810011012ea18815101da012a021c6f3008500c60188aba80eb01c476f406d8e6a198c2068c6b06a5017e13b83b90011016609b80da80ab01c442a404f809e0d941ae8b56809f00b41b2835d1789012613792fb0c8e19840fb80490036109494c9323286601dc2f6838d02f60e4201ec49102f200f2022c8bf0c41010e32a804327a2044a021c5f90bb60774805402d8e0a001c016813a807b3edc886402d8e0a0a7400382ff02f200f424a915f008a00b476b8007008501160038045050a29ba022c03d053a001c382849502f2001c382829d22be3b5a021c28500a900f60bc800703020bfc75f4033853a0042016c33902960d7448540198002001e04e8006802b221c0374011869e147c0054007800e0064036804e800f00cc00c804f000e035c01b917b0cb200f402184c7027202341448044800f035c019803700b200440278019014200f400580dd06720054003838505fe0a941538e17147a02e470f4007801600dc021802d05563bac11d8f25000e1b9402f4015809e006400a89ee805b38ac9b980150782001c71a4011802200cc13693630059017e6a082a10556223c77588990476136c3884059809e006401980a1007a15a402c8075006e28bc5398a7911ba238403c805f2ab501d601980590032028403a8037010e307451e4087814204b4027407580b2013c00c8033007a02d401b8a2b11aa294c46b829f00f1016601e80330032013c02c803713ba29340f68a5305fe4c0410586e50342177c98240598142078c0278019007a01640968aac80b300cc01b80a103c6103c19b8019009e15a432583ad00ea211c4228849215e205440881e1117e3e4483c842b24a20164aad88c913de0fc42f880bd064e126a03ac0a11f4e078a027c03d0066067a008c033007a00440cf404584260bfc0c585df016d004603a86e50066011402780370142078c25d86c1007600f417f90b71e5206c477a82a3002101d600c806d80ba2aea027c033007a028400c803b008a1a94195931500da013c7ab406d890e0344059809315762e0c2638b5c809f121c06883ad009e01d455d808716e5013e4f4826f01020024833806d272e5194794867d1eee077c2ec8223012e0bfc212804e812702cc05a80e301c1021e2638bba808b00cc022936d1f8245ec061810b26c6546c23689cc808b00f40198019008600ec8bd84870142024c28580e503c6021c0cf8045155a039c0ab8aaa81cb00cc01d83f481c70d7c05a92f3144a50cc56f40e196a20a7c5c240d1948a29f406880e116a62e5c5c984c915a903861af842513d24bcc5734093807a45ec98a803b0c3a035a00cc01927e600ae0498a50803300cc01e819f01ae02841b28fa7109222fc3bc8849117e211c85793f3006600f401b802b13da3e4400c40d7814200cc53e81e303f23e6c02ac1e3145d00cea90803302120284019952101ae12ec60f8055147503761a2803681b71bdc23140a181422a6a06bc10714ed02de21f80b681a3084455d403d807a1954824916f0a96034453e8a45145e27842128a7681a300f432a904922de152c0688a4101ae295a068d16f0a963f1419b803d0caa412406880db045e28aa06dcfc5066e2a547d3884b20fe210c51d40d18126015406b836b084a034206bc0e1153500f68b7854b0dba3f1432a803d069e05b4069d2530319034609789e480ab28bc5208a3314560154097409394ae003c4ee403d807a45bc2a58a3b14ee2a5401b8c1d14a100f68b781e3157e152c01e8abb0dca021c5d88a94807b45bc04981e30a962a545288ab30cce1bac14340318062294a013c28b034a) (ReplayFast.packedGroup 5 0x8c02b864311b60f7c4598ad915aa1ffc0bc907d03fa0d2c56b8ad3057e082a02bc023012a2b6a029c0150046278437e90f513be096432189ec8017008c005401981320062027c01b0015008e011834913ca01364f98365247a2782011c023002d012603e8ed8808300cc0674019910e010400c908107a226e4029804918a22cd463983c9013e1fec02b925f009e013202bc0570e2a032202bcdfd1d9a21948ab8a4a80a7010400c89b91821010600c908107a226e402086fd041629945598a87013e1bbc1e48547084e06cc0868398808326e400c804116322e2c1b38f4b014e3d22020c20b13720f4484080190ce2027c0208367029637e48ab8e9e809b2ea459a8c1106ce027c6fa4041841628e404d8b8b078e2e7200cc3d100fe26e400c804d00821e2c0a983d108ae1bf4840806903e901361e8807f009e1bf44dc80190e72054c026845d000a0042027c6fd21020f4414c8293018e488a024c0a70ff5006600c925f0025011e13780ca808b16047ba40439d5e3a0c0b38e08807f080c8d2403d8e4e0494391400380060d8a01cc00313e100d60018abc8067000c2a8403180062b12015c02b005a476c3fd84351e9500b6001899a80573cb474c815f1d8100a60018552804f0f3400b4023866e508a00dc00306ad0066893925f0b21005e00180cc800f1124a384003813a000c03a89e3000e000400d8019002e000c39b80230622232446289ef007e00b43729245006e22ec104882713c212dc84287e50682011a011c01b0032005c001800713de276c0168037069a00e44f0401b8006279200cc6f50dae005c00180070002279403883650332212400c84c50c32435c02d842d13ba05144ef89db1182196414487ff041627b4149834b066e047200cc00313c1005e4f980038006078c5178a6f000e00040438a768007005c001800703021964a9a80710032006c00fc32f1dbd006e0038071030219640a680811dbe0a242b24019802e000c32c86d70e9e01d41a782fd029d005e001865900ea00640168037002e41240a740178036006400b80030cb200b401b8007050a00048248067003e27d402b8a2c803f001c142800129e2007c520401b8032001c14280012abe005a00cc0751512001c00b80010006196439b8abb0c8e01741378ac3033a299c20c93c9006a01c495d4017952e01d453f80070002005c00c8a33067601c40c0835d000e0a1476483750416098c1c8924f0ff9006637d80ae802f2a5c0038001050a007c54d4003800e005c001854f152e00b401180368007005c54a826f002e00640018075004e006c0148b9913ea01ac5d74029802e00640018075004e)) (q (ReplayFast.packedGroup 4 0x1458e8af7010a142c02a803b0012014c71d8e8301be3cac0eb80bb0a163db471d83ef2716013401740059ee60114001cd7500aa05040038049000e05ac0068005002224140014005826e0012001c02900aa00ec003800d02d6006c009800328e211f4384948d004a0fe4318839e803704dc0088005800a029417484628007015400980ab24a6000a009c007001a02940194007846a005c05180070026006c02a803b0b15006e0038055014604d4009c0a5052613b400d80350665001e05180070022006c96f802b05c60b6401b83330c5218c41268421005a01940d482bc800f0154003858b000e004c00b8995014600f4a384013800a01640624007814601540098005000e0ba403d403da4a6096a01ac6310c7600fc101805108f500ce016804e804f003c01c401f8872082c9148225038a0dc4911818122ae00cc04440198b0a00f2000ca77000205e42b48181003e033a000c02700320002013c03504fa009c55f8035247e00041b280230d9a1d0c4538f7d00c5009e013800080af14a42ab814080a71cac05f404da2e6018412e4045830215ec022401593ca013402980150046015c02d8179015a21442b880a913d9016e5388af30c362b8a02bc05713da008c46d88b30ffe000401181790696278400a817920fa022c4f14057802a) (ReplayFast.packedGroup 3 0x2005c00f8011002e002c001832501a5000e00b82930006005c019818d000e0014101826f066a002430192ab24720ab43c54003802e063400786f5008214a4006867d0aae015c00a80030096160c00e896c801b004c00f8643001a2a6c53e84f114d5005629486f50aae015c2c3802128f2006443e820c801f003c0068012801f005c00f89f31586004c07f802304de0b1c0074013813a00460138030801f23cc55c400d801e0052002c0470029000e0018005026651b4004801724a6020a003c015007100160028eaf1d0605a47a540058086000c010926d1eea3abc00192e70182))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27244 : (runProg 6 (evenMask 217) (s27244,get4 s27244 0) p27244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27244 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R Z5714 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2713 u120 120),(R (R Z7030 u64 64) u128 128),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R (R Z4869 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2027,(R Z5835 u109 109),Z2027,Z2027⟩,⟨Z2878,(R Z7290 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R Z462 u14 14),(R Z4122 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1412 32),(R Z5186 u86 86),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2237,(R (R Z6290 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7596 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4540 u120 120),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1614 32),Z5526,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2493,Z6742,Z2493,Z2493⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z4794 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u117 Z1913 117),(R Z5739 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z7096,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z311,Z3863,Z311,Z311⟩,⟨Z1294,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1294,Z1294⟩,⟨Z2058,(R Z5863 u120 120),Z2058,Z2058⟩,⟨(R u57 Z2928 57),(R (R Z7376 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4190,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1474,(R Z5272 u106 106),Z1474,Z1474⟩,⟨Z2266,(R (R Z6398 u64 64) u128 128),Z2266,Z2266⟩,⟨Z3098,(R (R Z7696 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z885,(R Z4626 u109 109),Z885,Z885⟩,⟨(R u65 Z1700 65),Z5557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R (R Z6868 u64 64) u128 128),Z2560,Z2560⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3733,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R (R Z4825 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1967,(R Z5778 u106 106),Z1967,Z1967⟩,⟨(R u53 Z2754 53),Z7176,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3886,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,(R (R Z4901 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R Z7450 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4290,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,Z5297,Z1507,Z1507⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6529 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3180 u64 64),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u91 Z958 91),Z4692,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1764 u106 106),(R Z5582 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3782,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R (R Z4853 u14 14) u78 78),Z1182,Z1182⟩,⟨(R Z2003 u47 47),(R Z5811 u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1378 91),(R Z5137 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨(R u121 Z2981 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4474 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5374 u106 106) u109 109),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6670 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3237 u47 47),(R (R Z7826 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R Z5681 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6973,Z2667,Z2667⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1865,(R Z5721 u120 120),Z1865,Z1865⟩,⟨(R Z2717 u120 120),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3831,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1256 u27 27),(R (R Z4873 u14 14) u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2032,Z5842,Z2032,Z2032⟩,⟨(R Z2883 u64 64),Z7298,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4150 u86 86) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1430 91),Z5228,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2241,Z6318,Z2241,Z2241⟩,⟨Z3062,Z7655,Z3062,Z3062⟩⟩,⟨⟨Z811,(R (R Z4558 u106 106) u109 109),Z811,Z811⟩,⟨(R u32 Z1623 32),Z5531,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2502,(R (R Z6792 u64 64) u128 128),Z2502,Z2502⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1131,(R (R Z4798 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1937,Z5746,Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3874,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1302,(R (R Z4889 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2071,Z5867,Z2071,Z2071⟩,⟨(R u121 Z2932 121),(R (R Z7392 u46 46) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4214 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,(R Z5277 u109 109),Z1479,Z1479⟩,⟨Z2274,Z6425,Z2274,Z2274⟩,⟨Z3102,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z911 u86 86),(R Z4643 u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1720,(R (R Z5562 u109 109) u120 120),Z1720,Z1720⟩,⟨Z2585,(R (R Z6900 u64 64) u128 128),Z2585,Z2585⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3739,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1165,Z1165⟩,⟨Z1972,(R (R Z5784 u106 106) u120 120),Z1972,Z1972⟩,⟨(R u53 Z2758 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3979 u14 14) u78 78) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,(R (R Z5063 u86 86) u106 106),Z1336,Z1336⟩,⟨Z2145,(R (R Z6098 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u57 Z2950 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4303,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1515 32),(R Z5307 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2321 u47 47),(R (R Z6568 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3203,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z973 4),Z4706,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,(R Z5653 u106 106),Z1782,Z1782⟩,⟨Z2635,Z6934,Z2635,Z2635⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3787,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1190 32),(R (R Z4857 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2010,(R (R Z5819 u109 109) u120 120),Z2010,Z2010⟩,⟨(R u53 Z2818 53),(R Z7254 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4024 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1386 91),(R Z5158 u86 86),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2222,(R Z6218 u46 46),Z2222,Z2222⟩,⟨(R u57 Z3002 57),(R (R Z7511 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4490,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1568,(R Z5381 u106 106),Z1568,Z1568⟩,⟨Z2454,(R (R Z6686 u64 64) u128 128),Z2454,Z2454⟩,⟨(R Z3259 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4762 u14 14) u78 78) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z5693,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,(R (R Z6981 u64 64) u128 128),Z2675,Z2675⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1084,(R (R Z4785 u14 14) u78 78),Z1084,Z1084⟩,⟨(R u53 Z1885 53),(R (R Z5728 u109 109) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z7070,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3837,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1271 121),(R (R (R Z4877 u14 14) u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,(R Z5848 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2916 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4167 u86 86),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1447,Z5247,Z1447,Z1447⟩,⟨Z2246,Z6342,Z2246,Z2246⟩,⟨(R Z3075 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4574 u106 106) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5541,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2506 u128 128),Z6812,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3716,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,(R (R Z4817 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1954,(R (R Z5757 u106 106) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2745 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨Z1311,(R (R Z4893 u14 14) u78 78),Z1311,Z1311⟩,⟨(R Z2080 u120 120),Z5974,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2937 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4237 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1496,Z5284,Z1496,Z1496⟩,⟨Z2285,Z6471,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7747 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z916 u86 86),Z4668,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1735,Z5566,Z1735,Z1735⟩,⟨Z2601,Z6908,Z2601,Z2601⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3759,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1174,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1174,Z1174⟩,⟨Z1976,(R (R Z5792 u109 109) u120 120),Z1976,Z1976⟩,⟨(R u53 Z2762 53),Z7196,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3988 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1340,(R (R Z5084 u86 86) u120 120),Z1340,Z1340⟩,⟨(R Z2161 u46 46),Z6142,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2954 57),(R Z7476 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4374,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5328,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6630,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3207 u128 128),Z7806,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4718 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,(R (R Z5664 u106 106) u109 109),Z1790,Z1790⟩,⟨Z2649,(R Z6943 u47 47),Z2649,Z2649⟩,Z3543⟩⟩,⟨⟨⟨Z175,Z3799,Z175,Z175⟩,⟨(R u32 Z1200 32),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2016,(R (R Z5824 u109 109) u120 120),Z2016,Z2016⟩,⟨(R u53 Z2822 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1390 91),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2226,(R (R Z6230 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u121 Z3026 121),(R (R Z7538 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4502,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u91 Z1592 91),Z5403,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z6705 u47 47) u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3317,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1023,(R (R (R Z4766 u14 14) u78 78) u86 86),Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z5701,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,(R (R Z7000 u64 64) u128 128),Z2681,Z2681⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R (R Z4790 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u117 Z1900 117),Z5732,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),Z7083,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3859,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1279 121),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,Z5856,Z2053,Z2053⟩,⟨(R u57 Z2921 57),(R Z7359 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4175 u86 86) u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1470,(R Z5264 u120 120),Z1470,Z1470⟩,⟨Z2258,Z6366,Z2258,Z2258⟩,⟨Z3087,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z859,(R Z4582 u106 106),Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5551 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6838 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1153,(R (R Z4821 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1962,(R (R Z5766 u106 106) u109 109),Z1962,Z1962⟩,⟨(R u117 Z2750 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,(R (R Z4897 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u57 Z2086 57),Z6022,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),(R Z7431 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4246,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1501 32),(R Z5290 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2291 u106 106),(R (R Z6491 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7760 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z941 u27 27),Z4682,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1760 u106 106),Z5571,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2608,(R (R Z6916 u64 64) u128 128),Z2608,Z2608⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1178,Z1178⟩,⟨Z1984,(R Z5798 u120 120),Z1984,Z1984⟩,⟨(R u117 Z2787 117),(R Z7212 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,(R (R Z4006 u14 14) u78 78),Z384,Z384⟩,⟨(R u91 Z1373 91),(R Z5108 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2212 u47 47),(R (R Z6166 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2974 121),(R (R Z7483 u46 46) u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4406 u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1553,Z5352,Z1553,Z1553⟩,⟨Z2433,(R (R Z6650 u64 64) u128 128),Z2433,Z2433⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4752 u14 14) u78 78) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,(R Z5671 u106 106),Z1814,Z1814⟩,⟨Z2661,(R (R Z6958 u64 64) u128 128),Z2661,Z2661⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3808,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R Z4865 u14 14) u78 78) u106 106),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2023,(R Z5831 u109 109),Z2023,Z2023⟩,⟨(R u117 Z2846 117),(R Z7280 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R (R Z4043 u14 14) u78 78),Z440,Z440⟩,⟨Z1394,(R (R Z5179 u86 86) u120 120),Z1394,Z1394⟩,⟨Z2233,Z6266,Z2233,Z2233⟩,⟨(R u121 Z3036 121),(R (R Z7566 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4514 u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1608 32),(R Z5414 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2485,Z6725,Z2485,Z2485⟩,⟨Z3337,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u53 Z1033 53),(R (R Z4772 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1853 68),Z5706,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2694,(R (R Z7008 u64 64) u128 128),Z2694,Z2694⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1064 117),(R (R Z4777 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R Z5717 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2714 u120 120),(R (R Z7031 u46 46) u47 47),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R (R Z4870 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2028,Z5838,Z2028,Z2028⟩,⟨(R Z2880 u64 64),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4126 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1418 u27 27),(R (R Z5189 u86 86) u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2238,(R (R Z6292 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7640 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4546,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1617 32),(R Z5528 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2495,(R (R Z6747 u64 64) u128 128),Z2495,Z2495⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1102,Z1102⟩,⟨Z1924,Z5742,Z1924,Z1924⟩,⟨(R u117 Z2737 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z317,Z3866,Z317,Z317⟩,⟨Z1296,(R (R Z4886 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2061,(R Z5864 u120 120),Z2061,Z2061⟩,⟨(R u57 Z2929 57),(R Z7385 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4206,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1475,(R (R Z5273 u106 106) u120 120),Z1475,Z1475⟩,⟨Z2267,Z6402,Z2267,Z2267⟩,⟨(R Z3099 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z889,(R Z4630 u109 109),Z889,Z889⟩,⟨(R u65 Z1703 65),Z5558,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R (R Z6877 u64 64) u128 128),Z2576,Z2576⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R (R Z4838 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1968,(R Z5780 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2755 53),Z7179,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3907,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R (R Z4902 u14 14) u78 78),Z1330,Z1330⟩,⟨(R (R Z2131 u106 106) u109 109),Z6077,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2947 57),(R (R Z7452 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4291,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R Z5299 u120 120),Z1509,Z1509⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6530 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7768 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4694 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1765,(R Z5583 u120 120),Z1765,Z1765⟩,⟨Z2622,(R Z6928 u46 46),Z2622,Z2622⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3783,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1184 32),(R (R Z4854 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2007,(R Z5812 u120 120),Z2007,Z2007⟩,⟨(R u53 Z2809 53),(R Z7245 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4015 u14 14) u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1379 91),(R Z5141 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2219,Z6206,Z2219,Z2219⟩,⟨Z2999,Z7502,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z711 15),Z4478,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 Z1562 32),(R Z5376 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6674 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3256,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z5685 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6976,Z2668,Z2668⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,(R (R Z4781 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1871,Z5723,Z1871,Z1871⟩,⟨(R Z2718 u120 120),(R (R Z7036 u64 64) u128 128),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z225,Z3832,Z225,Z225⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4874 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2033,(R Z5843 u120 120),Z2033,Z2033⟩,⟨(R Z2885 u64 64),Z7301,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4154 u86 86),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1435,(R Z5231 u120 120),Z1435,Z1435⟩,⟨Z2242,Z6322,Z2242,Z2242⟩,⟨Z3072,Z7658,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),(R Z4566 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1627 32),(R Z5538 u120 120),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2503 u128 128),Z6794,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨Z1132,(R (R Z4814 u14 14) u78 78),Z1132,Z1132⟩,⟨(R Z1945 u46 46),(R Z5747 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2742 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z330,Z3875,Z330,Z330⟩,⟨Z1305,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1305,Z1305⟩,⟨(R Z2077 u120 120),(R Z5869 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2933 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4222 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,(R Z5281 u120 120),Z1481,Z1481⟩,⟨Z2275,Z6442,Z2275,Z2275⟩,⟨(R Z3103 u128 128),(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4647 u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1726,(R Z5563 u109 109),Z1726,Z1726⟩,⟨Z2598,Z6901,Z2598,Z2598⟩,Z3467⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3741,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1167,(R (R Z4842 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1973,(R Z5786 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2759 53),Z7190,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3982 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,(R (R Z5065 u86 86) u109 109),Z1337,Z1337⟩,⟨Z2151,(R (R Z6100 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u57 Z2951 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4306,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1518,(R Z5308 u120 120),Z1518,Z1518⟩,⟨Z2388,Z6577,Z2388,Z2388⟩,⟨Z3204,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z976 4),Z4707,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,Z5657,Z1787,Z1787⟩,⟨Z2639,Z6937,Z2639,Z2639⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3789,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1191 32),(R (R Z4858 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2011,(R Z5821 u109 109),Z2011,Z2011⟩,⟨(R u53 Z2819 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4026 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1387 91),(R Z5159 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2223,(R Z6222 u47 47),Z2223,Z2223⟩,⟨(R u57 Z3010 57),(R (R Z7521 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4494,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1569 15),(R (R Z5393 u109 109) u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2472,(R (R Z6690 u46 46) u47 47),Z2472,Z2472⟩,⟨(R Z3260 u128 128),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4763 u14 14) u78 78) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z5695,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,(R Z6989 u47 47),Z2677,Z2677⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R (R Z4787 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u53 Z1887 53),(R Z5729 u109 109),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2726 53),Z7071,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3841,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2046,(R Z5849 u120 120),Z2046,Z2046⟩,⟨(R u57 Z2917 57),(R Z7340 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z523,(R Z4170 u86 86),Z523,Z523⟩,⟨Z1453,(R Z5254 u120 120),Z1453,Z1453⟩,⟨Z2248,(R (R Z6346 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3077 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z833,(R (R Z4575 u106 106) u120 120),Z833,Z833⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5545 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6823,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3718,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1146,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1146,Z1146⟩,⟨Z1955,(R Z5758 u106 106),Z1955,Z1955⟩,⟨(R u117 Z2747 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1313,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1313,Z1313⟩,⟨(R Z2081 u120 120),Z5986,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2938 121),Z7399,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4238 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,(R Z5285 u109 109),Z1498,Z1498⟩,⟨Z2287,Z6486,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7753 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z917,Z4674,Z917,Z917⟩,⟨Z1736,Z5567,Z1736,Z1736⟩,⟨Z2602,Z6910,Z2602,Z2602⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3761,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1175,(R (R Z4846 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1977,(R Z5793 u109 109),Z1977,Z1977⟩,⟨(R u53 Z2763 53),(R Z7198 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3994 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1368 91),(R Z5104 u86 86),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2189,Z6145,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4382 u106 106),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5330 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6634,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3208 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4719 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R Z5665 u106 106),Z1802,Z1802⟩,⟨Z2658,(R (R Z6945 u64 64) u128 128),Z2658,Z2658⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1205,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1205,Z1205⟩,⟨Z2018,(R (R Z5828 u109 109) u120 120),Z2018,Z2018⟩,⟨(R u117 Z2843 117),(R Z7269 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4038 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1391 91),(R (R Z5174 u86 86) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2228,(R (R Z6232 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z3027 121),(R Z7542 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨Z1594,(R Z5404 u120 120),Z1594,Z1594⟩,⟨Z2481,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2481,Z2481⟩,⟨Z3321,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4767 u14 14) u78 78) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),(R Z5702 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,Z7003,Z2683,Z2683⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1097,Z1097⟩,⟨(R u117 Z1903 117),(R Z5734 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),Z7087,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3860,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,(R Z5858 u120 120),Z2055,Z2055⟩,⟨(R u57 Z2922 57),(R (R Z7361 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4178 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,Z5265,Z1471,Z1471⟩,⟨Z2263,Z6370,Z2263,Z2263⟩,⟨Z3092,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z864,(R Z4586 u106 106),Z864,Z864⟩,⟨(R u65 Z1692 65),Z5552,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6847 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1154,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1154,Z1154⟩,⟨Z1964,(R (R Z5770 u106 106) u120 120),Z1964,Z1964⟩,⟨(R u117 Z2751 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1325,Z1325⟩,⟨(R u57 Z2089 57),(R (R Z6026 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4266,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1502 32),(R Z5291 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2292 u106 106),(R (R Z6492 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z942 u27 27),Z4683,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1761,(R Z5573 u120 120),Z1761,Z1761⟩,⟨Z2609,Z6917,Z2609,Z2609⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3776,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1179,(R (R Z4850 u14 14) u78 78),Z1179,Z1179⟩,⟨(R Z1998 u47 47),Z5800,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7220,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z387,(R (R Z4008 u14 14) u78 78),Z387,Z387⟩,⟨(R u91 Z1374 91),(R (R Z5111 u86 86) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2213,(R (R Z6168 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u121 Z2976 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4410,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1555 32),Z5357,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2435,Z6654,Z2435,Z2435⟩,⟨(R Z3233 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4754 u14 14) u78 78) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R Z5672 u109 109),Z1815,Z1815⟩,⟨Z2663,Z6964,Z2663,Z2663⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3809,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z4866 u14 14) u78 78) u106 106),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2024,(R (R Z5832 u109 109) u120 120),Z2024,Z2024⟩,⟨(R u117 Z2847 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z450,(R (R Z4045 u14 14) u78 78),Z450,Z450⟩,⟨(R u32 Z1405 32),(R Z5182 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2234,Z6270,Z2234,Z2234⟩,⟨(R u121 Z3037 121),Z7576,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4522 u109 109),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1609 32),Z5521,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2487,Z6733,Z2487,Z2487⟩,Z3339⟩,⟨⟨(R u53 Z1038 53),(R (R Z4773 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),Z5707,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,(R (R Z7015 u64 64) u128 128),Z2700,Z2700⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1065 117),(R (R Z4778 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),Z5719,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2715 u120 120),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1253 57),(R (R Z4871 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2029,(R Z5839 u120 120),Z2029,Z2029⟩,⟨(R Z2881 u64 64),(R (R Z7292 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4134 u86 86),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1424 91),(R Z5190 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2239,Z6294,Z2239,Z2239⟩,⟨Z3052,(R (R Z7642 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4551,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1618 32),Z5529,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2498,(R Z6761 u47 47),Z2498,Z2498⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z4796 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1928,Z5744,Z1928,Z1928⟩,⟨(R u117 Z2738 117),Z7112,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z323,Z3868,Z323,Z323⟩,⟨Z1299,(R (R Z4887 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2065,(R Z5865 u120 120),Z2065,Z2065⟩,⟨(R u121 Z2930 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4210,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,(R Z5274 u106 106),Z1476,Z1476⟩,⟨Z2268,Z6414,Z2268,Z2268⟩,⟨(R Z3100 u128 128),(R (R Z7711 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z890,(R (R Z4634 u109 109) u120 120),Z890,Z890⟩,⟨Z1706,(R Z5559 u109 109),Z1706,Z1706⟩,⟨Z2581,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2581,Z2581⟩,Z3433⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1163,Z1163⟩,⟨Z1970,(R Z5781 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2756 53),Z7182,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3977 u14 14) u78 78) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1334,(R (R Z4903 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2138,Z6078,Z2138,Z2138⟩,⟨(R u57 Z2948 57),(R Z7457 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z599,(R Z4298 u120 120),Z599,Z599⟩,⟨(R u32 Z1511 32),Z5305,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6532 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7775 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z966,Z4698,Z966,Z966⟩,⟨Z1771,Z5585,Z1771,Z1771⟩,⟨Z2623,(R Z6929 u47 47),Z2623,Z2623⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3784,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1186,Z1186⟩,⟨Z2008,(R Z5813 u120 120),Z2008,Z2008⟩,⟨(R u53 Z2810 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1381 91),(R Z5145 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2220,Z6210,Z2220,Z2220⟩,⟨(R u57 Z3000 57),Z7506,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4482 u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5378 u106 106) u120 120),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6678 u47 47),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3257,(R (R Z7832 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R (R Z4760 u14 14) u78 78) u86 86) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R Z5686 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,(R Z6979 u47 47),Z2670,Z2670⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,(R (R Z4782 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u53 Z1874 53),(R Z5725 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),Z7038,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,Z3833,Z228,Z228⟩,⟨(R u121 Z1268 121),(R (R Z4875 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2038,Z5845,Z2038,Z2038⟩,⟨(R u57 Z2914 57),(R Z7303 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R (R Z4158 u86 86) u109 109),Z493,Z493⟩,⟨Z1436,Z5233,Z1436,Z1436⟩,⟨Z2243,Z6330,Z2243,Z2243⟩,⟨(R Z3073 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4570 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5539,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2504 u128 128),Z6800,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3712,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,(R (R Z4815 u14 14) u78 78),Z1134,Z1134⟩,⟨(R Z1949 u46 46),(R Z5749 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2743 117),(R Z7134 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3876,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1308,(R (R Z4891 u14 14) u78 78),Z1308,Z1308⟩,⟨Z2078,(R Z5871 u120 120),Z2078,Z2078⟩,⟨(R u121 Z2934 121),(R Z7395 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4226,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,Z5282,Z1485,Z1485⟩,⟨Z2276,(R (R Z6446 u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z3104 u128 128),(R Z7738 u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z914,(R Z4658 u120 120),Z914,Z914⟩,⟨Z1729,(R Z5564 u109 109),Z1729,Z1729⟩,⟨Z2599,Z6902,Z2599,Z2599⟩,Z3477⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1169,(R (R Z4843 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1974,(R Z5789 u109 109),Z1974,Z1974⟩,⟨(R u53 Z2760 53),Z7191,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3984 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,(R Z5066 u86 86),Z1338,Z1338⟩,⟨(R Z2157 u46 46),Z6106,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2952 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z618,Z4309,Z618,Z618⟩,⟨Z1533,(R Z5309 u120 120),Z1533,Z1533⟩,⟨(R (R Z2395 u106 106) u109 109),Z6594,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3205 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z978 4),Z4708,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,(R Z5659 u120 120),Z1788,Z1788⟩,⟨Z2645,Z6940,Z2645,Z2645⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3791,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1196 32),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2012,(R Z5822 u109 109),Z2012,Z2012⟩,⟨(R u53 Z2820 53),(R Z7261 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4032 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1388 91),(R Z5162 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2224,(R Z6224 u47 47),Z2224,Z2224⟩,⟨(R u57 Z3011 57),(R Z7528 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4498 u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1573 15),Z5401,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3261 u128 128),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R (R Z4764 u14 14) u78 78) u86 86) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z5697,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,(R (R Z6991 u64 64) u128 128),Z2679,Z2679⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R (R Z4788 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u53 Z1888 53),(R Z5730 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2727 53),(R Z7079 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z258,Z3854,Z258,Z258⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2050,Z5850,Z2050,Z2050⟩,⟨(R u57 Z2918 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4171 u86 86),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1455,Z5259,Z1455,Z1455⟩,⟨Z2254,(R (R Z6348 u64 64) u128 128),Z2254,Z2254⟩,⟨(R Z3078 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4578 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5547 u106 106) u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6828 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,(R (R Z4819 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1959,(R (R (R Z5764 u106 106) u109 109) u120 120),Z1959,Z1959⟩,⟨(R u117 Z2748 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1315,(R (R Z4895 u14 14) u78 78),Z1315,Z1315⟩,⟨(R Z2082 u120 120),Z6006,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2939 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4239 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R (R Z5288 u109 109) u120 120),Z1499,Z1499⟩,⟨(R Z2289 u106 106),(R (R Z6489 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7755 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z924,(R Z4678 u120 120),Z924,Z924⟩,⟨Z1744,(R Z5568 u120 120),Z1744,Z1744⟩,⟨Z2606,(R Z6913 u46 46),Z2606,Z2606⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3762,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1176,(R (R Z4847 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1978,(R Z5794 u109 109),Z1978,Z1978⟩,⟨(R u117 Z2784 117),(R Z7199 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4001 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1370 91),(R (R Z5105 u86 86) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨(R u57 Z2956 57),(R Z7480 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4394,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5334,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6642 u47 47),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3209,(R (R Z7811 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z986 4),Z4722,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,(R Z5669 u106 106),Z1808,Z1808⟩,⟨Z2659,Z6947,Z2659,Z2659⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3803,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R (R Z4863 u14 14) u78 78) u106 106),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2021,(R Z5829 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2844 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4039 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1392 91),(R Z5176 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2230,Z6242,Z2230,Z2230⟩,⟨(R u121 Z3028 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4509,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u91 Z1597 91),Z5405,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2482,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2482,Z2482⟩,⟨Z3325,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u53 Z1030 53),(R (R Z4768 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1848 68),(R Z5704 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z7005 u46 46),Z2690,Z2690⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,(R (R Z4792 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u117 Z1907 117),Z5736,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R Z7091 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨Z1288,(R (R Z4883 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2056,(R Z5859 u120 120),Z2056,Z2056⟩,⟨(R u57 Z2926 57),(R Z7367 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4182 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1472,Z5267,Z1472,Z1472⟩,⟨Z2264,Z6377,Z2264,Z2264⟩,⟨Z3093,(R (R Z7687 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z879,(R Z4606 u120 120),Z879,Z879⟩,⟨(R u65 Z1694 65),(R Z5555 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6850,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3726,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1157,(R (R Z4823 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1965,(R (R Z5775 u106 106) u120 120),Z1965,Z1965⟩,⟨(R u117 Z2752 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3884,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1326,Z1326⟩,⟨(R u57 Z2095 57),Z6030,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z7441 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4274 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1504 32),(R Z5294 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2293,Z6509,Z2293,Z2293⟩,⟨Z3158,(R (R Z7763 u46 46) u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z954 91),Z4686,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1762 u106 106),Z5574,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,Z6920,Z2610,Z2610⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1180,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1180,Z1180⟩,⟨Z2000,Z5806,Z2000,Z2000⟩,⟨Z2806,(R Z7224 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1375 91),(R Z5114 u86 86),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2215 u47 47),Z6174,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2977 121),(R Z7486 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4414,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5359 u120 120),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2444,(R Z6662 u47 47),Z2444,Z2444⟩,⟨(R (R Z3234 u47 47) u64 64),Z7821,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4756 u14 14) u78 78) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z5678,Z1816,Z1816⟩,⟨Z2665,Z6965,Z2665,Z2665⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3823,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4867 u14 14) u78 78) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2025,(R (R Z5833 u109 109) u120 120),Z2025,Z2025⟩,⟨(R u117 Z2848 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z456,(R (R Z4046 u14 14) u78 78),Z456,Z456⟩,⟨(R u32 Z1406 32),(R (R Z5183 u86 86) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2235,Z6274,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4530,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1611 32),(R Z5522 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2489,Z6734,Z2489,Z2489⟩,Z3341⟩,⟨⟨(R u53 Z1041 53),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),(R Z5710 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,(R (R Z7021 u64 64) u128 128),Z2706,Z2706⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R (R Z4779 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z5720,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2716,(R Z7034 u47 47),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨Z2882,Z7295,Z2882,Z2882⟩⟩,⟨⟨(R Z490 u106 106),(R Z4143 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1429 91),(R Z5204 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2240,Z6298,Z2240,Z2240⟩,⟨Z3061,(R (R Z7651 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4554 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1620 32),Z5530,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2501 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1130,(R (R Z4797 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨(R u117 Z2740 117),Z7116,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3873,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1300,(R (R Z4888 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2067,Z5866,Z2067,Z2067⟩,⟨(R u121 Z2931 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4211,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1478,(R Z5275 u106 106),Z1478,Z1478⟩,⟨Z2273,Z6422,Z2273,Z2273⟩,⟨(R Z3101 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z899,(R Z4641 u109 109),Z899,Z899⟩,⟨Z1712,(R Z5560 u109 109),Z1712,Z1712⟩,⟨Z2582,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2582,Z2582⟩,Z3460⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3738,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1164,(R (R Z4840 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1971,(R (R Z5783 u106 106) u120 120),Z1971,Z1971⟩,⟨(R u53 Z2757 53),(R Z7184 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z3978 u14 14) u78 78) u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1335,(R Z5057 u86 86),Z1335,Z1335⟩,⟨Z2140,Z6094,Z2140,Z2140⟩,⟨(R u57 Z2949 57),(R Z7458 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4299 u120 120),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1513 32),Z5306,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2320 u46 46),(R (R Z6566 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3183 u46 46),(R (R Z7791 u46 46) u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z970,Z4702,Z970,Z970⟩,⟨Z1777,Z5586,Z1777,Z1777⟩,⟨Z2634,(R (R Z6931 u64 64) u128 128),Z2634,Z2634⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3786,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1187 32),(R (R Z4856 u14 14) u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2009,Z5814,Z2009,Z2009⟩,⟨(R u53 Z2817 53),Z7251,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4022 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1384 91),(R (R Z5154 u86 86) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2221,Z6214,Z2221,Z2221⟩,⟨(R u57 Z3001 57),Z7510,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4486,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1567 15),(R Z5379 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2452 u79 79),Z6682,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R Z3258 u128 128),(R Z7833 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4761 u14 14) u78 78) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z5687,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,Z6980,Z2671,Z2671⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R (R Z4783 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u53 Z1879 53),(R Z5727 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z7042,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3835,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1270 121),(R (R (R Z4876 u14 14) u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2040,Z5846,Z2040,Z2040⟩,⟨(R u57 Z2915 57),(R Z7304 u47 47),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4166 u86 86),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1446 u96 96),Z5234,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2245,(R Z6334 u46 46),Z2245,Z2245⟩,⟨(R Z3074 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4573 u106 106) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5540,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2505 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1135,Z1135⟩,⟨Z1952,Z5750,Z1952,Z1952⟩,⟨(R u117 Z2744 117),Z7135,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3877,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1310,(R (R Z4892 u14 14) u78 78),Z1310,Z1310⟩,⟨(R Z2079 u120 120),Z5958,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2936 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z569,Z4230,Z569,Z569⟩,⟨Z1495,Z5283,Z1495,Z1495⟩,⟨Z2278,Z6469,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7740 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z915 u86 86),Z4666,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1734,(R Z5565 u109 109),Z1734,Z1734⟩,⟨Z2600,Z6905,Z2600,Z2600⟩,Z3481⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3758,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1172,(R (R Z4844 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1975,(R Z5791 u109 109),Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z7193,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3986 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,(R Z5072 u86 86),Z1339,Z1339⟩,⟨(R Z2159 u46 46),Z6122,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2953 57),(R Z7475 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,Z4311,Z619,Z619⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5310,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6626 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3206 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4714 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,(R Z5663 u106 106),Z1789,Z1789⟩,⟨Z2646,(R Z6942 u46 46),Z2646,Z2646⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3797,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),(R (R (R (R Z4860 u14 14) u78 78) u106 106) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,(R Z5823 u109 109),Z2013,Z2013⟩,⟨(R u53 Z2821 53),(R Z7262 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1389 91),(R Z5163 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2225,Z6226,Z2225,Z2225⟩,⟨(R u57 Z3013 57),(R (R Z7530 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4499 u120 120),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u91 Z1590 91),Z5402,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3263,(R (R Z7842 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4765 u14 14) u78 78) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z5699,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,(R Z6998 u47 47),Z2680,Z2680⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1090,Z1090⟩,⟨(R u53 Z1891 53),(R Z5731 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2728 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3858,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4880 u14 14) u78 78) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2052,Z5852,Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4174 u86 86) u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1469,(R Z5260 u109 109),Z1469,Z1469⟩,⟨Z2256,Z6350,Z2256,Z2256⟩,⟨Z3086,(R Z7683 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z845 65),(R Z4579 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5548 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6833,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3721,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1152,(R (R Z4820 u14 14) u78 78),Z1152,Z1152⟩,⟨Z1961,(R (R Z5765 u106 106) u109 109),Z1961,Z1961⟩,⟨(R u117 Z2749 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3881,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R (R Z4896 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨(R u121 Z2940 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4242,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R Z5289 u109 109),Z1500,Z1500⟩,⟨(R Z2290 u106 106),(R (R Z6490 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7758 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4679 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1750,Z5570,Z1750,Z1750⟩,⟨Z2607,(R Z6914 u47 47),Z2607,Z2607⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1177,(R (R Z4848 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1981,(R Z5795 u109 109),Z1981,Z1981⟩,⟨(R u117 Z2785 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4003 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1372 91),(R Z5106 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2210 u47 47),Z6150,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2973 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4405 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5339,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2432,Z6646,Z2432,Z2432⟩,⟨Z3211,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4751 u14 14) u78 78) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R Z5670 u106 106),Z1813,Z1813⟩,⟨Z2660,Z6953,Z2660,Z2660⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3806,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2022,(R Z5830 u109 109),Z2022,Z2022⟩,⟨(R u117 Z2845 117),(R Z7275 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,(R (R Z4042 u14 14) u78 78),Z436,Z436⟩,⟨(R u91 Z1393 91),(R Z5177 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2232,Z6246,Z2232,Z2232⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4511,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5406,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2484,(R (R Z6710 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3331,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z4770 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z5705,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2691,(R Z7006 u47 47),Z2691,Z2691⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R (R Z4793 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u117 Z1909 117),Z5737,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3862,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1290,(R (R Z4884 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2057,Z5861,Z2057,Z2057⟩,⟨(R u57 Z2927 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4187 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,(R Z5270 u106 106),Z1473,Z1473⟩,⟨Z2265,Z6394,Z2265,Z2265⟩,⟨Z3094,(R Z7694 u47 47),Z3094,Z3094⟩⟩,⟨⟨Z882,Z4619,Z882,Z882⟩,⟨(R u65 Z1698 65),Z5556,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R (R Z4824 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1966,(R Z5776 u106 106),Z1966,Z1966⟩,⟨Z2753,Z7173,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3885,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1327,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1327,Z1327⟩,⟨(R u121 Z2123 121),Z6050,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4275 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,Z5296,Z1505,Z1505⟩,⟨(R Z2294 u106 106),Z6526,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z956,Z4690,Z956,Z956⟩,⟨(R Z1763 u106 106),Z5580,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,Z6923,Z2611,Z2611⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3780,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,(R (R Z4852 u14 14) u78 78),Z1181,Z1181⟩,⟨(R Z2001 u47 47),Z5810,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2807 53),(R Z7235 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1377 91),(R Z5135 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2216,Z6178,Z2216,Z2216⟩,⟨(R u121 Z2979 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4470,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1557 32),Z5362,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2448 u109 109),Z6666,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7822 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,(R Z5680 u109 109),Z1818,Z1818⟩,⟨Z2666,(R (R Z6970 u64 64) u128 128),Z2666,Z2666⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3826,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z4868 u14 14) u78 78) u109 109),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2026,(R (R Z5834 u109 109) u120 120),Z2026,Z2026⟩,⟨Z2865,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4047 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1407 32),(R Z5185 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2236,(R Z6284 u47 47),Z2236,Z2236⟩,⟨(R u121 Z3039 121),(R (R Z7587 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4538 u120 120),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1612 32),(R Z5524 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2491,Z6740,Z2491,Z2491⟩,Z3351⟩,⟨⟨(R u53 Z1043 53),(R (R Z4775 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),(R (R Z5713 u106 106) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,(R (R Z7026 u64 64) u128 128),Z2707,Z2707⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27244 ok27244)
