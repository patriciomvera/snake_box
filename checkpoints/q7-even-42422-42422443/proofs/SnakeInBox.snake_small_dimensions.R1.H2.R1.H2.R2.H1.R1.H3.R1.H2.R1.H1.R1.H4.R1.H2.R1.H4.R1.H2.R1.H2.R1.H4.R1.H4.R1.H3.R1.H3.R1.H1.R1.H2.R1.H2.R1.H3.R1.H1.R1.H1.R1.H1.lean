import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s38421 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 720658409120333846) (lf 90117)) (node (lf 3825541157) (lf 9060532324) (lf 3825541157) (lf 3825541157)) (node (lf 55530505150531) (lf 1144008871808647212) (lf 55530505150531) (lf 55530505150531)) (node (lf 909355) (lf 124805576261668) (lf 909355) (lf 909355))) (node (node (lf 1646745) (lf 3391869) (lf 103364830920736) (lf 1646745)) (node (lf 8707709976289488486540) (lf 1116991671687872540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129756131049668) (lf 7600977391653600460852) (lf 129756131049668) (lf 129756131049668)) (node (lf 974965) (lf 15235530846) (lf 974965) (lf 974965))) (node (node (lf 792721505079378060) (lf 14362402902) (lf 11140726822) (lf 792721505079378060)) (node (lf 1482805) (lf 102266258800686) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 9372080998813587701818) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007675) (lf 103363488743436) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 1116991671687872519) (lf 127555966140476) (lf 15944730714125)) (node (lf 855787295844221098) (lf 131955757547606) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690051153) (lf 1022401787338113038) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277079) (lf 855762000700489742) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3227993) (lf 7305757412386998288406) (lf 1597573)) (node (lf 1400875) (lf 1144050653720461432) (lf 1400875) (lf 1400875)) (node (lf 118211393151171) (lf 1080959575597170734) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941613) (lf 1022420481317765168) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 9060532229) (lf 6936723459416915230756) (lf 13624270987)) (node (lf 105015240155303) (lf 1008918473160097820) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606491791) (lf 1135006070466183220) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389599349) (lf 6789068428839538032652) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182728842672787832836) (lf 16912449543) (lf 855780692398161968) (lf 10182728842672787832836)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 9371954909019137376334) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529118) (lf 7010429358823966933006) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85837127663781805736280076) (lf 138547391594550) (lf 999906875724660804) (lf 85837127663781805736280076)) (node (lf 11658900734476825231388) (lf 16643981414) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 123709958062240) (lf 1022408384810631188) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227943) (lf 122055320911886) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3424613) (lf 127553416003606) (lf 565253)) (node (lf 12550758539) (lf 17046683676) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 8265069182209072152622) (lf 7047159881) (lf 7047159881)) (node (lf 15906480301) (lf 1022425979681292348) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 112159112134684) (lf 855774095328395300) (lf 918828891447050372)) (node (lf 62125695672361) (lf 1080987063388209180) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192721) (lf 1080977167783411766) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 8559982881516640485388) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 1116987274514333740) (lf 7305757431078695960632) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 16912449590) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930329) (lf 131948912361572) (lf 136904298930329) (lf 136904298930329)) (node (lf 3482023) (lf 720654011073822734) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 112159112331340) (lf 1044953867785797712) (lf 11476967587)) (node (lf 69823216672815) (lf 9371729710346070769708) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798886) (lf 124804636835862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 8560009907512451268628) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598033) (lf 3457393) (lf 118757591285786) (lf 598033)) (node (lf 97318390292621) (lf 837765192095219740) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 1080959575597563950) (lf 1695947) (lf 1695947)) (node (lf 17114718415) (lf 1022439174492110918) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140973581) (lf 11543814188) (lf 6936804525309719674918) (lf 1140973581)) (node (lf 132503030833321) (lf 95669054717996) (lf 132503030833321) (lf 132503030833321)) (node (lf 16376168596) (lf 918836585276473402) (lf 16376168596) (lf 16376168596)) (node (lf 13872496543863466033208) (lf 91268860657676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393365) (lf 1080959577006932014) (lf 855787288662622268) (lf 12416393365)) (node (lf 136901614280857) (lf 13691043916) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701903) (lf 1022398488668962828) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326221) (lf 792711605111881742) (lf 3326221) (lf 3326221))) (node (node (lf 810742502000967812) (lf 1135020364721520718) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12416589985) (lf 8855274919476792344620) (lf 12416589985) (lf 12416589985)) (node (lf 66528037642281) (lf 1022413883174158368) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440955) (lf 7010609506107596963860) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3440975) (lf 6936723451720333836310) (lf 155655)) (node (lf 7046897705) (lf 138547391594596) (lf 7046897705) (lf 7046897705)) (node (lf 11953940561512800755716) (lf 9372062976718496792620) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 109412288176133264657432618) (lf 1022413883576811558) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1006739467) (lf 3506557) (lf 104464342564896) (lf 1006739467)) (node (lf 26941189349415) (lf 123151745204252) (lf 26941189349415) (lf 26941189349415)) (node (lf 129756131000460) (lf 8265069185507607035956) (lf 129756131000460) (lf 129756131000460)) (node (lf 974899) (lf 6124958620587021942796) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 15033491552) (lf 6936804530807277813808) (lf 1812127763)) (node (lf 33538661720085) (lf 123156980039726) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 8855401037858544992332) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347548) (lf 891789697402585100) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237069837) (lf 112159112134710) (lf 12751339582) (lf 51129237069837)) (node (lf 855786745484361882) (lf 15033204832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332689952801) (lf 1022420479036063758) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 7305793436785970806798) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3178845) (lf 855766397941694486) (lf 1597575)) (node (lf 3959808043) (lf 12080021532) (lf 3959808043) (lf 3959808043)) (node (lf 963883583378350214) (lf 7527109347266800336942) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584194605) (lf 1044959919931719728) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 1105948) (lf 6789194542823244169252) (lf 1155085)) (node (lf 131403519221903) (lf 1117004865827602460) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770998050958) (lf 1144013269855158324) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566517) (lf 666609716838957068) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957909) (lf 17046757502) (lf 891809488611885104) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 136351522422836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885015) (lf 8855446079352376918102) (lf 16711885015) (lf 16711885015)) (node (lf 115457101795695841518534718) (lf 6124994650483552600078) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10625756950164750401552) (lf 139647037456438) (lf 999906875724759108) (lf 10625756950164750401552)) (node (lf 103916399665325) (lf 138554572243056) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 124804502519828) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 675621314140225556) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1613957) (lf 3424615) (lf 91269800181786) (lf 1613957)) (node (lf 26941055082509) (lf 837764092583575580) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 9298086850338686091310) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 124807186972732) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 117656670355484) (lf 108862657576996) (lf 9961448974183116652550)) (node (lf 11216124826914795126800) (lf 131948912345116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461164236816) (lf 1135030259721961526) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798679) (lf 720652911562194956) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 810743599498428462) (lf 104465953177656) (lf 5972893719)) (node (lf 66524279136309) (lf 117660227125306) (lf 66524279136309) (lf 66524279136309)) (node (lf 1818778) (lf 1135039055815114852) (lf 1818778) (lf 1818778)) (node (lf 3178761) (lf 90169483231246) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1135019264605519877) (lf 14898937936) (lf 8338730055520019054755)) (node (lf 17114325167) (lf 7600869300864496861228) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 1022407285701640218) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 738671708118220820) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187975) (lf 3424627) (lf 90170691190816) (lf 1187975)) (node (lf 97318390243469) (lf 1008901980485435420) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9298239972726016966702) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 15234465872) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 12080701492) (lf 101166210285606) (lf 2214731789)) (node (lf 16174686353) (lf 112161729380396) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587159) (lf 8855364999165921312826) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641238745) (lf 792710505600253964) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14564139161) (lf 1144009971790233646) (lf 107764756545596) (lf 14564139161)) (node (lf 1531963) (lf 139651667968076) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 1022407284762116108) (lf 15101321423) (lf 15101321423)) (node (lf 3260687) (lf 96766553096206) (lf 3260687) (lf 3260687))) (node (node (lf 88858040197222780681601030) (lf 117656670470230) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 104466222547104) (lf 8265060173910305767468) (lf 104466222547104) (lf 104466222547104)) (node (lf 136355549880520) (lf 124805307826208) (lf 136355549880520) (lf 136355549880520)) (node (lf 3162431) (lf 103364025614356) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 7305703369191469744150) (lf 286731)) (node (lf 15637749927) (lf 136348368306278) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 7600869301964008489006) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 91266109538342) (lf 1941675) (lf 1941675))) (node (node (lf 5033385995) (lf 3408255) (lf 108862389141536) (lf 5033385995)) (node (lf 34637904994319) (lf 138546787041308) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 9298086853637220974644) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023669) (lf 7010402336126691033100) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 835591) (lf 828759094633889840) (lf 12013707411)) (node (lf 103916265447603) (lf 136351119769646) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917878962077846) (lf 9371954907919625748556) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 114852565098911132447113276) (lf 999876089399083020) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129505521685) (lf 117656670355510) (lf 1044939574134669374) (lf 51129505521685)) (node (lf 68723570860085) (lf 138553498501216) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287299617) (lf 1022435872199081998) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 891790796914212878) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3277151) (lf 891795195766030358) (lf 1335443)) (node (lf 11745468587) (lf 13825064988) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 9297996778346138517550) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 1022421581366280248) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 95666437472284) (lf 7010591500505180471332) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 113256543404060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412365) (lf 9298276004821570879540) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114357) (lf 7305586270103599759372) (lf 16712114357) (lf 16712114357))) (node (node (lf 47832446984211) (lf 94566925910060) (lf 96763197915184) (lf 47832446984211)) (node (lf 31339772796967) (lf 13690830902) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 1135030259721994336) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204243271902) (lf 7305586271203111387150) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10625756950164750401552) (lf 102263507681338) (lf 13288210502) (lf 10625756950164750401552)) (node (lf 16980091061) (lf 139654889193596) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 1022401787874983958) (lf 1859779) (lf 1859779)) (node (lf 3359023) (lf 6936669407425293664276) (lf 3359023) (lf 3359023)))) (node (node (node (lf 319495) (lf 3211625) (lf 6936804518712649908250) (lf 319495)) (node (lf 33538124849165) (lf 1008900880973791260) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 9150593962542034059310) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 124807321092158) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198713999) (lf 9060515868) (lf 127554355527716) (lf 113811198713999)) (node (lf 11879702701) (lf 136347495743516) (lf 11879702701) (lf 11879702701)) (node (lf 16443449541) (lf 139646433280054) (lf 16443449541) (lf 16443449541)) (node (lf 16712130775) (lf 6936714439023520940044) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475609) (lf 837765197128482862) (lf 101161244426296) (lf 3825475609)) (node (lf 11511308765289750364200) (lf 131953878499386) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725987057741) (lf 1144052852273938532) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293449) (lf 7305658328797149446158) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 1008919575289135182) (lf 14898937948) (lf 88253503491431971867082756)) (node (lf 12819341489) (lf 9297969755648862617644) (lf 12819341489) (lf 12819341489)) (node (lf 62129454243913) (lf 1022421579353014298) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473719) (lf 91269397528596) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187973) (lf 3375481) (lf 792721501521838112) (lf 1187973)) (node (lf 130304007577741) (lf 1135002771930857500) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140365) (lf 837768490630168628) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225344864161882050265136) (lf 1859664) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5436088337) (lf 12483338298) (lf 8191201136722760400934) (lf 5436088337)) (node (lf 3959857203) (lf 11543543852) (lf 3959857203) (lf 3959857203)) (node (lf 65426915254295) (lf 9298167921729048674362) (lf 65426915254295) (lf 65426915254295)) (node (lf 1121531563521933528) (lf 6936804511016068513804) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1270030489893355530) (lf 918833288956182580) (lf 108864268189756) (lf 1270030489893355530)) (node (lf 94905178124558541550600218) (lf 13825261646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202833862863) (lf 124803965648908) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 8560117990604973473806) (lf 3195157) (lf 3195157))) (node (node (lf 95668787273862) (lf 1144031962157006934) (lf 95668787273862) (lf 95668787273862)) (node (lf 4765294659) (lf 9371864818334892130348) (lf 4765294659) (lf 4765294659)) (node (lf 1117024664621220008) (lf 15235022880) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227973) (lf 108861583835156) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 828744800177422358) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 139647037456486) (lf 12416589993) (lf 12416589993)) (node (lf 56630687883331) (lf 810743597283835950) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859787) (lf 124805710577702) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 3539327) (lf 1044923081460252704) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 1116994970222805020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 9371954894725486215220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023603) (lf 78074720927756) (lf 2023603) (lf 2023603))) (node (node (lf 801725406134829203) (lf 16644087928) (lf 846773492338098224) (lf 801725406134829203)) (node (lf 99517816152213) (lf 102266661453876) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 9372026965513663807564) (lf 1777753) (lf 1777753)) (node (lf 16980476092) (lf 9395994636) (lf 16980476092) (lf 16980476092))) (node (node (lf 33537050976269) (lf 8926314550) (lf 891820483728162884) (lf 33537050976269)) (node (lf 33538661785629) (lf 16643981412) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944727638820388896) (lf 1022399588717477908) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227941) (lf 9530114062) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3490145) (lf 10066984982) (lf 1089541)) (node (lf 11745452195) (lf 835612) (lf 11745452195) (lf 11745452195)) (node (lf 5973286981) (lf 918829988206706734) (lf 5973286981) (lf 5973286981)) (node (lf 16175177933) (lf 1044959920468590648) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835723) (lf 98959536390151) (lf 101166076067876) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 1008923970718318620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 1116994970222805046) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 6789095450437302304780) (lf 2023543) (lf 2023543))) (node (node (lf 83573018345606) (lf 963864887183458348) (lf 122057602613296) (lf 83573018345606)) (node (lf 34638307581975) (lf 819254) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272217) (lf 1144037459110969440) (lf 15101272217) (lf 15101272217)) (node (lf 1148553160883421374) (lf 7010456380421731205134) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1335331) (lf 1144016568860000314) (lf 999907975236386886) (lf 1335331)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 1022425977131155478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522863) (lf 6493974571253223391252) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1368199) (lf 3285391) (lf 103364428267546) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1116987273641295900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 1080959575597547566) (lf 13758980291) (lf 13758980291)) (node (lf 7449731119) (lf 15235317828) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 136348502523932) (lf 792724800056721446) (lf 7600842263877932630150)) (node (lf 11879702673) (lf 1135039055815114780) (lf 11879702673) (lf 11879702673)) (node (lf 16376332484) (lf 1144050653250650166) (lf 16376332484) (lf 16376332484)) (node (lf 66528305946681) (lf 90169349013516) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10805780631) (lf 95666437914670) (lf 122058139484216) (lf 10805780631)) (node (lf 12416622761) (lf 113263388508236) (lf 12416622761) (lf 12416622761)) (node (lf 1567305453124812828) (lf 1144050653250650214) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3195149) (lf 8560036925811680657422) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 113258758193230) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819243169) (lf 1144008871808253996) (lf 12819243169) (lf 12819243169)) (node (lf 62129454227529) (lf 124804905271322) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 6936804515414115024916) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253521) (lf 3473785) (lf 828750297735561248) (lf 1253521)) (node (lf 130304812884109) (lf 963869282075574300) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 8264979113515059462196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1085498367919587504) (lf 124809468690524) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456911) (lf 13825531982) (lf 8191210143922015158310) (lf 11879456911)) (node (lf 12148170899) (lf 138550008840236) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 9298239979323086733370) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531562716496056) (lf 101164465455116) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888236565) (lf 98964972814388) (lf 118759872987196) (lf 18143888236565)) (node (lf 103916399648923) (lf 139651802185806) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699579599) (lf 9396051980) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326229) (lf 846754801445732366) (lf 3326229) (lf 3326229))) (node (node (lf 3288670247) (lf 1080987064797626464) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 9298167914032467279916) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 1022420480512458788) (lf 893003) (lf 893003)) (node (lf 3211591) (lf 9932865556) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 87970996813846) (lf 155653)) (node (lf 7046766629) (lf 131950321729636) (lf 7046766629) (lf 7046766629)) (node (lf 11953832472922519257092) (lf 9298239971626505338924) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811083) (lf 124805576359972) (lf 811083) (lf 811083))) (node (node (lf 1646761) (lf 3416479) (lf 855771895499833376) (lf 1646761)) (node (lf 8707709974640019669132) (lf 1135006070465789980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713499443340) (lf 8265060178308352278580) (lf 112713499443340) (lf 112713499443340)) (node (lf 958563) (lf 15571116136) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 15033171973) (lf 118758396592166) (lf 1204243)) (node (lf 33538930286629) (lf 112161863598126) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 7896134317226884448332) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 104463000387596) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 1135006071070359604) (lf 108864402407486) (lf 33537051025429)) (node (lf 855787295844221082) (lf 136353804124246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051105) (lf 1022407284896333838) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293463) (lf 8191210130727875624974) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138823) (lf 3277145) (lf 846759198686937110) (lf 1138823)) (node (lf 3154485291) (lf 1144052852743716988) (lf 3154485291) (lf 3154485291)) (node (lf 7896134315035445444742) (lf 1116988373153005614) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194661) (lf 1022425978875985968) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 131950455947269) (lf 7010510435711887654948) (lf 11476885643)) (node (lf 97318524477583) (lf 112156897542172) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770998051014) (lf 1144013269855141940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121131109) (lf 6936642381429482881036) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 16912539772) (lf 8191210149419573297200) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 12080414772) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900407449987383320) (lf 1080977167783608398) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902529086) (lf 7305577264003856629774) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85837127663780156267462668) (lf 139646432886789) (lf 1044942872669454404) (lf 85837127663780156267462668)) (node (lf 12685107381) (lf 16912449638) (lf 12685107381) (lf 12685107381)) (node (lf 15101313184) (lf 1022418280415428628) (lf 15101313184) (lf 15101313184)) (node (lf 3260711) (lf 127552879132686) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3457381) (lf 6493974574551758274586) (lf 1155205)) (node (lf 6862972516324592599178) (lf 783720896249823260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 927837187461464110) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399170220) (lf 124807186874428) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 918828891648401540) (lf 112159246352412) (lf 104464611000356) (lf 918828891648401540)) (node (lf 62125695672337) (lf 1135030259721961500) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553310987325458780586000) (lf 1135020364117164086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 84671790792716) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 1135001673023848492) (lf 846777890384609336) (lf 1677910037)) (node (lf 1515577) (lf 17046683702) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843141784) (lf 136347495743588) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3514795) (lf 87970459942926) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 112159112347724) (lf 14496235600) (lf 12013838499)) (node (lf 1432179320012849198) (lf 810742494550982700) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 108203214782563297027211302) (lf 1044959918186889238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 87970862596116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3482023) (lf 10335518746) (lf 598041)) (node (lf 103915460059301) (lf 918829986595848220) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 1116988373153398830) (lf 13893197963) (lf 13893197963)) (node (lf 17114718383) (lf 1044959921408114758) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731791) (lf 11678031918) (lf 7305739406784581795878) (lf 2214731791)) (node (lf 11879686289) (lf 98967589650476) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 8855355991966666555450) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 6789194529629104635916) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877013) (lf 1116988374025961518) (lf 7969849227131725791292) (lf 14563877013)) (node (lf 16711622825) (lf 131955086458956) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418639) (lf 1022399588180606988) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 792711605917188110) (lf 3162383) (lf 3162383))) (node (node (lf 810742502202318980) (lf 1144027563976278094) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 855787295642878112) (lf 9150422824656682041388) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 108807751456828358694338600) (lf 1022418281220735008) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473723) (lf 846758099175309332) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286727) (lf 3457359) (lf 7305658333195195957270) (lf 286727)) (node (lf 11342766245) (lf 139646903238756) (lf 11342766245) (lf 11342766245)) (node (lf 13758931139) (lf 9372080991117006307372) (lf 13758931139) (lf 13758931139)) (node (lf 1958125) (lf 1022420480646676518) (lf 1958125) (lf 1958125))) (node (node (lf 1812045835) (lf 3539325) (lf 7305793446681575456800) (lf 1812045835)) (node (lf 26941189349391) (lf 6845546524) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 927840485996347444) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 6493893502061884063756) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 819205) (lf 7231952435987167510576) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 11677761582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 1008918473428697164) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347516) (lf 7969885229540465754124) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51131384569883) (lf 112159246352438) (lf 972881979291402302) (lf 51131384569883)) (node (lf 1548349) (lf 15033221216) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 1022425976594284558) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178785) (lf 882783597659455502) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3342685) (lf 855766398747000854) (lf 1204363)) (node (lf 3154468875) (lf 442396) (lf 3154468875) (lf 3154468875)) (node (lf 963883583311200390) (lf 8264979110216524578862) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389501029) (lf 15235153968) (lf 8389501029) (lf 8389501029))) (node (node (lf 24740957921293) (lf 94566925828124) (lf 8560081973902582349860) (lf 24740957921293)) (node (lf 105015105904807) (lf 1135019264605519900) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071978770998018190) (lf 9150666023434607001652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852564533) (lf 8559955859918876213260) (lf 7852564533) (lf 7852564533))) (node (node (lf 810731505810817156) (lf 783720902088310828) (lf 7969885249331675054128) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 138550545711156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 1135024762163871830) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388959) (lf 6493929531958414721038) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1297089471455658008) (lf 918836587491065914) (lf 13154091076) (lf 1297089471455658008)) (node (lf 139100906021045) (lf 139654083887216) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 124804502618132) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 82473304375316) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3457383) (lf 7010555466210603302938) (lf 1105927)) (node (lf 33538393350157) (lf 918828887084204060) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012101) (lf 1008901980754280494) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 1044959920737026108) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 117656804573212) (lf 11006509092) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 136347495727132) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839151171) (lf 1144037459110920246) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 720652912367501324) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 95661135872005) (lf 891813886658396216) (lf 2214797333)) (node (lf 66524279136297) (lf 123157785346106) (lf 66524279136297) (lf 66524279136297)) (node (lf 14899822746) (lf 1144046255204073572) (lf 14899822746) (lf 14899822746)) (node (lf 3211529) (lf 6494001589552452780046) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1135019265209892940) (lf 15570108496) (lf 1351717)) (node (lf 140200551866543) (lf 8264952087519248678956) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273498697) (lf 1022408385213284378) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 8560027921910960783380) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253511) (lf 3473779) (lf 91270202834976) (lf 1253511)) (node (lf 130304007577765) (lf 95664222879772) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 9372026949020989390894) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 122052435230800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 442373) (lf 7010609516003201613862) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 113261241024556) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65427317923927) (lf 9298086856935755857978) (lf 65427317923927) (lf 65427317923927)) (node (lf 136905641238713) (lf 792710506405560332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969822190145161576596) (lf 1144009971924451374) (lf 891816085681651772) (lf 7969822190145161576596)) (node (lf 34638710399003) (lf 117661569302606) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114603743) (lf 1022418279878557708) (lf 17114603743) (lf 17114603743)) (node (lf 3293455) (lf 6936804512115580141582) (lf 3293455) (lf 3293455))) (node (node (lf 88859811084653856798556166) (lf 1080981567239487574) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104465954111648) (lf 8855355984270085161004) (lf 104465954111648) (lf 104465954111648)) (node (lf 136355549880488) (lf 1022435873407041568) (lf 136355549880488) (lf 136355549880488)) (node (lf 3350935) (lf 104463537258516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 792716003158392854) (lf 548875)) (node (lf 11879653541) (lf 138547391594598) (lf 11879653541) (lf 11879653541)) (node (lf 47834058006599) (lf 7896017207143898185774) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958115) (lf 124805710479398) (lf 1958115) (lf 1958115))) (node (node (lf 80396297311661228071944203) (lf 3441023) (lf 87967104892960) (lf 80396297311661228071944203)) (node (lf 34637770743823) (lf 1008908577555300380) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232238784527) (lf 1008905279289163828) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007267) (lf 7305550241306580729868) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 1106022) (lf 8560118009296671146032) (lf 10403111059)) (node (lf 101716973740197) (lf 138550143057966) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568621101206) (lf 1135019264605716556) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16980541676) (lf 9395896332) (lf 16980541676) (lf 16980541676))) (node (node (lf 33537319477261) (lf 117656804573238) (lf 12751437886) (lf 33537319477261)) (node (lf 33539064438813) (lf 139653010145376) (lf 33539064438813) (lf 33539064438813)) (node (lf 12986944728738600517712) (lf 124804099964942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326241) (lf 891790797719519246) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597587) (lf 3318163) (lf 108861718052886) (lf 1597587)) (node (lf 11611234467) (lf 14362001436) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 9371783754641110941742) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 1022425979412856888) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 95666571690012) (lf 7231952429390097743908) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1080977167783411740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 9372080995515052818484) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072821) (lf 675616915288408076) (lf 2072821) (lf 2072821))) (node (node (lf 10256632912558071889926) (lf 837764097616855084) (lf 11811815472) (lf 10256632912558071889926)) (node (lf 34638441930791) (lf 13825065014) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 1144037459110953056) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204243271870) (lf 7969669057857863204878) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 15100813465) (lf 1080966174076698682) (lf 8191327255104513048646) (lf 15100813465)) (node (lf 16980091053) (lf 6641611587432091074604) (lf 16980091053) (lf 16980091053)) (node (lf 1859747) (lf 1022405086409916438) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 693635712649740308) (lf 3408175) (lf 3408175)))) (node (node (node (lf 581639) (lf 3359083) (lf 101165404979226) (lf 581639)) (node (lf 90671650296583557193433100) (lf 94564711235612) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996995) (lf 9298167915131978907694) (lf 5167996995) (lf 5167996995)) (node (lf 7449927727) (lf 1044959920871243838) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198697611) (lf 9060532252) (lf 6789194543922755797030) (lf 113811198697611)) (node (lf 97318524526737) (lf 138546787434524) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564237461) (lf 1135039055815114806) (lf 14564237461) (lf 14564237461)) (node (lf 17114783959) (lf 7231862344203410636812) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972959257) (lf 918829990421299246) (lf 12348686392) (lf 5972959257)) (node (lf 94300641405253634983526424) (lf 136351925076026) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332555702301) (lf 1135039055815114854) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326217) (lf 747675608838094862) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 113258623959118) (lf 15570108508) (lf 88255274378863047984037892)) (node (lf 12819341473) (lf 9371756731943835041836) (lf 12819341473) (lf 12819341473)) (node (lf 62129454243881) (lf 1022425977399590938) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522871) (lf 7010555462912068419604) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253509) (lf 3408249) (lf 96767761055776) (lf 1253509)) (node (lf 103915460010125) (lf 1144009971319816220) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 1116991671687888948) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510795824) (lf 124809066020952) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 12483354682) (lf 103365233573926) (lf 5436219409)) (node (lf 3959873587) (lf 11543560236) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 9371954898024021098554) (lf 52232641470535) (lf 52232641470535)) (node (lf 1121531563521933496) (lf 7231952416195958210572) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627475) (lf 927840488210939956) (lf 103360267681852) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 131955220676686) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967038159) (lf 1022435872064864268) (lf 14967038159) (lf 14967038159)) (node (lf 3227925) (lf 101164599672846) (lf 3227925) (lf 3227925))) (node (node (lf 95668720124038) (lf 123154228609120) (lf 95668720124038) (lf 95668720124038)) (node (lf 5570601027) (lf 9298086849239174463532) (lf 5570601027) (lf 5570601027)) (node (lf 1117024664621220008) (lf 1022408385884373028) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260741) (lf 9932767252) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 7969822184643240591382) (lf 1138821)) (node (lf 15637815465) (lf 1135039056419192944) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 9297969756748374245422) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 1044959919260631078) (lf 1859755) (lf 1859755))) (node (node (lf 13624254603) (lf 9060139013) (lf 10738171936) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1135009369000722460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439695047) (lf 98962892423220) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859763) (lf 5903624713299868942348) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 16644104312) (lf 8191201142220318539824) (lf 1220629)) (node (lf 103916265447573) (lf 112162266251316) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 8855401038958056620110) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104597409980) (lf 122055186694156) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 51129237020685) (lf 131950321729590) (lf 8191246189211708604484) (lf 51129237020685)) (node (lf 68723570810925) (lf 16912449636) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025179297) (lf 1022401787740766228) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260709) (lf 118756785979406) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3514795) (lf 118757322850326) (lf 106501)) (node (lf 12550791339) (lf 16107044892) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 8855355985369596788782) (lf 7047028805) (lf 7047028805)) (node (lf 16175177901) (lf 15235219512) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 98965106622492) (lf 7010609514903689986084) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 117654589980700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 1135009369000722486) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523817079) (lf 6936669403027247153164) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 94566926286892) (lf 127555160834096) (lf 963853893275631750)) (node (lf 65424633159703) (lf 835638) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 9298240000213807661152) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 84671925010446) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 927853682350473292) (lf 13288308806) (lf 2617548835)) (node (lf 34638576148527) (lf 8264925065921484406828) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 124804636737558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 6789122476433113088020) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3375473) (lf 104463939911706) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 1144008871808172060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679563) (lf 1116988373153382446) (lf 1679563) (lf 1679563)) (node (lf 17114734831) (lf 124807857963078) (lf 17114734831) (lf 17114734831))) (node (node (lf 927837190414786694) (lf 138546786828293) (lf 8191147093527231856678) (lf 927837190414786694)) (node (lf 16174686383) (lf 1144046255204073500) (lf 16174686383) (lf 16174686383)) (node (lf 14497120404) (lf 1144052852273938486) (lf 14497120404) (lf 14497120404)) (node (lf 66527500640313) (lf 6936723446222775697420) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393367) (lf 95666572132398) (lf 127555697705016) (lf 12416393367)) (node (lf 12416622745) (lf 117661435084876) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1144052852273938534) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 91268994875406) (lf 3244301) (lf 3244301))) (node (node (lf 6641602578041397330052) (lf 1080977169192976462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685090993) (lf 7527109346167288709164) (lf 12685090993) (lf 12685090993)) (node (lf 62129454227497) (lf 1044959918455324698) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 7010591491709087449108) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3187075) (lf 101165807632416) (lf 1384593)) (node (lf 6936768500368374268044) (lf 1008905279020367900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 8855274923874838855732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507124990128) (lf 127558583386204) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805715085) (lf 14362001413) (lf 104464745218086) (lf 10805715085)) (node (lf 12550824099) (lf 139649520484396) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 9372026955618059157562) (lf 122610110881991) (lf 122610110881991)) (node (lf 1121530463204868280) (lf 7010609501709550452748) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18143888236557) (lf 98965107032116) (lf 1044938474623041596) (lf 18143888236557)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465621446862) (lf 15234859020) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162391) (lf 8191201123528620867598) (lf 3162391) (lf 3162391))) (node (node (lf 3825541159) (lf 1080987064931844192) (lf 3825541159) (lf 3825541159)) (node (lf 13624729795) (lf 9371954890327439704108) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 1022421580024102948) (lf 892971) (lf 892971)) (node (lf 3260743) (lf 122055723565076) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 6936714444521079078934) (lf 548869)) (node (lf 3825606697) (lf 136348368306276) (lf 3825606697) (lf 3825606697)) (node (lf 97926681079912863791333380) (lf 9372026947921477763116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811051) (lf 1044959919126413348) (lf 811051) (lf 811051))) (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7969849211738563002400) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1144013269854748700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 918833286741590068) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958515) (lf 5534662810227242549260) (lf 958515) (lf 958515))) (node (node (lf 1543675923) (lf 15033475168) (lf 11140825126) (lf 1543675923)) (node (lf 33538930286613) (lf 113261375242286) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415255) (lf 9150512914241415659596) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329235005) (lf 8191237151226128269324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237069845) (lf 1144013269854748677) (lf 972881979022901310) (lf 51129237069845)) (node (lf 855787295844155546) (lf 138552827412566) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690018385) (lf 1022413881966198798) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 8560145012202737745934) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3293529) (lf 846759199492243478) (lf 1204359)) (node (lf 3959791659) (lf 11543085084) (lf 3959791659) (lf 3959791659)) (node (lf 927851487757353094) (lf 1135002771930923054) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8389533805) (lf 124806381568048) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 138547391594503) (lf 747687703466000420) (lf 13624369291)) (node (lf 131403519221927) (lf 112157031759900) (lf 131403519221927) (lf 131403519221927)) (node (lf 999912930287337614) (lf 1080962874132447284) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121131061) (lf 7231790286609372577804) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836931263069331460) (lf 17046741118) (lf 104465416306736) (lf 10182836931263069331460)) (node (lf 6936804533563976614036) (lf 12080431156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 1135020364117360718) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902398014) (lf 8559955861018387841038) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1318945) (lf 139646903238710) (lf 13153992772) (lf 1318945)) (node (lf 12685107373) (lf 17046683750) (lf 12685107373) (lf 12685107373)) (node (lf 123709958062240) (lf 1022420479438716948) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309863) (lf 5903633724897170210836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3359079) (lf 87971265249306) (lf 1220741)) (node (lf 1417261) (lf 810742494416699420) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 927837187595681838) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 1022435875286089788) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 113258623778844) (lf 882795692287361060) (lf 1171471)) (node (lf 11215841098488869093392) (lf 1144037459110920220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901283135817486237712) (lf 117654589980726) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 6493974566855176880140) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 1144008872278605868) (lf 103366441533496) (lf 2214797335)) (node (lf 31339772813353) (lf 112162668904506) (lf 31339772813353) (lf 31339772813353)) (node (lf 14966939803) (lf 138546787434596) (lf 14966939803) (lf 14966939803)) (node (lf 3547567) (lf 7305649321597894688782) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1080976069681348684) (lf 122052099670096) (lf 11476983971)) (node (lf 12819325103) (lf 6862999537914772619308) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 15234940950) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 7010501419716539875348) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598057) (lf 3359091) (lf 127553684439066) (lf 598057)) (node (lf 103915460059277) (lf 927837185984806940) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663171) (lf 1135002771931316270) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 15235334214) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473615) (lf 11678048302) (lf 828753596270444582) (lf 3288473615)) (node (lf 16174686381) (lf 11543167020) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721043) (lf 8265069188806141919290) (lf 52232775721043) (lf 52232775721043)) (node (lf 136905775456441) (lf 7010555458514021908492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416458905) (lf 1135002772535476270) (lf 8560145037491505184828) (lf 12416458905)) (node (lf 16711622809) (lf 136353133035596) (lf 16711622809) (lf 16711622809)) (node (lf 1576312652513853518) (lf 1022401787203895308) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3211535) (lf 8191147080333092323342) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 1144027564110495822) (lf 1368103) (lf 1368103)) (node (lf 104466222612656) (lf 9297996777246626889772) (lf 104466222612656) (lf 104466222612656)) (node (lf 136905372803273) (lf 1022420480244023328) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522875) (lf 846758099980615700) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3490127) (lf 747680006884605974) (lf 548871)) (node (lf 11879653543) (lf 139647037456484) (lf 11879653543) (lf 11879653543)) (node (lf 13758963909) (lf 6862999539014284247086) (lf 13758963909) (lf 13758963909)) (node (lf 1941731) (lf 1022421580158320678) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 3359103) (lf 882793493264105504) (lf 1812062219)) (node (lf 34637904994343) (lf 131948911968284) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139599) (lf 927840486130565172) (lf 44535523139599) (lf 44535523139599)) (node (lf 811059) (lf 6789041407241773760524) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1089636) (lf 7305739412282139934768) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 11677777966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 8855446073854818779212) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 108861046964236) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 18143888187405) (lf 113258623778870) (lf 8191327250706466537534) (lf 18143888187405)) (node (lf 33539064504365) (lf 131956428636256) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800609) (lf 78071970005006) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211553) (lf 8191237152325639897102) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3162463) (lf 104463671476246) (lf 1335435)) (node (lf 3959775267) (lf 12482723868) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 837765194913890350) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 846777891659677752) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217805837) (lf 94567060045852) (lf 96768029491236) (lf 42334217805837)) (node (lf 105015105872015) (lf 1008919572671741980) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092016033906830) (lf 9298239976024551850036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582645) (lf 81373255860236) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 783720902222528556) (lf 108863462883376) (lf 1237015)) (node (lf 9002857884217955877012) (lf 139650057355316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 123152148234336) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310257855) (lf 6789077437138304417806) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1297089471455658000) (lf 927843786745823290) (lf 127556503011396) (lf 1297089471455658000)) (node (lf 139100906021037) (lf 138555109113976) (lf 139100906021037) (lf 139100906021037)) (node (lf 811075) (lf 1044959918052671508) (lf 811075) (lf 811075)) (node (lf 3506477) (lf 6493947549655459119124) (lf 3506477) (lf 3506477)))) (node (node (node (lf 122887) (lf 3506535) (lf 792718202986954778) (lf 122887)) (node (lf 59927477755949) (lf 927836086473162780) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638143177) (lf 1008901980888498222) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 12617277500) (lf 7584210991) (lf 7584210991))) (node (node (lf 81605370723237347941498886) (lf 123154362794012) (lf 11006607396) (lf 81605370723237347941498886)) (node (lf 11216124826914660876304) (lf 138546787418140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839151123) (lf 139646433263670) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 87970325725196) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 95666437537838) (lf 7969885253729721565240) (lf 3825410069)) (node (lf 66524279136281) (lf 12483067962) (lf 66524279136281) (lf 66524279136281)) (node (lf 1654938) (lf 1135043453861691492) (lf 1654938) (lf 1654938)) (node (lf 3227913) (lf 6789149494732342476814) (lf 3227913) (lf 3227913))) (node (node (lf 29140078338083) (lf 1144026464464650316) (lf 14496268376) (lf 29140078338083)) (node (lf 139650796044462) (lf 810742497637990444) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273498665) (lf 1022418280818081818) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408183) (lf 90169885884436) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384583) (lf 3539315) (lf 6789194540624220913696) (lf 1384583)) (node (lf 103915728511117) (lf 95664357097500) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 9372062977818008420398) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992464) (lf 124809468690512) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 1089590) (lf 7305757421183091310630) (lf 5435957261)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 9298122885732774887482) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905641107641) (lf 8560081960708442816524) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269787) (lf 98964972421172) (lf 7969885255928744820796) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 123159127523406) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025162959) (lf 1022420478901846028) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 7305739393590442262542) (lf 3326223) (lf 3326223))) (node (node (lf 783718705347707014) (lf 1117010364258517078) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 103366442483872) (lf 9150503889449974857772) (lf 103366442483872) (lf 103366442483872)) (node (lf 131957033337000) (lf 124805307924512) (lf 131957033337000) (lf 131957033337000)) (node (lf 3547567) (lf 882786896194338836) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 96767089967126) (lf 286739)) (node (lf 12416524453) (lf 138547525812326) (lf 12416524453) (lf 12416524453)) (node (lf 56630151028807) (lf 8264952088618760306734) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958091) (lf 91267720151078) (lf 1958091) (lf 1958091))) (node (node (lf 9597722763) (lf 3473791) (lf 10738073632) (lf 9597722763)) (node (lf 34637770711055) (lf 102261292744732) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 8855446060660679245876) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007219) (lf 639588118269378572) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 16107217008) (lf 101166881374256) (lf 12013723795)) (node (lf 101716973740181) (lf 139649654702126) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270018969750) (lf 1080976068271980620) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104597409980) (lf 118756651761676) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 51129505521677) (lf 123154362794038) (lf 122058542137406) (lf 51129505521677)) (node (lf 68723570860077) (lf 835684) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600517664) (lf 1044959917650018318) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178789) (lf 108861181181966) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3375457) (lf 972859988790345750) (lf 1597603)) (node (lf 12550774955) (lf 15033171996) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 7600977388355065577518) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 124806918438968) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136196747268) (lf 98959536390149) (lf 828752496758816804) (lf 81000834017453136196747268)) (node (lf 8781442908838841073806) (lf 1117005965339246620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192783) (lf 918836583665713206) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549813) (lf 675616916093714444) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256777027746147745798) (lf 918828890909671468) (lf 118759067680816) (lf 10256777027746147745798)) (node (lf 34638441930775) (lf 14362001462) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272265) (lf 1080987063388258400) (lf 15101272265) (lf 15101272265)) (node (lf 140204243140798) (lf 82472901722126) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 15100813457) (lf 1116994971095728186) (lf 8560262136579375169606) (lf 15100813457)) (node (lf 139100905971885) (lf 783720896786710572) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 1022407285433204758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 8559982885914686996500) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1171591) (lf 3391851) (lf 7010609509406131847194) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 94564845453340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12175202411205714526218) (lf 9371954891426951331886) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523735119) (lf 12751495230) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 131950321729564) (lf 7305703377987562766374) (lf 783705509597364358)) (node (lf 132503030849709) (lf 139646433280028) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443449493) (lf 1144046255204073526) (lf 16443449493) (lf 16443449493)) (node (lf 139654621749462) (lf 738667310071709708) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 5973155865) (lf 1008901982968873006) (lf 118759604551736) (lf 5973155865)) (node (lf 11511308765289750265880) (lf 138550948364346) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057693) (lf 1144046255204073574) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490059) (lf 747675609643401230) (lf 3490059) (lf 3490059))) (node (node (lf 95119098552483) (lf 113258758176846) (lf 127558247841886) (lf 95119098552483)) (node (lf 12819308721) (lf 837764092583657516) (lf 12819308721) (lf 12819308721)) (node (lf 66527500754985) (lf 124804905173018) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211577) (lf 792714904452071444) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384581) (lf 3424633) (lf 6936804522011184791584) (lf 1384581)) (node (lf 130304812884133) (lf 98959670804508) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1144013269854765108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507124990184) (lf 1044959922616074328) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731956877) (lf 13691297868) (lf 855775194034716710) (lf 9731956877)) (node (lf 12550840499) (lf 131952938975276) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470487) (lf 1135009369001066554) (lf 52232641470487) (lf 52232641470487)) (node (lf 1121531563521802424) (lf 7305739392490930634764) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550627467) (lf 927840488345157684) (lf 12617121852) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 136353267253326) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587351) (lf 124803965747212) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 7010609502809062080526) (lf 3277077) (lf 3277077))) (node (node (lf 1384489) (lf 123154362826848) (lf 1384489) (lf 1384489)) (node (lf 5033746499) (lf 8265105209906579554348) (lf 5033746499) (lf 5033746499)) (node (lf 909421) (lf 1022413883442593828) (lf 909421) (lf 909421)) (node (lf 3293509) (lf 118757188632596) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 101165136543766) (lf 1204357)) (node (lf 15637881001) (lf 1144046255673950320) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 9371756733043346669614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 15235072038) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 113258757996549) (lf 122056528871456) (lf 10403045515)) (node (lf 97318524510375) (lf 1144016568389681180) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491847) (lf 1080962874132430900) (lf 131406606491847) (lf 131406606491847)) (node (lf 135256306630834) (lf 6051198665889813790732) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 29139004465171) (lf 16912449541) (lf 8560136023695180660784) (lf 29139004465171)) (node (lf 101716973625493) (lf 113261777895476) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 1008919573074542670) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 127552744914956) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569877) (lf 131950455947318) (lf 108864805060676) (lf 51131384569877)) (node (lf 68723570810909) (lf 17046683748) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101313240) (lf 1022405086275698708) (lf 15101313240) (lf 15101313240)) (node (lf 3309861) (lf 999877188910809102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3375461) (lf 10067083286) (lf 172037)) (node (lf 11745452171) (lf 16643981340) (lf 11745452171) (lf 11745452171)) (node (lf 5973352521) (lf 9298077843139431333934) (lf 5973352521) (lf 5973352521)) (node (lf 16980484301) (lf 1022421581634715708) (lf 16980484301) (lf 16980484301))) (node (node (lf 774698310208405636) (lf 9060139036) (lf 846766895268331556) (lf 774698310208405636)) (node (lf 1450033) (lf 123152013983772) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1008919572671742006) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147495) (lf 693631313797922828) (lf 8121147495) (lf 8121147495))) (node (node (lf 117657945956486) (lf 94566926303276) (lf 7010609525898806263864) (lf 117657945956486)) (node (lf 93696104730989123407855654) (lf 16107044918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711884953) (lf 9372026976508780085344) (lf 16711884953) (lf 16711884953)) (node (lf 3195139) (lf 6493974567954688507918) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 963882479369502796) (lf 122059079008326) (lf 2886000675)) (node (lf 69823216705591) (lf 783720899873718316) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 1022435872735952918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 6936696429023057936404) (lf 3211569) (lf 3211569)))) (node (node (node (lf 204817) (lf 3408241) (lf 84668570009626) (lf 204817)) (node (lf 97318390292645) (lf 810743593928343580) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1135002771931299886) (lf 13758980235) (lf 13758980235)) (node (lf 16175194319) (lf 1022435875957178438) (lf 16175194319) (lf 16175194319))) (node (node (lf 927837190347636870) (lf 138547391594524) (lf 8560081975002093977638) (lf 927837190347636870)) (node (lf 132503030849681) (lf 1135043453861691420) (lf 132503030849681) (lf 132503030849681)) (node (lf 16376332436) (lf 7600977394952135344186) (lf 16376332436) (lf 16376332436)) (node (lf 13872496543863466164312) (lf 7010510422517748121612) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877015) (lf 95666437931054) (lf 7231979464182001549372) (lf 14563877015)) (node (lf 16711622837) (lf 123158993305676) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 9372081028500401651824) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 6789194530728616263694) (lf 3260685) (lf 3260685))) (node (node (lf 774711505958748292) (lf 1080977169327194190) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12685090977) (lf 7600896322462261133356) (lf 12685090977) (lf 12685090977)) (node (lf 66527500738601) (lf 15234973722) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359035) (lf 828743700665794580) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646737) (lf 3219847) (lf 846764697050382368) (lf 1646737)) (node (lf 8707709976289488486564) (lf 98962757812252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 9297996781644673400884) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124957360) (lf 1859676) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11879456909) (lf 14362386518) (lf 108862791794726) (lf 11879456909)) (node (lf 12550824083) (lf 98967723868206) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 9298276008120105762874) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 7305757406889440149516) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477275) (lf 1080962875541815348) (lf 12617220156) (lf 33537319477275)) (node (lf 105015911276699) (lf 14362116182) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 1022398488803180558) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 8560136005003482988558) (lf 3211543) (lf 3211543))) (node (node (lf 7046766631) (lf 1144037459580928096) (lf 7046766631) (lf 7046766631)) (node (lf 1017924579749298371) (lf 1080958476085919788) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 909411) (lf 1022424878559035428) (lf 909411) (lf 909411)) (node (lf 3293511) (lf 127553281785876) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 90170020102166) (lf 90119)) (node (lf 7046832169) (lf 136347495727111) (lf 7046832169) (lf 7046832169)) (node (lf 11953940559313576148996) (lf 9298276000423524368428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 614443) (lf 15235055652) (lf 614443) (lf 614443))) (node (node (lf 1138699) (lf 3473789) (lf 8191210140623480274976) (lf 1138699)) (node (lf 1433647) (lf 102258474139676) (lf 1433647) (lf 1433647)) (node (lf 129756131049612) (lf 8855355988668131672116) (lf 129756131049612) (lf 129756131049612)) (node (lf 974947) (lf 5903597691702104670220) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 15033171975) (lf 127554489745446) (lf 1812111379)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 9371873843126332932172) (lf 135804653068487) (lf 135804653068487)) (node (lf 68726792364093) (lf 107761535320076) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025421) (lf 102263507337270) (lf 999903577189777470) (lf 33537051025421)) (node (lf 846779546229620890) (lf 139652339056726) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690018337) (lf 1022418280012775438) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 104463134605326) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3342681) (lf 103364159832086) (lf 1335431)) (node (lf 3154468899) (lf 11677319196) (lf 3154468899) (lf 3154468899)) (node (lf 963880284776317062) (lf 1144009971319881774) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194637) (lf 124806381666352) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 229381) (lf 91270471270436) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 1080976068271767580) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071970524325265550) (lf 1116991671688282164) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566565) (lf 666609716033650700) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147925139) (lf 17046683655) (lf 107763951239216) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 131953475846196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 9372026966613175435342) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544365527102) (lf 81373390077966) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1297054836503805968) (lf 139646432886791) (lf 8560262135479863541828) (lf 1297054836503805968)) (node (lf 16980091067) (lf 136355548954736) (lf 16980091067) (lf 16980091067)) (node (lf 15101264032) (lf 1022425976996937748) (lf 15101264032) (lf 15101264032)) (node (lf 3375405) (lf 6789077440436839301140) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1351813) (lf 3408231) (lf 7010510430214329516058) (lf 1351813)) (node (lf 33538393350181) (lf 94561624227868) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 8855364992568851546158) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 103360737542204) (lf 7584211047) (lf 7584211047))) (node (node (lf 43433863553039) (lf 113258757996572) (lf 107763145932836) (lf 43433863553039)) (node (lf 91882494582086001678942224) (lf 6845923356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461298454544) (lf 1080987063388209206) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800631) (lf 6936696424625011425292) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 810743599364210734) (lf 855785089639366712) (lf 3825410071)) (node (lf 31339772813337) (lf 113262180548666) (lf 31339772813337) (lf 31339772813337)) (node (lf 1818826) (lf 139646433280100) (lf 1818826) (lf 1818826)) (node (lf 3383707) (lf 8560027918612425900046) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 1117004866700378188) (lf 753744) (lf 12013854883)) (node (lf 17114325179) (lf 7527082324569524437036) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 1022405086678351898) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 7231862348601457147924) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 738678305187987488) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 963865983540641820) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 1144009971320274990) (lf 1663115) (lf 1663115)) (node (lf 1144046262788145326) (lf 124809065988176) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5435957263) (lf 12080685108) (lf 8560118003799113007142) (lf 5435957263)) (node (lf 16174686377) (lf 102266124582956) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 927843784531230778) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775325369) (lf 7305703363693911605260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563942553) (lf 1135002772669693998) (lf 104466221613116) (lf 14563942553)) (node (lf 1116994424494424216) (lf 138552156323916) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101321431) (lf 1022405085738827788) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 8560081961807954444302) (lf 3244303) (lf 3244303))) (node (node (lf 56628540203047) (lf 1008923973335646294) (lf 56628540203047) (lf 56628540203047)) (node (lf 104466222612640) (lf 9371783753541599313964) (lf 104466222612640) (lf 104466222612640)) (node (lf 136905372803241) (lf 1022425977802244128) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178813) (lf 8560136008302017871892) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 91269531746326) (lf 155659)) (node (lf 12416524455) (lf 131950321729638) (lf 12416524455) (lf 12416524455)) (node (lf 918844288368394372) (lf 7527082325669036064814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 1022425978204897318) (lf 1941707) (lf 1941707))) (node (node (lf 5033287691) (lf 3383707) (lf 891800692518862880) (lf 5033287691)) (node (lf 26941189316623) (lf 136347495350300) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 8855364995867386429492) (lf 52232238784583) (lf 52232238784583)) (node (lf 111830139851395718072385586) (lf 6936615359831718608908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1106020) (lf 828759093828583472) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 131953073193006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568621101254) (lf 9298167931624653324364) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14020088513050138345532) (lf 76971988615180) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 33537319477269) (lf 113258757996598) (lf 118760007204926) (lf 33537319477269)) (node (lf 33539064504349) (lf 136354475212896) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555735073) (lf 124804099866638) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244321) (lf 107761669537806) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3244383) (lf 891795194960723990) (lf 1597579)) (node (lf 3959775243) (lf 13690830876) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 9150422825756193669166) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 1022420481854636088) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 95660598853637) (lf 6936804524210208047140) (lf 80999653353768227677749252)) (node (lf 131404458746023) (lf 113256409186332) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523156041) (lf 9372026952319524274228) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040053) (lf 6936651388628737638412) (lf 2040053) (lf 2040053))) (node (node (lf 47832447000599) (lf 810742499852582956) (lf 972874282441506864) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 12482723894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930391) (lf 1080987063388242016) (lf 136904298930391) (lf 136904298930391)) (node (lf 140203773386943) (lf 6936651389728249266190) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1297089471455625232) (lf 963872583764852794) (lf 108857825820742) (lf 1297089471455625232)) (node (lf 12685058221) (lf 139654620758136) (lf 12685058221) (lf 12685058221)) (node (lf 811043) (lf 15234924564) (lf 811043) (lf 811043)) (node (lf 3522861) (lf 6789095454835348815892) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3539303) (lf 96767358402586) (lf 188423)) (node (lf 59926672416781) (lf 963864884028997660) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 8855446057362144362542) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 15235252284) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105863934074886) (lf 8926298140) (lf 122056797306916) (lf 9961593105863934074886)) (node (lf 97318524526761) (lf 131948912361500) (lf 97318524526761) (lf 97318524526761)) (node (lf 1522263958621798418) (lf 131948912361526) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 17114800375) (lf 6789140486433576091660) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 95666571755566) (lf 972878680488017976) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 12483084346) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14899822746) (lf 1144050653250650212) (lf 14899822746) (lf 14899822746)) (node (lf 3260681) (lf 6936723447322287325198) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 963883579015348302) (lf 122060286967896) (lf 55528894341157)) (node (lf 12819341497) (lf 8855247897879028072492) (lf 12819341497) (lf 12819341497)) (node (lf 66528037642343) (lf 1022420479841370138) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 7010510426915794632724) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646727) (lf 3252619) (lf 792721500716531744) (lf 1646727)) (node (lf 130304812916909) (lf 1080959575597105180) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 9372080992216517935150) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 127558583386192) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 1105974) (lf 846767994779959334) (lf 3288604689)) (node (lf 3691421747) (lf 123156845821996) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 8855446063959214129210) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 96766418878476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 32437539397651) (lf 837768495663366196) (lf 891816086486958140) (lf 32437539397651)) (node (lf 94905178124558541550665754) (lf 13825245262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 1022425976460066828) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178773) (lf 7969822180245194080270) (lf 3178773) (lf 3178773))) (node (node (lf 92370185240710) (lf 1144031962022789206) (lf 92370185240710) (lf 92370185240710)) (node (lf 1597507) (lf 9298077842039919706156) (lf 1597507) (lf 1597507)) (node (lf 136355079848104) (lf 1044959918857977888) (lf 136355079848104) (lf 136355079848104)) (node (lf 3195205) (lf 107762072190996) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 6936804516513626652694) (lf 548883)) (node (lf 15637749925) (lf 139646903238758) (lf 15637749925) (lf 15637749925)) (node (lf 47834057990211) (lf 810743597149618222) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958059) (lf 1022435873809694758) (lf 1958059) (lf 1958059))) (node (node (lf 10403029131) (lf 3506559) (lf 118757993938976) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1080966172666970140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 9298167918430513791028) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023651) (lf 7969633027961332547596) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 16107233392) (lf 7010609521500759752752) (lf 12013756563)) (node (lf 103915996995733) (lf 12080037940) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568553853078) (lf 9298239989218691383372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980541628) (lf 999876089399181324) (lf 16980541628) (lf 16980541628))) (node (node (lf 51131384602653) (lf 8926298166) (lf 127556100358206) (lf 51131384602653)) (node (lf 68723570860061) (lf 16107044964) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600452128) (lf 15234875406) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195173) (lf 78071500242958) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 82469546754070) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 819228) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 8265060175009817395246) (lf 5436416069) (lf 5436416069)) (node (lf 16980517101) (lf 124806918537272) (lf 16980517101) (lf 16980517101))) (node (node (lf 112709673787531) (lf 98964972404764) (lf 8560118002699601379364) (lf 112709673787531)) (node (lf 8781505959783715651726) (lf 1135020364117164060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412305) (lf 1008908577555300406) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007221) (lf 82472767504396) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546404981246148614) (lf 927836090164428844) (lf 11811913776) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 15033172022) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711950553) (lf 1135030259722010720) (lf 16711950553) (lf 16711950553)) (node (lf 140203706269886) (lf 6125012664882062114830) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 123156108083344) (lf 1135009369605242938) (lf 118760544075846) (lf 123156108083344)) (node (lf 1135011022429913260) (lf 6862972516317008347180) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 1022420479572934678) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 84672327663636) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3457387) (lf 846761398515499034) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 1080958476085461020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893214411) (lf 95664357539886) (lf 13893214411) (lf 13893214411)) (node (lf 8523735087) (lf 15235268670) (lf 8523735087) (lf 8523735087))) (node (node (lf 927820697673220230) (lf 136348368306204) (lf 792724799251415078) (lf 927820697673220230)) (node (lf 11879702697) (lf 1117024657037197340) (lf 11879702697) (lf 11879702697)) (node (lf 16443285653) (lf 1135043453861691446) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 738667310877016076) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1008901983103090734) (lf 12348784696) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 139650460008506) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718491165) (lf 1135043453861691494) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178765) (lf 8191102044336818536462) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499043) (lf 113258623975502) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819308705) (lf 1135001672419295276) (lf 12819308705) (lf 12819308705)) (node (lf 66528037642341) (lf 1022435873004388378) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 96766955749396) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646725) (lf 3449251) (lf 7305739403486046912544) (lf 1646725)) (node (lf 130303739076749) (lf 918833285130780700) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 7600896326860307644468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1085498367919587504) (lf 15235481688) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805715087) (lf 13691314252) (lf 855775194840023078) (lf 10805715087)) (node (lf 12148170915) (lf 136350985551916) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 1144016568390025274) (lf 47834326425623) (lf 47834326425623)) (node (lf 9187586568371679461560) (lf 828739302619283468) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102264984453258) (lf 98964972798004) (lf 972880879779774524) (lf 102264984453258)) (node (lf 105016045559963) (lf 138552290541646) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587343) (lf 1044959917515800588) (lf 17114587343) (lf 17114587343)) (node (lf 3293461) (lf 846754800640425998) (lf 3293461) (lf 3293461))) (node (node (lf 2751782949) (lf 123154362843232) (lf 2751782949) (lf 2751782949)) (node (lf 5570617411) (lf 8855446056262632734764) (lf 5570617411) (lf 5570617411)) (node (lf 893027) (lf 1022418281489170468) (lf 893027) (lf 893027)) (node (lf 3342661) (lf 1044916484390486036) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 7010609507207108591638) (lf 1335429)) (node (lf 8560118009301034123428) (lf 1135043454465704056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 1008901980485500974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071986468854513834) (lf 1022418282294476848) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 11476787339) (lf 9060515845) (lf 127554087092256) (lf 11476787339)) (node (lf 97318524510351) (lf 927853678659469340) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439662223) (lf 1116991671688265780) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007157) (lf 6493920523659648335884) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 16912523388) (lf 103365904662576) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438467608) (lf 9298167932724164952142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 69826438225983) (lf 6124985643284297842702) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51131384569869) (lf 136348368306230) (lf 972885277557784644) (lf 51131384569869)) (node (lf 68723570745373) (lf 16107044966) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709958062240) (lf 1022407285298987028) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162407) (lf 9530212366) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3391845) (lf 122055857782806) (lf 303109)) (node (lf 12550758563) (lf 16912449564) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 7896134300734210031662) (lf 7047094345) (lf 7047094345)) (node (lf 16980484269) (lf 1022424880169648188) (lf 16980484269) (lf 16980484269))) (node (node (lf 918813498284261508) (lf 102263507337244) (lf 103365099356196) (lf 918813498284261508)) (node (lf 62125695688749) (lf 123152148201500) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 113256409186358) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 693631314603229196) (lf 8121147479) (lf 8121147479))) (node (node (lf 117657878806662) (lf 1080958477495304236) (lf 7231970454783723536440) (lf 117657878806662)) (node (lf 93696104730989123407855638) (lf 16643981366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930377) (lf 9372081019704308629600) (lf 136904298930377) (lf 136904298930377)) (node (lf 3416479) (lf 6789122473134578204686) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1008918475643289676) (lf 127556637229126) (lf 11208532131)) (node (lf 69823216705583) (lf 9150368781461153497132) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 82470016614422) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 720657310414012436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335889) (lf 3441009) (lf 10335420442) (lf 335889)) (node (lf 103915728511147) (lf 95661135872028) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 1144009971320258606) (lf 13893198019) (lf 13893198019)) (node (lf 16175194287) (lf 124807858061382) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 139646903238684) (lf 96768163708966) (lf 1187857)) (node (lf 11879686313) (lf 1144052852273938460) (lf 11879686313) (lf 11879686313)) (node (lf 134154915709076) (lf 8265060181606887161914) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543863466164280) (lf 7305658327697637818380) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780629) (lf 1080959575597105157) (lf 7305766440476973973564) (lf 10805780629)) (node (lf 136901614280873) (lf 13691027532) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825498701911) (lf 1022395190134030348) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 7305703364793423233038) (lf 3293453) (lf 3293453))) (node (node (lf 810740302977712260) (lf 1117005966212005966) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12685025441) (lf 8264979109117012951084) (lf 12685025441) (lf 12685025441)) (node (lf 66528037642313) (lf 1022407286104293408) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 101165002326036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384601) (lf 3375485) (lf 8560136014899087638560) (lf 1384601)) (node (lf 8707655931444491223180) (lf 1080962874132037660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 9371783757939645825076) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739632) (lf 1044959923018727518) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 11879587985) (lf 14362001415) (lf 91265639776294) (lf 11879587985)) (node (lf 837768498751226002) (lf 11677384750) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881943) (lf 9372062984415078187066) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 846753701934104588) (lf 1040507) (lf 1040507))) (node (node (lf 51129505521691) (lf 1116991672560844852) (lf 122058407919676) (lf 51129505521691)) (node (lf 105015911211163) (lf 14362132566) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690051161) (lf 1022399588314824718) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227927) (lf 103363622961166) (lf 3227927) (lf 3227927))) (node (node (lf 3288670245) (lf 8926314596) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 1144008871808630828) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 1022425978070679588) (lf 909387) (lf 909387)) (node (lf 3342663) (lf 6789122477532624715798) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p38421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e033879703a14d9e420887711094d960ad8084a67f4d0499f86f4a6c720743bdc87b0ef515062a08084a67f059499f48679106219c3475361892213bc4e7534b83524d2c3bf535f903e1dc643e8770a6bb1ef4166535b87222f7a9accbd307222f9a9abc4390a454d563c781b0a6a71f0c419876aa6a3041409a526f8fae1efa3acd26f0eb11f3e43b87ce90d321dc434868e904321bc410534f8f164d3643d8762a69721bc3c7534990961f8a9a3c3bb19b54d1643e8758a6870cdc93a534182ce4cfe07f8084984b0ef41df8c24a67b0e541c8892e93e727cc4fa8084a677019c0e987978f2e1d2a3e6d1f10f994ce6291874f80ce1d3c411533780ce1324998d3310e994cd621e81530b22148c264933390424cc64378812941b0f6c33b479990de1e62505ca0b141a0212997c3db0de54cb60b48084a6570ba41738084a653197c15b532787f21362992c663255d4bd638083bd1071215697a87328c13192c259860910aa1262406c83b10194c8e3f687e4a6430b44159531f85a20ada98ec7d11097218c42552818ad6151a93fc60925021f8a446c701077a49fa391c88d0fba1a2637f87230d120db298dd21f10fd4c6694d861ea62f106c73252838b564a0a98ac6c30c9e1c82989c0f901ad4c4630c854ca61f106c2df530d8d2a0bec26c840b006d4c2e31b8714a613154c31a80ad24314c1e3598716a60b112c04252a9a5fe0e1c2a682fb25511e1643d8784a6071e44980c74f00cd4bfe30e854ca5fb1e3c3ebc86f0fad215642a8883100d209641287db90661f6a97dc5250a254be61e587368e8f1d1c3d352f78c7219d297ac69907014bce3248720a5e305941b352ef8cbe19ea42bc8570c114bb632d8730a5d7151c974c60f0e314b9e31d92e588c24ae2971c65f05654b863698730a5bf106c8de52a385f60bf4951854ea5bb10f493a488188b6151a39fc73f11014b6e2598672a5b31d1c43f870aa5af08ec1e28384a5ab08ec30f52d38d2a1372968c23b0796198c1c092cf8d321ce2966c51909b94b2e0ba84670a9d1c9e37f8726a59309040ba8386a58f01f404081b6a58b195439352c38cb61cda92cc65d24b120e636387248e871d0c41c52c1822604fa95fc6490d8e1c8295ec6b309b94ac631992b10e414aee32b86ff0d8e0f0439152b98cba187a95bc46308be00da95ac6ff0e121d04959c6ff0d86193c39145c38b56170a958c7410e1d4abe1e58732a55b16cc0f648538e8e214c30452ab8e222016304887f111e214a3d6c80510761eb2954c2fd254f119c95152a5814a05cc951c465006d116622e8459006d4a861d6863f04f94a7e2e385c0a53b4a24449529b8b6216cc01b52998d8a158c390480390c6200a94bc63d0e314a5631484b308a202b423c52938cde4a46440888310b94a168ec885a8f6318a4942866f0f62223c42d528f8c824962946c6490fbf1bfc39147b9838e07ca3d9c2bf0ce51d0693b888c892b16ac3ef87e30e7e1d043d9884710ae0a6c2e184950c111d163a287b8a5171ed4944c87710914a1e1148296a50b088c15f8296a3bf477c30452838836170a940c86310ad49fe179836ca4fb08a41798374a4f7057409c47218dfe1c8293cc6b30e2549de447887e8f6f218c3db527586aa019c3ec874f90b21d3a939c3f908490a9602c82a503d90cbe023820b037e077a192c3250d2a0cba05ec04304da02f2938c77124df21f43c6526d81d2069a935c1110d3949a617a8380a4cf197c06180bd0c72026c11e861ea4cb1a64287526389fa1a72930c04502c2021292fc447248949760df81dc87f7016c1fd84570845496e106820b04f9422e8458431085e4232845d08f086e422a24dc49b23ae109c1fc8480a3af110c240449b8936475a92cc2350c3d000600980010805491602c9244a4af043c0955255840a0d3a929c17706fe49462a2861ea49f043c0b0812aa49b48c405f924b84621904924c45b0c3d491e03e807b00d249160f78035084d490e283869ca483016c2238084a47f427c3359094a47b010c91c523b84e648c291cc10f063a04aa91bd231017e48d6320827ca4670ddc0bb5231808602f2917c3d707c244923cbc87d0f2d48b61058059037e07ba150c2a12457016410681f0a4531b3c913c66307921cca912c36306ca02122fbc5f70e2221fc3a387dd10ca0db4302868e8bef17dc2fd868f06da21a443b87e0a44714dc2d052218ad247e290fc88f0fb9487637f82f30d8e0dd48f98722a43720d42c952198962485e2288478a42b18fc90452138c3a153a908c0ad1e05483e11a83a5070947b631a91eca41b18fc1d98280a3d316a4355862f23d1482e31f86b324130ecc38a520785ea0cb2902c77f10de1d9a901c35d065120d68ec8834a4031ab438b51ff8c7e1c528fec1d9010947ee2b991f988c2151a8fbc57323c547d622d854ca3df1aa4319839b0e150dc637f91ef0e8e21fc1b887df0e7e224439287270d0217d4385437186de1a141b851f3912247c644187dea3df1bfc3ee888d06de1a2439251ed815a09628f5c2f106d947a60e785baa3cf12c42c9437186e217ec38551e58ec621ec40751e388c2153a8f0c6ff0cae088c39186091122477e4418854a3bb1a84318870aa3b70bcc1b951d9911e223238dc6b30e35475e1fd842a8bd71574228841b093117a62f480830bd5) (ReplayFast.packedGroup 6 0x501e31585b6a80b1544a01c6310e11500636992268bd712c42f553ff8c7a1c529fec66125c14fee31e8712a7f313ec2a153f78e86164a9f1d1f110c94aae37e8229072e4aaa9efc1a507d54f5610d85eca76f0b8c16f8084a73b044c09c53958e961f0c166536b8c62154495a53518c561c4299ac51b0db94c3e1148374a61b086c2f852b18d9e49f63308730a4cf03e406d524d844620b2252c615094948e61fc8426a3bf477c42352378cc215dc39852338e761cf23e2c6ab0f89487617e930c892b196424a51eb80a64f8a304c4510c11476e37e92b08bef1bf42fb488f80aa4f7a3d8c2bf0f61220e021926690fb010c926487b808648da43bc0f1266921d6364930e8937016c24d486f877a48722f5c6510bd521b62d593d490d706449db48658e0247aa431c04f26a121862d5936a90b318ec9ce48578c764e52422c3bb24f920e637f88389083058491c483f812e48ca2dbc5a90b6d047e01e811e8b7f16ac2df41d3807e074a0e8c03f03a1101602084048807010420144078082101a059c03b016502d601d80b4815f00ec05740b1807602c209bc04f026d04d602781348267013c0994123807a048a064c04d0191033602680cc819f013406741eb80a207aa0f4c05103d1049601e8124881301042044121807a048241dc70123b5107e029841e883b014c20e47258dfe1c922e0c5ab0b8120ce441883e8ea7223c3a94815911e21123f9c8590fe51e8e42c87a28f3721643cd475d90b21d723e0c8590f811da642c87688ff7216440a47f190b21fea3f6c86f0fe11e8643787a08eff21bc3bf477390de1dca3e9c7ed0fa51f2e3f687ca8f5f1fb43d740939076024a3c4c83b0f1120b643188569057218c430482790ee21d23e3c8770f8d1fae43b884088ab1fac22a481b8fd620aa3fbc7eb0fed20663f58826902f1fac40b47ff8fd61ffa3e1c8330f851e9641987a48f3b20cc3ce475190fa1d4200cc87d00311fbe43e87ee899f21ec267473b90f61cea400c87b10591fa643d87e88f3f21ec3cf468f90da1a3a3aac86b0d1d1d4e432868e899f206426747519036133a22ac80108a9024e3aa809280cf1d4c033474b8ea2019a3a4c74b00cd1cf63a4806680331cf400c53f5839616ea3f2c7e50fda2264394529f8c8e16ac94f52c58dfe4b121b6c70106d90dd6380837486df1c041b743738e020dca384c6fd0e111c4637e87108e1f1bf438751dd8dfa4772394c6ff0e5116e62d485b88b7716a42dd53d180aa4f4293dc05724f54c4e02a9312a7e718e49c253f18aee47e297cc66325f11ee602c87b8854b083415240bd81fa02f2939c05b24e54a8611a92a0a583015c96052998caa4a6292ec20b24b9493e022924ea4bf084492f5257808a495a91ec16124794fbe04b923a83db01640f641ef80b207ba0f9c05903e5109e02d84268857016c215442580b61092211c05b084510a602d842883e301640f841dd808e0772060c043018102fe02180be839316cc0e443fd8b620ff2095c0450255036602a80d881bb015406e413b80ae04ea09fc057027d04f602b813c81b7015406d40d580aa035206bc05501ad030e02180c28273015c09c41db808e076a0f1c04703c5077e02381de83c3011c0f0440f8092103a8f7c6fd23dd4ebe02393aea6fb18ec9be52ad80b24ab29f6c24b048e3b629f5c5370b4d4fa6230861e8e771cec00c53e381e64f8a9f3c6cf27cb1abc37953e388624da29f0d15b066e41029efc0d5013e028430f53dda20e19ac88053dba27644d436d9114a7b3186c34e53d7a10245d42c89178a7ab193c2e053d38d261a5c37853d18142035a9e7c05500b20ad29e6cb770ac62e129e5c62f039e09529e4c05b0a214f1e2d485ab1a894f16357853d0de94f0e7c3828f21f54f06827817b1ddd4efe7ef817920a54ef636886af277714a437a53b98cae193c63246fb8da2144a37cc6f90d221bea2a0c53f0a814ede0bc818d1d7d4ed60ae815b0de94ece32e845709514ec6357869ca75f01b401381dea75b14fc2d353ab8d5e14ec37853a986ba0c92977c2db25dd4b6637e92d8a74f476441e53a5926224ac1dd8932a74316ac9d053a3808a012427053a18ca61b2c9d0538f877e4e3a9d0c1e70b814e7e021804707164e7499e896f073624ca9cec2e505094e3e32b87238dfa1c8a3eec04500924e3a3a3c7470fb94a2e9458296a737011402493998d5e13823e2c5a9107a1f142dc830b0b8a0d0c37953978d4e18ac385c6fd0e154e56172823504fd4e4e3679372a1431b3c9925005a15e401419b90a08f931f243d5c8630f554e4685f8fe9060e45129c7c53709b54e36021804909114e2e02280470d62481a9c4c65d09551c3637e870ca3d708a48f5425f84be187a9c3c2bd052d4e1632e867aa4ef073c85647238e1649dc3915165a70a4592405c86310154e162da915ca5b34b643ee538385fe1a729c0c70104520eec1b6537f8616210e42188630f914df6021804705aa08c413f537b8c2e19ea9bcc7b70fc54dde0e78df8a6eb07dc70d53738cb61cca752c0450086012475585b51d49212632f82db0ced2026424887710114dc6294850e8ec7218c42140cb809a21ec3b180caa6df0134065536d8f2206ba9b5c64f0b7d131e26381af102a21643c8474d90de1d340334793902e06a43f58792a6d3131c998d33100cd)) (q (ReplayFast.packedGroup 6 0x568c8fe8a62ab3b189432485550aa25674ad095a394c20e5452155a194c656841c88a60ab4329848fec64923ea05b41c5853b0a7a47f4110886f14bd47f632088b3116229749db828104fa02ec8fe559d8e161a0434287df112247c4ace8a60ab3f47d45dc559d86de05b48fa8a62ab374a143365599909e1f4c1a055978bce4e6c04255958dd21b8c34e559383121d920e8c30703a1564609d958f822a1a72ac6c09501ea48c405f953f01aa55a622b86652ad1562e3ff876cab1305dca5d80d4aa9f0574aa75587820a048a244c60b0c2a1212241c4890c1e120a3c9c0f10f26130aac2c2fb047e0e1aac1c0f11026130c245953eab03056c1078366aaff1e7c0f4828701a955f6074803b009e04143a487712af706340905579820e05e409044ab889618e420744a5894a12aa163c74b0f860b1a949c051007e06ec94981eb0f3e1e5439e85d903a555de20187f70ec155d62f8957380fe150aab8c0790a850056099801503d155be2238428aadb1a4426e556b8c16185424355698c825382ab3c1670a854cee33591d4a52700fc2e885c7267510162e38404a4671bbc2f840cb811a032a14cc11324f508ae3129292844f10fc33582970532089c11580e724655596307861d04f9558e1ac83e2aac3080401f804f028e4c02aafc4d10d39557615d82ea8eab212c3aa555b822e1a72aacc1050241555e090950910c555560e181deaaa70c640954323842e00c4935832303bd1d7e10581ec80c3018c030806503a21e743bb875f2aa3047c00780aeaa9f140c09d554d8f3a1d7aaa5d49b0241552608381810241551e04b80be8ecb02249b780b1268a1d92aa2c11f2a1204d2066c0890199550e5848b050ac22c52aa0c1710f0a1d5aa9fc09501ea035a344d1d9243e1a22a9ec6870d1a54ee3ef9539a3e60db2a9bc21303bd4a4e9498708aa6b0514a9681090ece1dfc09a530580924c1200bd30100ce1e043ff8137002e1072a99c8270dbd54c69b385b6aa5f0394071906eaa5b02349b74f3d81e2039c79e4fc7807a010401f8fc6aa5710f47374e179cba385c2de8e74aa531af435086df10f221cc425873f0b7e17d438548618d864acc94e8860aa4f110c91c5525904e224aa91c1bb03a1548613481dcaa3f1a9c95a551d8092010c242551b8e4e546641a8596aa2f0e7c319870eaa2b08d41c255138e821c3aa88c2fd070d543e07d80c2aa1b056409e550b81ee036aa84c7710ef9541e07a80c2aa0b195c39455038f8e0c32a80c2ef298534262588d08a9ff080c98054fd8d421c32a7dc383070a1a6430b8732a9371d743ba43cb8796526a674c1130275338e67484b119c553e630b8388a9ef1aeca6c54f58d6e1a72a79c1cb0b7153c60e786ab0b7153be1c88864a9db0e94a4054a1878e0e9ca4f94a10e2953ae35e8868a9d303fc0db54e78d6a0ec438a54e58bf61c42a71c231056d5386118861ea9bf073c1854bfd8c5618cc5fe54638d9e518aa6ecc870962323a9ecc2f527b249a2a6dc3790d394ade95b861e8faf1efc3eb8356a9b31c243a08724a93b1cd439b8699293953163548633298950d69de8529287a50d2a6bc6cf0e69521e3319486a9ab0f1c1d187370c2e49a2a5dc3c52975534e36886b0a8a31aa4a2854d185de1aa4a6154cf8d9e1ac6358835d0de9533630b946ea997055c09c54c9a53a4e82a63c6cb03ce4e8498ed31d067953161cd8710a98716ac3658868a9830bd41c1543d80ee50f2926c659249952fe1208384a97b133c39e54bb847651baa5cc39d0d521c32a5bc13f258204541c154b58ea621fa981d303034d52ce1fc84dea9631a84a0254af8d62480aa56c61d050152ae179836ea953057409e54a7a94e32b41c78cf8a94f0e741cb8c7aa94b083c0f854a380f601fc0db54a18c16184442a549f8d221a54399949d8c2e0e02a4dc66304762152a4cc165292f06dc03d8366a63305d40b9837f2631525603e840ea927110c2075491881e136aa47c40b09b149be93782cca91b0bd4194548b84ea187aa44c1590271521e1e48738a90b0f1ca3b54838cca187a2cac8350b2948768fa81752439520611a8380a8ff0bd434e547d91221cfc384547b8c561a9c3845479813e0372a3bc23528dd51d604c9230a8e7075c13e547191121e240d0546f874649a2a36c5470c1e49e2a35c3c5285151a61ae86f2a8cf1c242fa8720a8cb171437854638a6e1bc2a30c7410e15517e1fc8422a7ef1544a0284b127ee2222a2ec70b26360dbaa2dc40f09b1516684a909109223d0aa2bc21103d9515693583150255514e20884a2a8a30e74388544f88061fdc033544d8d4616daa25c87528931b74a23c81510e1511620684d8a87b1b442988083010201f435793ab2482112ca1e544386860c9aa20c09d01a950fe357853b0de950f626f8515021a04e2a1dc73f10e54aae22892aaa873044ca1bc15b027150d636886fb02b604e42878033084950ce10e85eca8631a8c2e486dea85f08742f84239856e0ae411c81eea85b1f0c3a5542b82c204aaa14c23b0701509e17f802d02ed509604e80dca84749ac0955421a13e425c36d907aa83f1d2c3e182caa83b40b4277918ea83701fc29985ed0df1506604e80d6a82f044c0bb541588ae128aa09c66328231b3c398540f8a6e1be2a06c2d905ae0212a05c66325c150261e486630e6d) (q (ReplayFast.packedGroup 6 0x184415b4a07860e26060958f268a1b01447ad80531f2a365cb0781ef0062071c2869609248a04ea286c0531f2a01447ad960f03de00c4aa78f9b245a3d2428686af2b023dcc4c08fa3088e17ba4c0c6af140e1b6c7c7898109ae0c1c793560f80a23d6c9168f4900a63e54041807f2c223e6c281960eac2301447ad820f1ee608447d1807f0a1a146436d86f913020c1c793960b821a04aa286c0531f2a365cb0586b70a1a563c09c80511eb6365c0298f950d6e582cb0481c700fe07bab05c0511eb6014c7ca92452c16014cb078f94ac17020c04086b72c15281e36d85b5140d583e09d8033084d583623084a8ac1701447ad80531f2a365c0f78031038e04ecb04c50d0d394916040807f2489581e10781eeac0b04340ab813aac0706fc0ed56018d664fea76dc0fd24613abe76d83391d5d57fe17d823f070130d625c84b5186957eeafd91f4abfb190414155fb80420bd434a921d08161384afcc16324ad2ef63518bbcab831b3cae055f781fa1212afac6392be703ec24355f181ee5102af7c3c7258557b633e83e10df157ae36387dea3fb47f4438547f8d6e51faa69c52929a557a601881deabcf0e9caf154438c561724a2147878ed21e1aaf2c65b2b81578e31b871aabc35184390467fa65619f633f860b0cf9577e32a8a6490eb16ac43a55dd8c6e49e2aedc7092bb350ec36e475385de1b343a955d78da61cd2aeac5bf0dba104428c850ea527080c949544b8c9616ac2e7944aaba7056c09e55d1902a21faae7c887105619b2ae6c3c729ad4a8e2a7846725454d563a69354ab97183c2a355c98bae1b72ae3c3030b71571604b8384ab871984ae0c3c70e6556fe44988270db956f699188990fbd56ee2b38548ab73299c2dc55b78ace2202adac3b928dd56ce53386dcab631b74a2385beab5f1f7c300836cab5b1b7cad5c82710bd56a632d92e0ab4f05b42a655a590a61e9aad1d5250fbd1cc62b58730a7eb112c207520388364a642b1889510161262628c6cf246d303e1d88716977f19243138bbb897219b25dcc22506d92ece1128a4292b7192435d85d72b361f7a4abc27d05060b8c05f495588ca103a4a4c95b0c4a2c2c9cb86a707160e7c1ce83970e12155c58086690e3a568c4a482f524061adc17a92c902e62ecc4aa89571776314461b835d2536116c32083272762151c0eb86d1006e126c20583fc97671adc17a866917662ee45df835d0a6e0c9c37c9445042e17b25d9cb03046a49a41dc82f50d4e189432488810ab61c9c44a876316221adc29b84d907fe16ec0e593f4929330544a489471766303c91092a9046a116c320817302ea4a6c333861eab471a9c31286490bae2bf435d82f50d6e510c3ef87210772156c934959f8c3a151aa21c89511261d8c41385b90dbe072ca21559d8d320c9aa99cc39112953ce2b3850ea7eb0d74193495b8c4a256c51385550e121a843538c5a985b20cc42e4c29aa66224a609c5d70b72299c36f4bbd8bae16da533c83310e529863b194f292b7256ca0286a7161529763c781a692b718944ad838b1779256e4ad8a670c4a304c52e855514be1c243538c2c94bb1abc45988b114c229aca2291f5272e136426e95a30722102c087864114ba0d7409493b7182e02ec05c8085006e075417b8326982f0a1414081d7046e00da609cc2914c6297e2aa83970e1d256e312895b14be1c2435386a9182d297e312895b18261abc53385550e0a298c52e91ef116622c45218a6b08b6487426c854729da0ffc2ad83b914be20e444a8a6d0ec64e2e2e385b6987320ac3374c138e1e1c2c2aa86a914b9256e312895b177b1c3c9cb855514d5256e53386250716289c2aa839f0e121a9c9c582f50d5e0d7419483270252304c61c82f524060dfc5de864103b2256ca228085276e02ec1405203870e08d4acf4c13a9da2ef2533ca670c4a304c90186a7185a0ef49fa870f0aaa297a9fac6a7185a0e5c51352038c4a1c242aa8a26a3fb47643904c3f8d520e443854c138a7a1abc53383b90a52146431291fd187e304c9018551280a1c3c353838b144e49a41cf82351779480e901870f0aaa298a901c3b90716289c934839f046a2ee2609c6491826303c362855f2b3a20d43904c3f94ce0ee4357853d23fa14a428c86250c92289c2aa870f0e120e2c34086a7187e1c8444b87430b2612d457e95a724054f869428720a3fb189418086a923de1c24a02855514c64f848fa84e102ea05cc024840b1166290c01b82fb29d9299e29485190c9230fc39388970e865674ad2855514c656942aa8a67272e29aa533d5a50aaa19242948c3f0e4e22543b191fd0a7614f4357862507161c14533830123de4f84270804907fe22cc5218a6b276e08d432085bb039609f29f0d25723e9299ead28705071615543248529187e1c9c44a884b0ec647f429e86af0c4a29ac52e938b05ea4fd409388b314ce1b14964929b02761a74aca8a6d0dce4a7c2e393e114bd4fd6270920707fe4fd2ad2c5190a5230fc3248727112e1d0cace91fd0c4a1c3c38485930d4e1aa425a8c392b4a569e2698c4308ae29ac240839f0c822ef2ad2c38b2406305aad0c5bd23a5567625c85510b25480e35782f5240547f629486252b3a1c3c38486810d4e1aa432487df112e1d0c28c8c3f0b2612e48fe8397185930fe2ad855f0ac247e461f51fd94c2) (ReplayFast.packedGroup 6 0x5da610981daaecf10f4079873c90a31fbc4285765889617babb1c4d70d395d8604a953f0cca035200bc6db06a9001602984ef002e00140018781026d5d7e02781490e995d7632e86792eb7183c25457598cca129a0a7c107029e0614090575782aa1d32baac63b0cf15d4e02087ed0e9a00360068402aea303f4b89574f81f25102ba6c6170c3a12b2ba5c30702495d26305861704f95d1e05280a30c3d02de05b8036ae8b0bdc01b5743806a07723afc1bf0ebd5d0632e84570c72187aa49d56d09b6524c28a573f8a9e5cf60b980368f9b0bcc1a087cd06d95cee3699372ae7318e422b93b32e6f0a7c07c888eae6b114423a5733a52219cab98d45105de52d2b97c4db09b21adc92b56f5aa5a0424b7a5571a69a1dec9b7800f02650ae603e957085630ae430b82b0ae5b16ac3238852ae5722643935729912247c4a5557278cc60f2411d82b707be2152b85d70b09015c961ca8a92ae474a6c35783f90d3a0bec01b5721910e1d8c2dd571f82b24e729c5c62327155c7607b9418ae3715d42a3532985b64ca2b8cc02f00665c5e0bb854cae2b03ecb89c09724615c4631c821b260a1202b87c625187d5c3635095e090df08a4437570b8c8248c42414c9f820a327aaacc1432ab15c26921945eae0f142409d570588e2066cb81c08901c202c2b80c5810ac95bfe020843726011d663ac80b0adfb111404256fb811a5ac2b7cc49f2a7d5bde23484c2850b1e440d4427b84f6184414256f5a40a04cab79c1672d455bc60c096e6addf111c21356ed81f602fa938c11f24e2069ab75c0fb24615ba6076846f01615b9e04580b0ad23052cb4856e588da55322bcc6d30af21ce29a5c145269604d2b71c147041204cc1aa96938fb61e0a64fc1432d26327ab70c08901c24dbab6fc44508455b763c681b0ad230414b4856db88da100ab6cc78d035d5b5e04a80f5017d5b5610b9240ada7130c409880f0fda4d34201801326dd5b46086813aad9f24a44928084ad9b198439b56cb812e21eab64c01d004a021218fc01b00460212189c31f06261a72aa8d3452aa15b1e23980b0ad8b219c42385c2ad87003c05856c182561abc93556bf80a60fc4a2756bd8626077ab5dc21d0bdd5ae618d942aaaf3052cabc56b78636493ab5ac0990136187ab59c4ff2d4d002601e81b10f1a1e3c3b8874d00120482412c523104a0d5ab01c2950191082e1059602ad6312449b756af851e0322b3ec03d2cf95ab601e814f087a59f2b55ca9514fa0e4456656a9811211bc05956a782ba33a2b52c0f524615a8e02180fb0109553621783f1083a100c3f787f88e73198439c53fd8d421c2a154c57927f90a7e14f82a90c3d548e2778134816b02d4aa6952284b700d40f6425384a617ec12d56a18e965a7e3ed834ea9ff00fc0a4804f088253fa9afc14f02424d7c28f569d84020cd41a7569b885210ac03e802f01b15a6624f9418ad2f14a4b4ac6af09bd555e0a18105030a555ab49d509024100163f89301000a1072b48c1912d1f06a49388120ad1b110c24f945ead17023406452098c7e1a4c9045677acee064c0be8d64ad1313bc6e156878b725a164198846ac3f587c55e553581c654d2b07d6632c1d5a0e32484b3240537deb368df71c5e0c246d1568181c6363a646c5bd191959ae182814d023d4dd60a18c9f820a04ca64dcc9b193e173c64e4e05acd64dd4702567f8612548a92dc61b0b66496ab3ed3010eea0482b3dc0f52cf3025406a56779b9e05ec6b656759c5e064c6b55673808e010c1414cab8c361a6c2d98693050209f4b088caaace34c0436d87d906ad59be720817d1ba554de2d9953699570ca40ef4ca79956329ab36d66d1b4a0c0c6cf566d860a0c1c6fc566b840607f46f94dfd808200fc6fe479783761e5ab34d669031e05f46cd56699b4a05e46e7566781d203c46b856658e9a1d243ad95518ee25542552caa50b922a8ab31c02300d202fab30c31d2c25597e3498714a4b7496c0f74e1bab5619ba704ce091c5207e470d4e09840e07f47045633888a58cab2ec7810269596e41687e306e55966b1d8e82acaf19ac7135655832237024adc62312b54d8e09a93630a3d58ee56b963b2ca7173c2eb8ac69957171c65556519046148ab27d25700d65842b05c1572c1559369a680c88eb31d640d456138b66584ab25cabf0b922af2b24ce370db639cab23d6471a5a175c69a56478b92173c69756459b9a37241838d9aac87051409a564180a6013c6dc563f805604aab1ece831cee1b6c71d563b959e17245645639ac7216442c78e72ac7339a42c68e66ac6f16ccb1ac21703bd58ce2d884fb084d58c69a280aeac5f22dc45d8084ac5b22c44598084ac5739dc73885911be158a6170821d0ced5846022961095af2b2c56b85c715a1589e03387f7081158968f8836eac4701bc03685ec9ac335846ba818d1b5535860c881951ac15886b108ded1aea06340bd8dab2bf23762b10d6211ace05fc0c88d652bf23582b10c1950312066c6e395f91b39587e55f85c7158158764fb89f50b8e27ea6d6ce7b02fe36b2b0dc1ef056550b6a1682c4ac330cbc15956178bca19d2b0ac56316d9584e10a81de9b5b376c73d8191032a36b46bb9611821e583e04b929aac13020403f85ecab03192435d87de8a1b013c2868f348e9f1d3c28f452186aa209429052458c16)))) (q (q (ReplayFast.packedGroup 6 0x5f82c3cd1f306e961de3008374b0eb08440f8587383ce5feac38c5cf0b7d61be32a8720b0db1aec979586b85ca4fcac34c5e91d05619e04b96ecb0cb073ca788843061d618e17886bb2a770efc32b82292a756186ba38176b0bf0afca99585d8ff6130ac2dd21f1079616644891f11771615e32c845110a5615630b8280b0a718ec13f58518caa18ccb8657a5af465e942a3584f8b9221b2c26c63b0501612e32785c2a71f0e541128633271d61261df98249a5b175c696571b88b65c6abb9c3912ee552d617894b5187d611e311882cb08b18ccbc0565b8b56596ac21c0f701ad6106349925d064d32266878d1f096634ea641cc89190560feb8d8615302960f68bc91810db64512c1dc61d08ca119cb398036b0731854c174c89992a12cc644583781825eccc1ac09b0a9960ce369869cafeb1b4c2ba971b0a92186423397f4b063156ca6c582f8aea153ac16c047008a0cb2c15c2430c3d1ce62bb8738b053195ca30582783ce170a347c6ff0d1d609632b87deac2b58545bd58238c921894a3058218fc26082347c5fd0d1e21a49919821912656ba2fec6050bf9607e062829ab03b1924b865773aee6219296ac65f25a95e2e32f978aae735ce49f9581bae8e5fd2c0cc6d30aea1cd2c0bd09b1ff2063478c58158aea4b82c09c4570909538631f920929c160460348036b01f18e4c06c45b090d53ae2d594ea8f971f2c445580b8ee6204ac04d6b50181601e95386190d394a9e17b92a6b00b5d1434e44eb89d621a2c01c66509512ffe5ff85c71801600634a86990ded4aae318865925555ffe30e827eaffb07a43d18780afaf191cbeb57fb8c8e173c35e85c0aff31b4c28744bd897a03a433985ff08f11d6604580e902f61d62bfbc5cf0d7a1b7abf4c5ab2fd14e0e019803527055fd6aad8176afe721e44258874afe318bc2db57ef8b56194441657eb8c965faa9f4c66527d15fb631185d70cd95fae259866cafd31b244344e1b8c46175c70d9786af3f0bdcbcf57e78e9a560abcfc2332f3d5f96023804304f55f8e017803302ed492631386231a25412e31c92489fa702b431a82569dcb3f4c82581811dc93f967f28eff031a41f2bf0c63510595f7e0cc819b20f95f76bd09546afb708d417a83a9070d4b6e32592daafb3079ca2357d78b9e19ba951c23b0709484e90992a3070d5f566a485c91aa5355e2eb8d56afa72e8c5a081e7162511f623e847f0c3d304e3118c12afa35ad405f57cf92ae025c1414c2d985a19babe6c0fd01855f2e3058615090141361ff8bbca0870ffc2404fada09a3eb40c89042af93193433757c780ce205c26150439f5a06148214fad9f5a05fc7dc504da0e23f540bc904caf8b083c0f657c38c2a153a8d9c41b23655f062e38d5a902b205442d57bf85660ac43329418af7b173c6a357bb814a025c24357b986f21532989c2b326260aeabdbd26524f6145aa23c6bd0c8e173c2e094470dbd5ed690992a307115ece04b80c094c3175c35186232a66560415e889514c209f2bd8c2e52f5f18ec33d47d184520bcc0f3833d052e1edc3e857ada1860944781559d8d225672a39c23328e55eae11d9268aba7574c09e815706515ea622d863926315e9e31586a70b714a9e17c92a70a9d5e962338036af4711942a357a188b64a3abcfc1d703915e7631185d70ec620ac5de846d0cd95e6e32e856909515e6631d9797846a09f2bcac5d72f2730a4ac0528b83ce4a2cbbf565b8452194cb2d57918c6e4dcc3488714acb71c04b2d55338c92188cac085d72a655e3e3678732af1b17249d0576f90fe1804bb7578b846218ec30f5789888e108abc3c6ab0bae5df292cc63b08c24962ad2c2bf0446569412b55adab5a19ba533c62f0d56175cbbe8a6729e13b4605683991da1571606080992b895e162eb9784ad0f188c2e396872efd5e161e0977d2a4a5602bc1c39b04460afc8f793cb0f5f1ebc4455461a8c21f7a98ec6cb03ce4c74bbf5781987e4c6ca77577f8b8e4e825dcc2f1071a2ee2bbec3490d821b7ab62c5ab2d8900260a58008904b0554412452182aa1482acbc5e52b2d51f6312947caeeb1894bba400588660012b47c14b2d1d5c262219708ad7f10bcb5f40b583ee02d2655c60d1955496e306925aa8971b24a2546098c4e1822adec6c72b79005e0aa8016a69704249a5569d828a5a72b86c6bb2e195abe2c19690ab270234b57557d81c2564aabac1452af9532e08694caa4071954901553d889a55d22fec5fd2a79506e040941a8f6319343d8577785e65ddaaf5c6492bd55d2e0a6974aadf7039cb7d56b181ce5ac2a91c1492a455aa607396a8ae331194b8c567f83ee59fab07c0432c1d58a631d9628aaf7052cabd476581c21d920e8c20103a148ce10e9232a8631af4a18577b842e5d92bbcc44708495af610a96bcac9b08440f74bbd8c462ef243ac65110e9033607080ccaa43084ca90552f81ce54ba79ec0f31e792ff63128bfc90db1b0c43648638286218a422c7011089210602288408f770394165964d0f755d8607a9760ad4b0254b52450d809a1432a2fc44328bd49ce2219272a4bb011c92e55bd877a56f44465777844a0ef41b6547da8fa57aaba2c2f92e895dd6a3095eaaee74c8c445870caee31b3c976576fa43e0db2bb6c235074a0f1c42a576b8aea56a22fac5f50bf654ea996c2192659) (q (ReplayFast.packedGroup 6 0x61e4110822914d60b44140827d017607640e985190dba173c56344cdab02224c413895b0b16572206dd8df01b62e4406d88ae845f05249b1422d80a2013c1a041d38d6e136426e840d31a9036e06d81d30d1e1a841de9775072e1894ac088910e7e30fc2fe83692e3208b40b691f50a9a183c30e846714c2255c51486b703ae234455b8127307508b606d81d30d420ef4a3e9775072e1894ac088910e7e30fc8f888950ec6224c32498df0d820bcc380836906ea1814117822d10d2133435b98ed146d133645a88b90f3a156453b88292b6e29e426684cb0e751e76bce96aa8d1f1a841de9775072e63bc51241d381b6074c1de98df0d82560444a87631126209c35b98e11735074e1de9581112247c4c6f8a830f3a1a941de958111261f3c17986c106920cf419f88272f0e5df42f08acd1126209c37087c7071e54ec185868f061a074c27492cc8f3b637c59540db81b61e745e383971475395613e828103ae00dcc1d80970a992ade26e84e10a6a103a06dc79d01b622be5e3839714690b260df963481b72f1c1cb98ef01b662e451240db978e0e5cc7786a10bfa0ef438e86c105e60da455b82e50c7662d49c283432c520f348c98e55224a0fa438381b3036a036c7c380e52bbe225444998f10f9e209c457962d05920cf419f86e1085a1efc0fc975eabbf1f7cc4995de956f0ef438e8369148608a4c499879112a116c5258631079a3954c78479d8f3a2ada60dc5a90c5a63aa55bd8df17511e76c6f879d172263cc44a8893104e1d8cc6f85fd0dae2adc57c82e50c76306c22d97b1304219f261ed77b2e91306e31d98df0bfa1b046898c8f2c4a1a8c0e598790bf608a42dc988718792ade1b497190bfa1b042348ab70d6e306c172863b2fca323cb1281d730f2153411082812cc6551c04b803700fa043c650c40f09c1306ec6f8af8956f637c55b86a52efa171457c82e50cf92ade3b198df0bfa1b045e88ca10c76323c2d486a30c5a072cc7885b9310e306a3ced8df0d822adc56183930f392ade55b822531be0ef417998f3112247c4c468375155661ee0b691f4956f637cc798895112247c4c46922130f62adac79d8df077a1b043ef865524422ddac78c22931d6113cc3c58ef872a2f1ac76c82731c163ae3808657045220b2c74c6b50e2d639e35182f30692073c5dc838d31421f82c72c6a52ef9638e38082250c5220b2bcac3bd2b0222543b188930d820bcc38085a90d4654ccbca895b177a21a4079834d069612fc1f9944eb1c32ef4ae483ff0a321362ae4c6a32b91320625c8c80a58b158496258df8bfa4c1ac6ed78b0799636e22484e0b1b3087433e58d582520212c69c3ff09c1629e351862d0b7161ee32a987b0b522b32c10d7492ef61202b12c6152f612f3eb128bcf071e295ab12c38d072629fa647c2e5190b5d24bd847a5846209f20f5c4b103d517f664787a507162f1c2fe8c848f4b0e2c1de82f30d821e94c1088270f9e1f1ca9d83490d4a5df4186830b067e0cf437081fd0a36074c966c78310c5074e0dd81d29a3f146c2c941eb8aa607ac90c4c8f8bfa0e2c5e382252b7a193c5d147a58bfa0e2c36087a5178e323c64b838b075e2fe43cec2252b7a19543ce8d1e991f48841c585fd0f4a2f1c6478c84a42f08c432f82d5056532166428b2a991f0894ade864f0caa3492645c0ad0c6a485a642c3af15f12f3693984de978f1b04350888c8f4b1a94c6a479d88c261e20f5c17b0b2d074e3d2879d03d650c40e945fd877a0e2c2fe86c107660ec4966869f0d461a945e392212bba4fecc698c8f191632145e68649314d4b361c586c1077a0bccc1088270f8e58943598bc706920c34370811b25992f1e1d883b3077a1b04b0092790c1e18dcc3c8225179e2f2c5e68bc731af12e44ad562587161b041de82f3076215f491098d524f257743078c8f2c4a1532c6ac38b0d820ef4179868f3042209c3e787c706925df418686e1067e04140a1844109d24d8ac69c7130c6e3272b12c89102da5892c68c16d0a91479e2b091e6b19f197497b4c8fab021f7c32a8c8eb19b19542b18728911b0bcc1de85f50e162234c5658cb8ac628c2c64d8c107d9631e11882b4b18b183c30a8676b1870e3c60d58c180f601e41b358bf872628fac5ec63925dd09ae12e826b0c3d62ee1e683e8b17318ec97758b7815a0e4c78058b5879a0f923aac5ab0eaa4e82c59c6490caa2dca541c3bd311a2ee4541486f8cae21bac58c399315f088c15f8fd2b07360e4c0a58ad8bea5182446c87f0c02487c44647b18b9e079c3d854e18cca5382c55c65d2e7162a62bb91e2827f045409f58a5b14a0db2c53d87b1129629698d8710b14718fc38c57758c925dd2c50c7c70615547631c951ca63f198c98f589f8c4a1c22a23c349288d62768c9903d06724412c4dc07905d562661ad932b0cf5625e21083fcb12b05940db5503aa062212c49c3c1304962461a497d8b11f18fca735859b0b25602c46c3932eed61e61de82f30a8e15342ad816d30f21c92c45c2252b7958a610a97492c5162260f387e10f9e0cf2c43c5c5109162160188176835b173c3609289104e5fec19986de835706ac02e81acb107500c3a09298a9cb47c439f94e506d962062e79349908a4d249d0547d8c9251f2c3fd22d056561f62ba97f8ab67175cad98bbcb0f71c0411297e188a2) (ReplayFast.packedGroup 6 0x221c442884b104e613c1999430ab631724ad85903a3b24aeac80c3bf2a6563fe12c80eb04a963f60568f18898f054c07884c6b1f718bc92658f9878228aac7bcb4729762c12a79c69129e563d60878176b1e705440d892fd069d5e6e230979a97af0e4c5eb58f181b62a42c77c0db168163b63208480aa4b1aecc3695252b9130be5aa94bb16251c9e3a08726911b0e544464c2398460ef461758eb8bde19f28b2d1652175637e1d783e4b1af171c5d058d58c921c9ac66caf7290a2d4ac53c5c710e94aae2ab92aab143171c3d95271829649c2be7c6c711194c6632f904a86ff0dfc98c97cf03ae4a92c49c05300a24992c44c65b0e61621e3318732b0f71af431285cf2bb5574631297fb2ba21c22c3cc1472d4161de58982bf15f130a635d8c2930d9612e94287de9a9b173c2e38d4cb08314dcc18c6af0de9608633084a2a82f0274a0b581389465fb62228426afc3043c04e8176afbf0ffc26c57d585ca6132bced50f1d855e56a4d9558aefb157cb98c6c525e55c8e35d8720ae23171482647a18a52144a14ec20d038a0a740f6479783ee1e5a00ac77f0f420052b5ec08901915aae1369750ac5b04f409c86d12b1d58a63568712ac4b1124024805501f24cb22cfc5490b3e57ee0af9256abbf0bf41c455cb8eea048a7d6c0c101865eccbe6950f005601e40958facaa3b116ca8e55aba3be4e82ac9c0c12f6609041c35545805653c603c812aa97b146c9fb5483a98a0e6c0e798a11109518e11d9482a8875e9c9b3947aa7731f0c162538187fe046c270537f8c7219ea9b1c1052cf94bd634d9840a5b70634bef40178412005a966c0e52b254ade01495faa4ff1b14c6652658d86612a924c639302548ce3129248a09b18bca784d49889a48ca692c6af28c5344e31b94e698d3070cb5e42278c9a089a62ec6a92e6130fe02d97228f4b0b443d24c1b80f617ca607c62f29e2073c9bf4bc78c7219da5ddc76320992ece2e48d4a95a70bccc448596958f15ac55587130a8e1a4430a8730955715acae54aa3845249fc2cb4a8387920b6c1f24a7d8c2a151a53cc7350e6e1a44305871494ef08a45d94a6f8c7219d4b88867a94db15ac4404a6b871a302a52ac1c503e5294e32d97b0897b03bc25e4a45ad6a0b9476d46b58d6a303a4e4c3bb161d256e258973491b720ac3f348b98c4622d62eb95c92b561f9a457c39728b9225e98d85968fcf192c25a866c8f67191c336479d8da61a7428b926502ba1a3eac781388bfb2e8c2e78ba88b2f0bcc9c0451d820a5512267c22906d9133631392da88a7192c25a97ec87f30fe420744018cba129a1d0c4b50f650dd625c86270ce5036ec6f84cd077a1e74c6f889123e2036c2668af9311a28fa116c6490cd907ae074930282df189c5f7410b8caa5f8206dc68f099a637c1de86c101b64ee43ef40db82161a8c36080db08b6190444a87630d1e1334c6f85fd077a47d40b6987910de08842fd8a6118d20b9413e81cb0b721724632410b81b61a3c26698df18ba61ec43740db8bfa22bc172863b05e61b041de88930f9e08b444891f1104e22543b1868f048a133406d98df0e022e6c2d486a310d207acbbe86df0dba0d341a5851d0a36042c5b386a3314e18b40e5803f0b6e09f413d8401044208dc1ba80bf02de037ca5e410b85e629c4555953b10de306c1d0810b08a6133c3f341ebb1be13345b388b531be036c2668b9b0b92171445782e503d61974baa41eb85e60ef43168d250ac2154c44a8803243212c444b8743112247c40f5859703260dba45ad8df099a2e6c2e48ad2915f22d4c6f82f30d820ef444987cf045a13344578ba8916b637c44a884b0d1e13346a48c5d30e63512457c4cd01b6637c1de98d713925e52347c4cd31be0ef4347879da5662e8a347c5fd05a208c426698df077a1b5c1798369112247c4347879d0c8247d4140816d012e255c1b788af0bd2474c0ce8177021e3ff23cec2f30d820ef444987cf045a22544158763099a036cc6f85fd0f3a22d4310863b11722ea43248bba916b0b44118827d03962d9cc538b9a8f3b1e7431d98df099a22d42eb8b9a916b637c2668ba88f3b171416884cd31be17f41de879d116922e668989c92f2a345a45ac231115f5f545308b9a8f3b197c33c468f85e61b041de88930f9e08b444a87630bfa0b4411884cd01b6637c46d8acd0d1e1e74bca8aab12ae2b623ced8d7314e2b640e5863b04f91a3e56685d731722b62266c0db077a1b0417986a1178e63bc1cb868f099a292c318855129b21e742b084611499133635086c108b622bc22d8bc707220e5cc778a450d4217f41de86c111021adcc3c855b044208a497a8a4314a6133452b865f20961a6ca218a54915f0ef445a479da9b21c242ad887f0a9e476490f88ae8d1f1a8406d83bd0d820bcc34786310aa25014a6c887f0ab6476490f87df0c0263441ba468f978e0e5c45c868f154e1b0455185a90c5662e43ce8a6291731a3c5e383970d4217f4360864108b62204c3c855b044217ec11492f5112a1d8c45c82e504fa072c4ab8a6b0b72172453649578c824bba45cc641159229bc168827d039616e42e48b9e916b61e42a385fb306122be3ef816d30ed20a632e92b68f3b624cc7888948d1f1b043508bc7072e0e4406d83bd28fa1544ac08893104e133453e85fd119e2344551845b0c82))) (q (ReplayFast.packedGroup 6 0x4c5c74157218c561a9cb90947aa75b16ccb0353179c3a16f47324dfd935228640f3896a981f3a0c72c85b51c0d27964f28dfd0dde303c1ee85a693cb4c5c6fe835d2c6e2794a198c0f0c361834349871504fa4eb4cde59899a96662465753ad8c361a6c1c083d727594c5e6fe8c0f0dde38361f085a693e331bc6598d0105a2668a4f2cdfd0dde66bc4f2836505d2565a4f2c6970c26186402b805500b62864253851513ca4c5c4f84c0fb386184c706861b0b6608740f782b3337e332c6998dfd0b8a0d0c34d860d0d260d741ed82d119321c541c08bfb05de1aac69f9359181d66fe6fe86ef337e0f5cb154e0d9bfa16cc10e81ef33860d74b1b99bf1c1967161468e2a9c1b1a6c69c8d3318aa332c64c81e71c1a37cc1dd81cf19e653b45fd59c39bfa17141a1861b0c1a1a4c1ae83d5079e58dc38a827d338634cc6658c991a7e2fec17786ab0736303ace1cdfd07ae1bbcb1559c1843a1a5c3499433267e66bacdfcdfd06ba58dc377861b0d361834349962b07ba0f8438a838104fa66f6727999f1c0d37f62f4821d0bde0204cd983671a261134223842d0cd266c42d981ef0c26186c34d860d2f6219ecc8c83e107aa58ac1c08dfd26d338fc6058a5b072e2f9a71fd9bd1a020e7c54e4dfd9bfa37947228e431bf2382c720815301e201440fb806726d2205c24884c91b125a9471f59bd872a0e4c56f585ba09a616c5dc59bb863e48c2cdcc44d336f086c2f759b58b66662acd9c6130c1a0f6c33d4a0d8c261834506599fa6b2667c6595359a6b20e6c1ca8c7eb3630874bb259af8c26183433d4e3f9ada38fc2378e429bc3359c6f082491bbd60462d985b100e26042a1dd43b0dbd66b61ff84deb357184c3068676b34366ac680999f334166ae8f7839b10fe37e490f81cf177233da937c6970d261bd21a8d26f06a166a672f858f1cb5669e2d88503084d66961cd9376af83146426f4d51af823542cd1d99f181666861c68df8b33f35440e78c0ab33b1b242e0599b842e65f2cccc64d0c8e319accbcca30b8e32a2b2bd6571cf566567038e2b049235eacc9ce071c760c1c6d7599180fa01ec2f657bdaf7a175c2e38d58af7b5ef46a7598f8cd638aacc6c5b304ce662e10981dcb313073c60247c985e21aac11281cf27961f2418559878b9261a2cc2c5e90d2e1a4c1f699838dea11349ea54498d7a1a8c2e494490b81660634b86930bd20844cbfc6f532fb11342f6597b8c22185c33b53d98d6e4f62cbbd97732f341140c48eccb2ef05fc0ca8ec2b2e765cc7e181951d5965ce0c89972a19f433c89c82491e3565d68348ecd049241cacb9c19b1d9965c631993fcb2df426c8e3858923a165b684d91cd0b22471acb5d13321960924789575b8c165d6acb4c0450086011c7e68ed9031a41a2cb3c8dd0732260acb2c39b073e58bacb1d081032a3c02cb0c58f0b1a470aa81d5030e21657e29486f0b2bb17ac4048874b2b718c435085cf2b9e500acacc5e50bce02128dcc177005a5e927ced1c51f3a12448dc59579f32655624b91b0b0f71a84c3d51bda39246f42488fa0895b118425659538da6651aca8c65d00b60154ca7c457094d65362289202b2973c4c82f81811fe55c8e32a972291b718ac98a85c711b62252ca4c5c7169d65161ce95ae8f970e74a5c87cb061d5b5602396d4aa9f1114aa78503328300cc2115937874e4baac94d937328264a4ca2594780ae016c28b594597562e342b091fb16e564e6448873f32716506c9b8bab3282650e5c0855f17196506c9b993f975648845c0856316e564a62ad99290d6e167ac94d22132515ede34c97b6b253156ca79c52509ba1364a6599288b3f151c292859f29e6136ac9ed3a1169d64ee168827e8b3f14942cf54f38a4a56ecadb89550102110c92b94f309b964de5a883c7326d420e2c29082b27351ec5cb59378ab664d62a386150e6d64ce28c8598b26302fc061863b2d695bf602d96fcb25f2cfc1e08b10b25b056c674592b874e4c1ac94d2730a215666acc85c2b24f194c14b59258cae1c8ac91c633073e1c42c90c3ad0e31647e1ce95e0b2070e6caf04371872e0dc2c23c1e704521252a5fc0d5288252fa256c661095960be2b08b74b03f1a1438552838d924a0ac02c6b70c32119cc0258078d6e15d43699807305d4b66361872895a71b2c5694805b03e12b2346c5a9308d1a2e2d4862b100a4e5a343c87f0e1d1a0e96c83728bef1a2c34186870d1a17da23dc5bb0fd622149cb447788f617e423b5539b20621fa391c723323e1a14a9c591f8fbe1a04391591d877a57aaad7c6250e154de636395ae852f0eec2cb81e726f20a5a990c2312641646e10e8366b233085c0ee591785f608fc1c459158ae62202a38d471298937ee0e78dfaa507194494159138aae18c4a2853218cc64c82c88d8a90cc215dc1bb8736b15b025c01b551f8c56547abb7c5f5315a5dbc385582d8d6e011c022832a86ff1adc17a982d06fd46162c49184a6374c6c2675235846a0ea491a590f80a21e5a97bc65b25ed64361cb85553149642e2e48874ab631afc20d86512b610dfe1bf97daa66b1afc99a4c8585ca3214bd880b9017619f430a977b2e1563ee2d498fa8133116c31c97b10cf6121404c8edaabab1af4aea59098c72641e22d848086ff0dfca3b59058f6e4a1aa1dd43b27f933b62af8cecb09f) (q (ReplayFast.packedGroup 6 0x1a4c1db96a50656532c1568a4114e6172c1c58b57173a2bec179862b0d4e08946f0817f31492b562e5898515a92a764248a9d15ab0ebc5964a9d8f921a5c309860d0b661a4cc8c86f30cee61a2539c7bb176129ae15a896b10923a0a4c2c29714d626141e28b5694d70a5c4f8c84913e10ab65068dd1055a3002506c0450b6616c404e810f006d2616180861b0c260a5c9e787bb0b960e2c30685b30b620da41db8985141a58dc4b5993b056a010cb6b80952a7e00dcc35960914d62ec43548a7329561f8c3b187bb17621a4c27083ff280e2e72539c69b02da2b5408c4a6bac9e47d2506c7c90d2e1a4ccd586f330d127c6309861b056625ac7294985852e21263e486970c1a1a4c2e288490de62eca14bc29716291eee2e583b10f761f2471d47bb9cae172c1d385cb165a0bbc1a4838b07a20f4c2d9920903c2184c30d83cd0f7617144b582b52d4a2bec6f0898519ee2a74355862f039e61940c68d68930b616c5ce496b8b6659323ddc7c90d2e183434986f3109233fc6a78c091766616a2e5c297141a25ac71e87c90d361a4c2e58db70f76532c19447bb8f762cb22e5c7bb0f9238bc34d85b30d26013c19b81471c1607bc0f982ad054248b40fa82111b1238841938e4b01ca261465199970b96507a3ddc7c91c5e16cc180834513e2382c0f781f3055a0a84916807f042236247108df71c961eec92b8dce8f7702343dd8a198b8e2e724f8c7c91c5e0c042d983371b6e27c409c807f02ae077cb3649f186021f2471785b30b620434089966d2c6e077c72580830b7a390421291f7084d25ae4b582970d3627c450c946b14b632cc63f83971509296e52d839d071e340252dcadf07222a7250ccc6f183a0e745394a17a6b234045358cb292d70a5c3e4869b0d260c9c4b586930c1a285c50c8a5b072e0e4c38a8c0a94b72c54349869b0c1a51ac5f387151c7d286634d8a19153a51ac5394a19942e2864349860d0e2a2b7a50cc39514b5285e34987c90d360c9c91681cb065260b4309861b0c1a16cc2d8920903b2285c1408cab070e286415a8095024e00da600cdcb1b620cdc6e64a1998de30cc1cb8a72942f482415e82d105ca317c6378c6b339a18acccc8a1692d748b4309861b0b6601b402a896b03ba0b4415a4a17985a5e9a506c9f11ab60a5c63387c90d361a4c5068e2f142e286419492f5299632ba50ccc011a8e16cc0f093771951285e3e48e2f0d36285c50c86130c3618342d985b10d260b4413e8281245a382c15a83372a7e02546db80372996044c19481df00fe2b568fb813c941b1a6ca358d51169d27c6306965e852f16cc14381f31c3a27c414b85b303ce351c5068d4b06ee0e8c1d283d319522b540f08c01039e37d46ef8dc9051e05ec6c196a51ad1352e1438dfd0f92186c34d860d0d261c541f683871ab657c456a8d4b1c420a3c6c44d4b8f921a6c349839d073e32a4600832703b232aa4f8c297050e1f2434b861b0d36183434989f11bfa079c50683d107b21c541c38d5b15aa355419b8d4b1ab21bcc37a998505320b946db839f180135567178de3031e59d4b088da29a972b5434d861b070e1f243498337069232a4a4694cb2c2236dc6d981931ac527c62d98c04852f0a5c2d9828703e627c470e4cfbac2201a4b894caf9b6e0cdc7054a0d9a8e186c34d85b328de53b46548c0103c237ea14bca0d05e60a5c1c584cf0fc64c8c425888b2742351c6a5860d2412539c67d42978f920da4143829731692ffe3538bfe852f1a4c30687150d2e1f2465786f30dea1134506822906d216cc14381f30d360af49ea82e5336a0c9c67d865303ce0a5cccf8df299f7351c600985b195132be3068693195e079c67d8e5707a21c547278d5b1aa30e5c56a4cfb850e0da43e498b5195e0a1c6ac81e71a8e2834179860d0716133c3f187e126461d8c3e3888b19f63004c2d8ca929ce352e9cb8d5a99f70e2c6a386a30d2648241d78d5b195218ac1a4830d270216da657c5b3050e30160f98e1c97ff18acc864a0d8d2e1a4c3e485c50de6670c5d949f1969e079c61949e59c7e296a3e4c9e51d0628349d689e50c26186c3068bff0f9227c433b8bb31aaa33541ae81e72c2637cc13e998893e31f245ff8a0d0686186c34d82bd07aa0e04ce38d5519aa33ec365865307761f423e4cbff13ca184c3068d510f920d7433a8bb28f931a6c506861b07aa0e0415e86930c1a1c541a1953713e2671c6a58c6b19f632bc16883910f9230126a8cbff0d2618345068715275a2794309861b0b6619dc5d98d5d18d60d8c1ae99c903be32bc67d827d072266246fc4bff8d2618345068715275a184c30d85b30cd25ef41b1835d03be665cca499cd33923544159827d077266845ff4d518d26183438a8d5105a2672aca4d7bd06ba665c2d9836303be1a4c3068a0d0e2a354430d869b338a0f541c099cf0722652467b59cf941a393ace5d3591c9d671630d860d04fa2ffcce7839b1c4128364f28e83275a672c1e783db13ca2834ce68e1d338a395a6aecd511ab9673e15f8bfeb39b319c63585c718bd35666ac8cd903ce31b2ce5c6130c360f6c1e782b2b393184c30d869b28d60f141ed82b2b38f2794ce1c60d0c2619d2cdfc53727a5668ecd18e5ab37b122c9394bb3af7a2e9c5d98d54aa5754ac220843f1ccd54aea958e74b34739bc2de8e12a62f) (ReplayFast.packedGroup 6 0x36a43c9c4910f2533de01e803f1b3d32ae73a96891cc5329e6eb8ddb0db6373264dcc9b194e21242eb8ca499530cd464f4c71821208ba262c39318e1031606284c51be130b610e926094df0c84b1b44c59cb213142d88a6f258e3564654840e94df30b46cb8d470c26186402a80f719ee5b5c65580952d4a29bc6ce80d49b670e94a354d9d85a24f4c309861b1ce235745d3963d07ae0f7492d82b29abb663c7414cf78c1a1a4c30c85b1090e2adc5068e7d1af606246ee4ca98c321834af944c59cb21314616c4d31aa2184c30c860d090e30242cd85252a4e128c6164c0981f63332262ce59098a30242d8844b081e012434b869319f61bd4a1999c132a2231a653cca71935319eb238b8e898b122c30c860d098a134c6a88487185b54fc6cb44c58d2e1a4c2628c0919f61bd4a1983e1335d3026309860d1ab9131696386130c1a13142258d5c898b122c30c860d0b62103c2438cf7181217a4b1d953f1b29031672c8c67018a131472c86190c1a16c4616815f1952103c24380fb036e32a461684d3091649cc67b8d9d18131a5c60499be99ef183430c85b1081e121c3098cab0ce932a624592730896359c65499c32c7532a634b93aa985b122c9398c2d195233da6cec5e92c76359e73784911cc52abe0a1851c94e737dc45d44c5891649cc6f384911bd103166338e59098a29cc6f385b10886103c234927300b6031430986190d2637a425496331bd610f455784dd1bda58442c5880f1b8d2abe30c860d090d29ce0628e590092184c30c8a7308962abc02d92732a4e12a42b694a30bde67049de4aaf8c32184c06284a71cb229cc22580490d2e231c55785ef33824f1472c844b0bda231c2d8840f0c3257d49824aaf818a184c30d821b0422388c70782b5051e2992539c0c50c2618646b384a71cc6184c3068ab114e62aba6c4c75d015d359e30986190c1a49cc25496331abb19d49e99658898b13147384d5b82864d8a6accd47036d35562199756898b131473e4d4f9ce613bc6e045cd872a1c42262c4110862319c72c8d4f0b9a13126a8c5b10d26328e651840e8b9b18642088613018a129c72c860d0b622abc55885cd090e103c54f844b08e235dc539c5c70cea2aca2e6c6190a9a18642088613018a129c46396111cb218646548546898b186430980c5094e039c02685b11b8e35446688db3155e2ac4463961114e636740818143190a112420784692ab259f43ba81f50b9a1fec6f784c50cd217b26a8c0e70c3218342d884871ace103c0448471016211243b08deb102e162c2614d4f8c32569a407c0e724e6122c065c4c30196203a6a5ce83331e39c26a3c0490b62020403f806b00f2059c6a3840e98cf319c9884d4783a6351a655c0fb00921a5c309860d08963214655815f036e19eca1998410bd1351e349840d09ba057cb64812a99f7184c30685e9336e19ea67bce6d0922398266ac15919d1319e6338c5e99a3015c0898a72999b059c0db4c6798ce39646f88ca98b621a4c654840f09ba1864306859b02ce121c657c0fb036d32ae07f86970d26086ccdb933f00d606dc1f0984099531a4c651c44909b9321634984dc98cf031472c80490d2e184c30c860d0b621a4c269810f18be319c6f58ded1bd2321494d96112f76359c207819f08e2112c2218de51bde129c6f396b70922378c37b86db1a0932166f48deb018a184c30c805700b630146d984a726c2379a633c10f09a61a5c30c860d0b62057c92b8c67081e121cbdd8cfb2c2205dca3b83a907ae1ac464285e92c7a246a633c15f09a601bc041842d0896110c20692c72c2215f42b58567052e33a430c8613018a129c0af92571cee328c6338d6f1cbe067c7204c6782be495c0628ca31cfa35ec0cf8c66994716cc0f786970d620c0430996b706420f7c1e9963d1c0a08e4412992f1c61319e7248e431b6e11c424884ef1a05317e30c85469867057c0db4c2d8926125c72d4c1d89de4d2a604d4333081301634b805700b614524a7c339129d3006a7f96509767043494d4ad58c1a2b524b5c58f032a2a823d1c36b06722a1a1aac147066e25ac1aa87a30fb12b563498712941b01545064a9d81ee06da539c5b30b62010cc564a6b841a0a8c95649f1811603ac05749a98f1a1dc4ba549a7854e51024d1c0f10351261604a80bc92d707ec19b81e891b71a5c34999810de521262e485c7174d1f262b088da897f1a9cb4342978f9238ec5a18297066616cc25f8c048b9719bc94895ae897f0a5c1dc87c910923a0c309861b12d60acc16d87bb0bd10a5e2e586130c1a19ec14b85cb130a1a5c34987c90de61bd422686d71346269c66a85ed03ea26a425f9841199512fe7158e3b1be239c40778151097e49d24d4c2970b9626144d483d31cad26a634b86930f921bcc37a844d199a186c34d860d0e2a336ccd785ed042e09f41938bd9334a31d24c2c29719a2333466c85c930d266bc2e5c297130a26944d487c90d2e1a6c2d986930b961bcc37a87bb0436179417282e9010a07740b183271bee31d22e5c6930c1a1c5466d87c90d3616cc72785cb05ca0b9c5ec81dd07360c9c63a45cb99a23334cc38cd8852f172c14b898587a2395a3ddc6970d26660c37942ad8b6608340f742978c36184c14b8a6b052e27c42e58297130a2a741e283d315aa186c3098297279e1eec2e587c90d36))))) (q (q (q (ReplayFast.packedGroup 6 0x186434d812500aa025494d811902ba669c06b84a309fe04f2092c04b2d5603f42d995211cb2228c05b8449018a0124092932d12d60ab428e8db10b66548472c80b709a603f40248449265a012cb5596451baa1a6c349832b0c2618640ae99a7010a129c10d820d1b96374c6ed849119191476083968e855b03140a58e59016e11246c38d811b1e360c6bf8201334e362c029843110390496062814b00ae016c28e88cb1cb202dc2698d5108d203146dc8d7f08621e4a025c0fd0b66548472c88a3016e112426980c50092184c30c869b0d260cb415681252c4a4cb46ac805700b6129c025851d12d636e46bf8db51b6e1244184897492d70314465c14b1196556228ec0c51ab239a4b488dba80971864309805b094e01640258057018a35640a58e59016e134c349869b065a66a44b58e011c8636ec184851d12f6106c4ba496b818a163c2188e031b8238640fb8d5a824b0314156814b1cb202dc26985b32a4233dc4518df7024a1dd43bb87db12d6269c738858f0b12380c71b8e79040258cc72f805313a310c498049cf886a4c024d3c0fd134e0312153c2a701a925ae72c80b7055a228c062814b0b6654842698df7024a1ddc3ed80fd12d6269e02f80f11ab238d404a8a6b069e384c19980d5054e39424b5ce59016e0ab445180c5029616cca9084d31bee0494465c7712db90ab672c80b709a616cca908cf701fa228c22480c5009236ac6d4858f01e20ab402b815d334e4cb40428da71b4607d4029843102a24d52156c0c51cb202dc2698da901e236ac2c785b32a42367c4518d99119637dc6d182ad0402368419b98f2919703140a28e59016e134c6d48dab0b1e03f44518d5108d211240249625265a016c6d384311a8d228e72c80b709a603146b088772d56228c6d581971b49228e0628191031e392243bce59016e134c43b80c4914348149ba489d81f2269a412d3ad1b9920760bc81072cf91bde10e9304816f02dc06281a50c321834243889d0dee39cc6b984710b4e25aa37bc0c5113a03c472c85b10c1a02dc30c8487081e110c225842d01023544b1c81530dee147c41188210f1e20744d18825032a05fc0cb8d6f1aca35b40299257064235da412cd751cbe00ec0bd819300a6376472493012d6e082471b481d818a03c472c85b10c1a1864243840f089601bc0248dad03611bde062889d1cb216c430680b70c32121c2078443089610b404180811aa2138c37b960519551bde3068619090e1a5c349881d0412080c41288a10dee38dc0ca8471154a2aa2450c5b32cc207bc70248259ad259846b5481d89c62284b1c85b3103a00ec6cb966103be35ac18086db10492286b689640903b054c078860d0c32121cb1c93010e92208c9a285231142228c27788cb2cee207418d960b1b89232eb1c81a50b4e592a451ce5f1ade06542388aa4914328344518e5f1ade22846c548a389c613bc6748d631b8235fc450c1951b39227672c85b10c1a02dc30c8487081e110c225842d1aa20314b1c8e671ae239bc72d8153007603a402988a1113a1d3a450c209040638d4b308e00913b138c27796051b7502de0628693016e356426e8619141a153205bc693016e137243bc8771bb205e46d5487782fe06446cd45d59cd206446d440b7816e0314309861926222834668961100b63014b3184a708d221dc2ea8d951956359c4e745d580b633446de952b2c72227445185d5102e20642648e671cb636ec44fc4ef0a3d175602588a10b92175444f80669143012c50088a10bba019a451c5d70b9e280244ec05b19a236f4a959639113a205c40c85231cce364472e84910985227630c861300b6129c02c804b19a236f4a9596390c1a232c33c8e0900ce227445188a11b0a668a465ccd11b7a16cca9096ab1c0a27440338197007e37e243bcc0500b6016446988d11196385ccd18cab0b92171c43b49e780ae2eca4e8ce731c0630046e0481d994e05fcb2440b79cb21a5c2258c85016e01fc0b093c50bdd02de72c8c85016e016c93995272c2247da086c43d09864ccc28f40b7818a27440a985b11cb2112c2078469190a58e405b8e5b1cbe10f4086806d03ea084410b96111c1e37fc6e98051007e05fc9aa40b793a216c472c844b081e11a464280c52c72069434b80b7103a04346ea8cd12c2214546dd84ef0b4e279a40ec43300a6054c03681f5042e58446e4803f0e9e138c27796051b6102de4e8843300a603140a985b11cb2112c2078469190a58e405b817f02fa39a47248a6f1c0600fc08681f50e9e138cb028d4e821b17bc2f686d70cd221da05bc16d0866014c06281530b623964225840f08d201242d9881d1ba217bc2f686d70cd2307402b810d016e4c126e8c1f5042e3744700481d8866014c06281530b623964225840f08d2207433484c910ee204c36b88210bde5dec28f81f509c613bc3a69605007e36d240ec43300a6054c2f685e903ea085c36b8523103a208c410934d2602560cb7d803f1b0527462d88e590896103c64280c52c72069430c89d12c2215326e8c03f26a92746733805500b6588cca88d911cba12442d389d0983b21dc6ea8e5b183a36ea6bbcd971aee35cc6ba8d6902a61634101874e9b7b054c0a28dbc9b9f13bc3a74d858cd636142488e229b9b014c0288e0e9b3b11c4b814d97807e00ec6b44d5981e25a026a3cd7d1b4e) (q (ReplayFast.packedGroup 6 0x21fcae489c526fa577449a89cb23de28044b8490d937a24948ec9299244226ea482c0450092136a43bccab10ee26fc48c890d124a262406d89ab297625c45d989cb120a155446049058c560bbc1a486a329061c2449a888526fa209cbc389c490ef2ecc486891912e6172443b89252976266406d8b4e90ef25cc48689190b9221dc6ac937d120a25e26acc5d71229241648c8905121a25cca5888850f8e1724351893d1332073c1cd8c1d86920bbc1854877921a24644b985d700e6010c02380751436260c9be894311ba0d9c46d887693c333dc3a094b092e7241449289190d7624346ac8d47155233dc49b8bb313c2154460e94430d6e073c4b94d5980ea01dc9be85f31aa3010c0248f1d235a11bc8e54d4f839e510a6a3c6a3008a012444988270dba146426d4835a3ce20d4b9149ad8d6e1acc4c1498d935a036c4c64d35839e3b6260ec6bb008a012435094b1110a209c60e4d298972573a67bc5612e4533a62b086552bc133462e789fe9957010c0248482994f156c4404c8d8d420c24183943a983b5f0436e4c0580e601c403a80770bae282a600c043008e155c0568ed69767011402486b309c12aa60398045009201dc26d91fb0a852a961d893a894d7073c768492594d6249253ec51b0d7e1b82407c3a5101d29be312870e94d727ec9134a01808a012435b84e093f7011402489e78d2213824d4c64104fd269e2ae91b2930b1b4c289497b84a224ba4bac62b0c6624ea4b5c98d13be0d244b948db9342260c1a48a1e91470f242bc4877839e214e0568ece904b16a442987a727952076505856313a5203e16897e48f470114024852509b51e5e02c80550c3a185415d43f988860fe23cac66b087e507a3c9c07b00fe58fc918477389aa1a723b6c3071fcd1d5636587548cf31a442b58a7d0e6117562eb86490c561aec97988952e1a30a43b195c68a3b14748d084912335147624b849323310ab6012812a854f0a9c06f800907fe186430684812a8e1532153cd7b01da39c2092c00907fe1a4c26c405facce147407880df0c361a6c2d98693008654846ac89851c02015404a8a6b1c86384c02f82ad1baa0e1c09289e7054e0cb46d48e5106120dac58c42ad8b66548470096111b5259fc1229750824b03c46dd851d1ab229ac70989851c86037c30d869b1baa0e1c0be81250f463942092c095054d017e07885b30a3a54847008d5914d6384c0dd80550086025494d8103130a017402f80df0f2a1e6c3ba82ad1b7655fc09283371ca20f5471a42ad9c86010c66889e72cd236a4184811e824b017c06f83392afd04661f8841c818b5ff409940b7aaf21dc43c681aa801339f400480c50097163c73840098096396405b84d31aa2186430684870eda1e4c33c80091cde38a409282051c71002633c804b0232002410482071c3d046672c843f086a1dcc72d878f00b60ab493940098baa1db408c8009018917563c9876d0c1a396405b84d31aa2186424380c50232052c01e804b08d221dc2ea819119a210fc71396571b82081c264804f266119e6309860d00961e4c33c876d1cb202dc2698d510c32121c0628119029600f42348797101e236c092843f18ce228c29281912a4e595c4129336824b04640628e7b024a064402984311039236e02585b303ea07bc704481d818a04640a5881d1ab6376c6688dc291471e5c309860d00961e4c33c963a824b046472c80b70892031473d8e632c66669c092480f8f2e02dc309860d00961e4c33c8e5909a603142ea963b1cdd1e5e7388e59016e14a4a93860d0a6e184c02587930cf235746948d3513f62b040628119029600f40258e59009206446d68e271cbe081c20d91ea8f2702dc72c87930dde66c23c9c76d0c1a396405b84d31aa2186424380c50232052c01e8449101e17a4cc885ed0a52236c0fa82172a4e3734451879310ee0644b898e371c06386472f8245060e10c43cb4793818a04640a581b100121e3421887710f25228e08c8e59016e134c06285d51c6a38044d48772901f012ccd747938232031472f8dff1c660644ba547738eda031408c814b1cb202dc26985d503611db602580c50a3b03c40778e24855b1dcc3068e59016e134c6a88619090e031408c814b0892012430995272c66669c27184a9012a4a6c08181212caa1dfcb2180c48097396405b84d31aa21864306804b090d049673f96af1b85046672c80b709a636ba025ce59016e134c0628125009636ac2c78da88097049402596ab016e031408c8e710b1e16246c98dd91cf255e4b19876f33524d34b7d4119818a052c092804b2d5603f472c88a3016e112426980490d36015404a8a6b2536040c08c815d334e02146e699a903ea086c156967d086210d473742ad818a052c4518e59016e015402480952536040c09087770fb658942d9952101e2269c70083071c69049602596ab1cb2228c05b84d31aa211a4062812501e239a46d48dd52af21de440d8558824b012cb558e59114602dc2698d5108d203140928da91b360ab46be851d0eda4d3440b878b0352018c261880f0922369a28ece59016e134cb7d952d337a369a156c5b32a42396405b84d3024a367c6d4804b2d5633dc6a8846908920314024869b00aa02545359625253636846d1811900a207dc0a899a71b4e10c4bf3412580965aac07e8e59016e112426980490c26) (ReplayFast.packedGroup 6 0x93c0f5880f130620940e78a08904b093c345885711b907ae0f5846b0755093e0f583ab11ea01140218d1308d6093c1248f011d5a0e9c41281cf060e26c477c83bf079e3c0a412c8f50cae26644b7424f875607ac2358d1311ea088c02180471db242fc12783a70d1222dc4b79969077e0f4c8614689808e42fc1d388f50cae215c46788bf104a0efc17886890f521ab435c87c490af010c0238ed9008a3f340cd90cc904b23d445f986311ad11ae021804727d907ae0f5838b2bc607ac1c5868b008a011c23589830d6e0c9490389a106ba26dc06d8a1e88d71a2c0f583ab0602659a0f5c68b08d607ac50447a985e254ea0f5c68b08d6215c4c188a511ea0eac1118045008600e402381cf27961ea43f591e9209a10ec41290ad1f9a3b641ed83df217265a4834814d041207aa412c047217d11aeaf188f510ae0e9c235897713620bc4a9d86c313fd11ae37f88f50cae0eac1118857074e010c02380490c5e23f449e892b039e209476c846b218d24ae47a82230cae22dc4b7892b1fa524f647a82230cae25c44d593cb12570efc34487a690af344c407c8f50756088c32b868b13962684ade89b6876b1a8c023880f215216d436f43ab8d160eacaf18043008e21644a143ab8d160eac4a183b52736287a1dac68b0086011c1da8857136d0ed635d838b11ea1a2ca9d82f1075e260a1d5c3b307560e2c47a892f074e24cc178953b0d8624f21d5c38b11ea195c1da83ab123324cc11495bd126123d631a868b17662592464c3b32fc91db6181876c918b1ab490a48b187222072446c635111a24aa40ec3bf1ab91c8e1d2827a8d171c8c345866900e601c403a807711624e6c2f98d51118220745c748c18aa212e48e348b1808a01249cc8723195626fc022804909b6146434589c70d76270445c8aa9137520762eb89f28e474e8c35788b10d160114024922109b61e8c28c88c110fe1c8c8ec881c918301d433480770d5e17cc35b869f008a010c02395af313e2304ca2819f033a2a944bb48b18d1601cc038807500ee22c49d1869f0d6e1abcc4f85570f464884b1788c51192233c46b85630ba922c643f91d9008a01243ee922109b61e8c28c8723103b27b494c89de8e4721fc8ec8885104e1a2c38e807300e201d403b86bb30da572440e468b8d1628044be86a911ea1c8c4fc940510fe4764458490d8d8a351a458c63511622582391c68b0e461e8c4f548b1a576266a391c6350d16258447a86ff0d8a48844ed8a031232114494c893f31f62252345c72312a223d431a868b128e24ac4ac81cf0c6a24ac60088b08d172544391868b127624bc486939710fe4764446d2bb12611a2e391868b12ee47bc43f91d92576265a345c07300e201d403b99650446195c47a86ff00e601c403a8077272e1a2c4438763111a02b423591e92c5d22369cb887f23b24aec44387ab11ea088c3188259039e25b2391c9510c6a272c391888d12551c8e4a888f5139618c432b8975127626c411183950e4525d64e589750d4e4e3c4c8839f117d2646353938f272e21fc8ec92bb130d254612289750086011c4a8838b10b125466b189510cae271447a863128c21aec36286c71322267c02280492d2d358e35386a912ed25464e288f50c6a251c354863b0c62010c023885705ca4e7c4a8827f05e2088445885573149271631a89c5077e238a4e2c6350086011c4e2885712a127161e089c5130d3586362855f2bc12716021804710ad26f611a967292eb18d44e589bd07160ebc4e2897512564e946aec229324926f60228043008e2164192893106ba26f2391c3bf0e4522364ac8951129a1a9c4464d5b872a1c8a47accab11e9351e2af8720954b3a9474e49e9877e53ba4e5c045008e1adc1d19206937b1adc0228043008e26f406d89c5240e24cc42c89b2938b0ebc1d18932937b010c0238ba712820ebc42c49afa5e626b63a0989e9333622c4b648c18086012424188c0931b2254415822c93131adca34488d8d8e22324bcc6490cdd25cea62936723d125ae0228047154924e60568ed8926f013c6ad481d903a27a2492c6a7280918d69cd8634921b0e7445549058c921894af048fd8c7a4e3243bc39311ad203e0218047009242cc7798249221518d640793a30c6a26b45d98a09039e1adc48288dd015a01cc021804700ea0d9c46d8ece8c6b203c482863527461a7c35b890d11fa24dc43f91d910ee1e8c9108924926f47bc385839512dd249649282450dfe24dc32a8451253226bc4f48225267a1a2a49bc98d124923f6492890d27461adc34f8695120a203c31a86bb10ee0114024946b07161c2c442887f104e476491084db0f461464370896b253223f248cd29911221cfc44a882b0ac64e8c34f86550c625784a01838b0aae5f9415e84cd11a9203e5d9890d10ee0114024880f26fa250c49d86a1244224dc26d87a30a3224e4ad8893c901f249448686bb10ee203c49f893b0bae48846a389370f464a6449c480f8086011c118880f05a209fc307801d00365c5a486ca05121a2ecc50f490d920a18b443b8469124a1a9c486937d12821e8c4f686c5008a00849108ab713be1adc32a8563320625fa486c8770f4627b44828925174e48844ef84510966480c5084905808601244828483138d24164828cab1381241643b80430092120c49286bb120a1464292890d10e2))) (q (ReplayFast.packedGroup 6 0x1dc03a85ed13a6171c6a840218c6a00e40f589610966192c5d989650c621144473801f008e01d4010855b0e761a34443880b10561264336872303da25742de90a48e7701248d2468d8c621aa4385870908e61a32391c6350b6a2562010c635007207ac4b084b300ee007401084250e4665548e447238c6a006c038801d01b23e620f5c853176607ac48f42938c4e0a4414984cd30ae216a0f5c4b30c4e239c022804700921bf435481eb0e161c243468473218a0c247f6468d808a010c0238ea706123b520f5c4b30c4e1964038801d003618d406c801f00ea221c43f882b0ce607ac6c69857051207b47a941eb8966189c31a801f00ea0a2c147985703da3842039c01d11ce00e45d981eb0c6a01cc038807500ee25a45118a1d13c6193437e86a90c4a1cec4fe84b5195627342289405110e20ac3398723137208a43468a0a8f471874242473b83d600e450e88e70e7622144138bb303d6288c35481eb008a01243ee87a309b628844f78519180a1afc36e473b83d600e450e8bb31446239c354994511bd00760f5801d0e751c8e0f5863512d20af415f87231289007631a88e310a600743e882bd057e2384391c043008e1c8a00ec01d003605dcc54488d87765e02429c03912291f4647380390c6a1f44429888d12c20f1c4cd89b307222094507488d98a21f44312885311ce18d444688e30c4a0ee43549781078e261c1a497d9169d22361dc863512c65e041e389b490a701dc0108579084e19842bb846109451f463e88bb318a2236a3e8cbb30072286c2bb8bb30c6a259432686610e6e0ee41e389a1136e284c36587d08f8b12d420d91b0839b2ee40e7921f0f8900e69cd88e7007201cc03a81cd074a0d9c42948598ad657ba429c85313f65792429c1eb00e601c4021804700ea01dc51089a5128a237c505951d0692073c42989cc839b00e45d981cd03d61cee039807100ea01dcb6741cd94a60eda01cd39b0086011c42c8bb30c6a01cc00e801f00ea00e44bf8941143e0e6c0f68367133e28140e78139200900e69d18043008e21640f588e7007225145d981eb14460e6c0398071008e01d403b89a506ce0d2485781cf141500e6021804710b2239c34f8691176601cc03a95e506ce00e44db8933130e0e6c1a49144807318d400f8043008e21649b983b900e6007409c807503da2ecc01c89a1129a61144984039803618d403880d506921b0447082f10e020ee402280430072011c024838d17724014778913f1fb238b48708f6b202e1f840e6824910d20144044810522120fcc39d83d90ede55ec83a4877a23e215e7778251215920961149926901f3564668476d8d56537a344c1cf1271147611181cf073247b2235c1e725050ed628e8f8b1f1a123c7c443ab8c6e196c33b41eb875607ac46283b5101e25fc1d9863f2ce608d44da846b071e235a235c8f5075607ac46283b5076618fcb398235136a203c4bf87a90d8628420f5c3b5075623d432b846b128207ac34483a712311a26356804300921c5478091690c7a24d4237917483d71a241d583b508d6250435688f503d6203c3b6893f0c46209443b8657008a010c024838b06121c547568fef0c7a16d449a888d08de566a344c46b10ae22aa235c8f503d6203c412887707561db4111862f039e11ac344487792fa0afc497482583d60eac40780710c6a01d41758043008e209449790ad1dde094488f83a7125623f44b8482580e207ac31a807505d60eac0228047104a42b47eb83070612445488f83cf074e4e94892482591ea07ac407876d00e218d403a82eb008e49da3b6c0710c6a01d417580450086011c501893b12ee0afc8568fd71dde2324183911f222a0f74467818d20e50ed640783ab03d623d431a807300e2010c02380750dae1db41b3887705d620941d383b5140624ec4bb82bf0692442485482511dc50ed60f588f50d460ed445282bf2f0a24ba452c07500e61b5c1b38043008e25f449f81cf069242bc1258ece876b01c40f5863500ea0bac47a92bb1126209c03986d706ce0f0435d953312fa24fc1a483b490ef1db406d88f50782203c1d5863f07665f94b3982bd046a21dca9989b08edb0eac3b683a7114a18fc4de48a58eda0eac47a8657101e1aec03a81eb00ee1b5c2f983a7114a01c431a82eb116e22fc4cb48c9808a010c12883091d3d22fe02180470d46188c2eb90ab2b5a3bb488e830312f522de0f5899a914b07ac4cd83ab057a232447a82bf12611db603a81eb00ee0eac36b85f30d76203c47a8045008e21dc3b682bd057e232449d8933125e1a8c2eb83bf0f525e4c18183051f9521de35d81eb11ea26cc4be87a9071e23523b6c3ab0d76203c47a887707661db44d889770f520e3c467476d80ea07ac03b86d70be61aec47a8657008a1a8c31185d72a6619bcad683bf10be25bc3f5876d0b7121de0f588f50c6a01c403a82eb10ee24ecc80893290ef01d40f580770dae17cc47a8877136225dc1df985890ef011c2eb953321560efc0e7896e901f0eac0f588f50cae011402383b1311e272c1928343101e1aec412899b132e24c435186230bae0afcad6482583d623d41e080db136624ccc2f89b0901f0eac4e5988f12d623d432b8941133e26d443b988a8d17060482743ab8d1607ac50d88f51412268495d889510965dfc509424f8d6e481a0f5c68b0756) (q (ReplayFast.packedGroup 6 0xf5c1ec83d3003602740168097105218ec4dc959d0d621adc379802f277a5bbc41a815f0046656406f85e703de134c306947f010e33546898301136a02d44de89bb137e4fb442b49bf97ba2fcc1cb8a4c937b471c81c9153234a3c4c8998147040a11cc4a149bb8862124479a8f731ed23d2474c8f5b028e092c4c340b5a3764674786912d219243f48d8846f033e092c05a4829805a043c4db88291373646433e48298036028c0528023005a4ef4087959d064e610434d82f50c3e20a48dc865b0af526de1408237046a05da4dad11f136a451410286d7060219a44db94cb30ce409c780814701d60d5c3ec87c105960b3414382492be242fc7bf828f0ebe43ca4dbd145040a1b5c35b83010cd23fa4a578325029a1a6417b83570de61f6410b87c103ba0914166986701d63c024dac01b228a447c35b83010c724fccb8e8f7f136a52bc4b683250d320bdc17c81772fc61bcc0118097182e64624dac0e5040a1b5c33494cb204e051c1ab87d90f820b2c166828f048a43ccb8a925d13673c0412490be9363308c1e083bf197126aec698008934b1a9c9a849a18c561a8ca3d984f2569267e941929d24fd266e0f894a504221be2297c52f0b39219e2d486ab05de219a393c7272b5d04ce0a38132821b0524277849102192666249858109864794b704997873a51c204cc6170131131e21e84c6897b189c25e49658c9a259249fc10f127d24ee029893a91db0ce447648db82ce236a4c8c0531aa90d560fd83548b3f159c2cf4987807e643a4c2c6a32b61260e3549482922b028c48a485b8966216a2e6c6330b9925fe0ac81b692fb1aa4ca2497b8d425742478c3bb15a5004e0a1801288c7041c4784119885e04621d4c2f50751029e23180a692ef15d44c2497581c65a2a256c577095925c61e4932092df0384b5e4941879225024b6c6b729190c9e35b8326865b1adc19643298d6e0ca24b5c57532a525a617283a52f31259631495a492c71bf462e4961ae8e494a4aec6472515256635b95d282171bfc08549538d4656ca4a8c6a92ee52536307983a928f1a8c60949458d4a5e12002c1490009250e02096be928308c498f411f8036113410d93408027041408f400788de5d4c3ad80b1000e004c021493f82be495ca5d8176927b09a4ba8493b81e2274249cc143020a13e43f8965c92670e7c1cd8a84925354e4a0147c98f9224a4499805b00aa1184253865d0c8a5d6441a80690046242448088e5122e244c362977d112a1d8c415893911ee120424383ff1276248c49e869f0d0a4ffc1c5953b11e60eb4918493d88c2015402d8835094e191432e891712265df444a882b127223dc24083ff0ec64e2c487493b8c4a243c2e386a70b6d24e625c86270cda171c4874933a3f61f22495d86d274e2ef248fc529116920d6305860f094d1f264948909005201bc47c85610f9223dc2078933123e15ec495892f0a3220d448d493391ee154c45447c9921e23e44848933124624e448b87c9122524e64878933124618ac353845b121223e42b0863909020ffc440857b125e246cb9188950ec616dc2e48912926b01ac03481b6926701a4012802308b618f42a6980d252e5aac9f78177254248c2498c557280524be02d80570a521b4428a492b80b6015c26c86910a29247e02d80551f392466a0a84a52ec255aa48ac01b047e5cf247ed8cf27e618e422b865d0b620024b7783ff094e4924afb967905aa5a9247ac01b319e4fcc10d865d08ae4ecc251973901f2111c92086930d2e17bc29993b50a2523c60c1966a91db0a340fc801486571adc19548e789fe52a2471c15b027204f4285958e91c310c421e8f0a91bf092c0c389f091bb006c91242c783f2013c0a4844125260b1a46dd2c70a85235e77c8f1d0db63c523f8c7690fe24dbc009841c91ab0534183834e919f00ec076874a8e7b00ec070873c9193044c41f48c58da24dc245fc07d183512662df8809093122de2a495fb09b922d635784dc9157188c35f851b1169229635f851b2b91216e228864b0931214e148828f21ed203e7b18f55051a3e023eed68510e91f463e88d3f0aa62b7a3e8c5510aae2b123a3c6d10d5e657a39dc2d129c60ac491697488e4718a411182bf04a91a3617783490ed90ea635b83a9064d18d621c84028913190411b80b904fd08f600d8699328e625c01b41eb97262cdc1de8b4a81a756dcaa340a7847a034c05340d9897212cc672407784760aca03ac63b0cf619f430b85e52d460a02039c01b010a4cb410d86f280e341e479f849120ed012600d805726c9011e19a9374808b1adc1ea83250652084c0e181dc808701042378437289d00e630586170505006e500801a80431eac443870e803f088c1c98fd30e8e165a00ec0711f45006e01088e7176618d4022804710a600e400e801b12ca254c4ae86250086258c35e8ffd191a434200dc039003e01d431a804903da01c400d4039807201d403b85ec80e3465c14a9106803b214c0108039101e00740218a110b8e2812021c049008601ca00ec9c30b8e270200dc049003601c431a801d01b23e1400f80750c6a07b400d8071003a03644738045008e3d647a38f25051a0c241838f671efa0f6c7b840499766247c03983c711e2214c312804911da223447340498c6a238a021c04300921224bc74021803a00844eb803913b6) (ReplayFast.packedGroup 6 0x35deb8a810f02be495ca3b89d29aeb1bf4a5a4d69967a0d245d34bb780fe626a17fc02d05fd2ed65da8bb68d5b071c0f74355ac0248041d883a70d5a35b41aa97191aea35dc37c8d6909b135de29e853b24ae32826bad24f0dce13726b9cb2116962bbcc2d8b889adf40fc19a915886ab49e4306960124020ec41d386ad27620d546b78d692756103a6b7c4d909c214f4b604d6da4f2183c2a64d6b8d8e1b0c3628cc49ad34804b0093f5074e5c625dbcbb717cd359e21e85229acb41ec8aa859122a5358e07b80f907d50bfe01582fe9abf016410880848eab0bbc3aa4d5d8972356690d98d48387070c0f041cd85e20e340e64d558c9a192c3238c449aa30afc00f4c4f989e12cc6204d47897212c45594aa195822a842598aac90871db442191e899c709442da8af099bb01f404182ea8f431b443d040d981b2338c67740d981b2337c25a8cdc99a3413c82f866b20c932de25a91c897832c5c1e08afc976f2edc1e08bd4976b2ed45e04c2b808200fc01d8ed2983f307c6798ccb0776315260fcc1f18560f0465b4c1f877e0ef460f4cab98ba2cba646c3bd162931761df83bb168530fe10581e305ae0aca611c6c70679306e11497ee982f2f645bc8b930aba2e1a5ecd6150ac2157c5b54355806600d417f41bb83760d525e0cbd907762f025dac3bf077a2ed247ec3b907d123d647a88fd3155304e25c9518980b1aa41c897ce980314a42e2980097bb0e3c3d44bbda17644f41838fe097671194233803695a70bdc0ee453f836a06cc56995970a7e19fa569c1b50366565caf64acd88ca2702554d72932392a962e3904c952b1afc944882729d616fc27386dc950b194cc1345b98d461fac41385b90dbe072c1a1832694bb0d2436086e0944707b410782110de51f363e684f90b852886367937332fe1bca50fc217043a0caa16ec2dd01a220d433d47b38c4e12e43d94a1d81a20b4cc6349ad935a5df250dc5c503ca21b2509d8db09b9284610c821504f5283e19382f703d923b64768a5c94170414b354a0981ee5a6244fc1490866227a502c0ed2de1280e2d5841b0c11280654a839515991e56b74846f2aed05c60848170818b0e8c9ec4015840e1e52007c1f9002a1d9c064800f002203124ffc3bf2a0927f61f28213064d27ee11d83c5056d27e632792d893e70554b5049f18c6e19ea010c631073e155c01091ec93df0afcbe449ed878e4e4a4f5c3c7299a57023e5c6a90f95278e31295132ef9271e01f80410c56271a4efc6af0a6e276e36786f493af3adc78a84ef1e19274e04b8176916f1abc29b88b72445274643a929d2531273607e82ea816b0f0405a49cb8dde0fb24e3c6a70b7527160a3833502665a4c92a401b803667024e1c01b300d270600d9804937f006cb7e49bd80365ed24ddc01b237119fe00d867e83a7006c0e949b9803639524dac01b2425267e00d98989323006cbd2494b80364a9a470c01b2f51233e00d974490af006cb9f482980364cb23ebc01b187d1f0600d921c8f7b006ca0645e780364eda2a0c01b0a81148600d9340895f006c995445980364aa21dac01b25490d4600d8458863f006c9204037803600da042c01b0109021e0a48dce80eb1adc1e983d907ae01d4a57896d064a1a6417b82f90d621bcc0b382170bca646431d8087063e05da043c01b00d203ecbf18c1680eb0f5c68983d907a6043c0af93bd010e05dca5d83c706fa57c419381cb00ea19f42e28351302206d41da857b11022d645b78a3116ee155ca2143b5a4b2118432e84a7323200d4b774351803606dccac80b3a44223e203ac10f010e05dca5d83d307ae0df419383c7277a057c1ec86b706020ee4059971501f6619c0ec81b70a6e01d4a2296cf11ca244c4778901016b079c4cf40b38ebe57c49de8cd502be1b5c33e80b300a602d41da843109223cac7ae8e8b1e960d440fd83570fb6233a1dac0530dae3894887901321ae3ba47b0959503f6051c19b803b01c244bc2199274816b122c2f284290cd202d42578521076a03940758e948a4307e410290e4876b19a41da8ef7228638d401d824b2b2a0b348a787bf08665d7a1dac01b00a6179424586d70cd2051c1ab87d90fb61f041668245323200d40139959036a15ec440840f076a0104217874a895f406475990231b76081401d80eb04965654166903513221efa05ac0530dae03cc2188491016a179c2908f2d1d0a35fc257959502aa3cca2f3c1f9040a3d32290c35100a61b5c2578d5f1d123a34aca83371d2e13bc29044af8076092c9ca43518292051c7b78d872b2902d67978f6b1d1e3d3c102814700764d0a059c75f09164ef433e85e5085257c466a86d70cd202d4257835101e602cc72090211dfa43b48a09595009e00ec19b814725ba45b21a8d16b095e3e4481780e51e12452c12581470fae0b32059c48b0dae19a4079867d0bca10a41a880b31d62402c1479031033e289a059c4af009a03cc0598d6f1dea3b7caca8147066e0a3c470894b283d02ce12580b2895f07e410290e28167022401d804d01e60b343df87bd268a02ccb5484af00125d7c9ca9595028e45321a8cf511eda3a4c79881f9066e092c1a840b5a77a335433e85e70bca02d421480e71ebd179e33e91290bca10a205ac6d70cfa17942148e23221a43548088ee72b2a07ec0288337028e00ec96e912a810f)))) (q (q (ReplayFast.packedGroup 6 0x3b4657282bf15fd3b3e51f8a35146228f451786a127ed3b2e775818d1fa9368e306861909012b4e569832888ff26ac270847f30350d461a88da307f92b4e56983249d8f0a5486c4ec58892641a75fc8cf0651331635f86c10d7a331272cce131cb212cc5b64ea9866e003a717c18d153d376e0278dda84bf09bc12f473d8e7a38bc8548203222521ae4358fb302f63aa275dc16906cd3ad61c7839d19753ace04195729d6306540bf8eba9d4f1dcc18b8e7a9d4b064c75f4ded9d6a06347d44dc7acee37b46f2818b1b8d214e429880e9b0758cc6c14e75a0e239d47dc4ea393a6153274ec27b1d2e3a5274dcb3b0b8e2ce26e2c8cd096a231a141c60d0c360a0a650d7a311023282138cdc52d81098613082710c3d3a5e306861b05013a560b1926b2aa61dca749c02302ed3a3eb8580be9d1b28e451b8a331462261451e4e879d0e3a340c781971fed3a368bd81911fcd3a1e83f8fc1033a4262713c60f2959381630598549a8f389c6a38e051d36067c7df4e279c4e064c0c781971d51389e7f28191032a3a8a702c19d25b63b2a6a3cec725b63ef256bc66915ad2a867028e26953f19a45508d47096a2a7a56bd65315ad3a16222842884c7098ca454e7faabe120a73dc163284539e6331987e9cef19042434e7583363b12739c1c103c139be31186a32b725722736c8812f462ada04fc02d013e586a661ccc9096a330a733d017227a0ce48704c15982212d460a4e638c1e5ffa72fce35081d3976573839115f134166828b8e87fb0ff401b4d579aae39747f183072179355e72e830506063f220b7c6250c5205ba6a6c6252b9e397a6a2cd4d1aae3512730d079060e419a72fc6a92b5d397685a8fdd0612450a725c20f0d5903a60748e4a9cb7037c70793f12831376e0298dda9c4f389c7d281471f75395672a908b211e42348498ec920f240041f88473040a051ca274e599c262d7272ac053009e40ba640c669190612d46404e5383ea07c46e04e51884e608239ece2f0e7903a607780e89c9703a407980eb1d9138f601e803f00763a72719c4a5088a38ca6a1ce3d1732173c5ca45df888a4fe22ecc5d90bbe17446a14e498d2626aa721ce43228e40a419b90f49c87390c80c83332019390e19a833921c9386e70d8b889c83149c2f34e3d8bae635a71cc69509c138de0a28151203138d62d89382850b03c402781452dfe0a12028c04f00a138ce330845f8952129422f84269c0303bc7004e318cc608e26f5cdeb1c01254e5c78b7b0d7e2e3c4a98b889c0b052c7024deb81e637aa717c20703fe081471790b68193022493680c90f1a0afcb18473d9c5e1cf20e1c1c303c216cc34e4e2f865e370239ec201041242aa2dac03f0b6a10ecb1340cd8e7a4d34066405180a201347944e2b80b2083404245db8c9a6412003c46f2dd2001c3ad85db0fda1022714c0ed01c23e626e9c2091ba534b66968b8e9c0703c47014795886e1e52713c14d0296050c7ff4e238eea1d74b784e2181e244ca70fc5e10bb6174c6a14e1da5fa0d5a613cc8d184d38660ec835906490d4e19b83529c2f385c8e584352361385e21f8431237d38461098219064903a670880e901e23ba2708cec501da41ba707ce091c22383a709c4b9096a2d62708c0ed01ce3a1a707cec901c23d02704c0e901e2038c74a4e0582a205147d34e0381c63e62700d52f1e7a3d82696c5cf1a5937fe245945e9bfb10340424dfb889a150a6fbc58f2265172e31286a10b9537d66b587289be719241168d6b309537be9cb86a72a6102be7ef901d1df202bc7b94c4f828e3eaa61ac669186a313c61b4deb81ca3d026f4c4312369379e02d84430109378e8e5858f23a537860a581a691db05144764ddf84922bc26edc04d1e61376608281369baf517c2704087809e021a057c089015d27de2d9869b03ba0caa4e7c053139d27d64fa85c713ed003602083570faa1f643f7800d2601375681c83372201374e22096709ba30a341488f1e938b04244e24dcf8a86138c43195092ab13736222850302ba150a6e5c041289d27f61ac89fc9b9310dc1f887949b8b0c5c3b94dc389225becac581189b8337046e1820703f2439a6e1cdc121a607f48894dc183f6082410290dc9b7b43a40fc91149b770c1418490b08193069c9a780c89b7308340f6404782860cd40238db5ad260d3a68ecb3107822c0a643cd69190d34165d384b9096a3412672c34903ce308a007c28f001d32f668e8ce5188223c465e49398862123c49c40afaf2a02ba6d8cdb11b6a3c642368f069b6b11bc23891aa9b6346947898473238d36b67b48491225936ae8de8493091e3e526d4ce9909223c326d3cf2709223fc24d9c201040a42b243bc87727da26ca345c68b1ddd369606d8ada9b47102c01b4da190be1f9a6cfc6990d2a51a26cecd9b1b3a29041de8a2a9b3b366c6ce83b90d32621a6ceca27077628aa6cdc2f51459366618a924e9b2f426c0cf8ecc9b2b426c0c28fc28ae315c4b664d93872a0894319981f06d93646354936a9ab708946ad4d8da43e476417983bd26f1362e11283952b79361ea6492ba902318749404123828e04141828122800311b421b80ed0986204c40887ed268a0004b634d8587e25b6a6c1c6190c26129a6c0c03d2cc935feba193f49afb016c2238c2c854b06fc152805908964974135835112a9) (q (ReplayFast.packedGroup 6 0x19a401c86ef0632183430d87bb333609fa18cc16f037600e4334853b09aa1b3c34e831904e24f5413d427182c609c218cc319042e555201cc4d50d9e1bccb5b80390e6611fcb30828288ff135434e8c6907aa09ea01cca110c2600e434e831d2aa906ee33481bb0bd211fa338c72b0d391346765904088ff15ac651845b0376392415c867102de254c396872f1e665c4c320848109a211fa4a9c1bb1946146477e83ff08923bdc6a1895323a6427c2c791ca994706ec6514ded9a8639648e54ca987f225542534ca382de0ae4aa386718ad606ec33485e90aee06ec651960108b605bc76796b31cee120c268866905723acc28c8ca90ce23554cb98e8c99533a14334953d1426150c0b48ca91a8a387c6f64ca9a3a6465c8208ffd22b665cc6544ca38ad639d471786b319461cb435a84e11426397a651ce2f1cea328c0b74f25832a3552717c1bb1d9e156c28c8e2e99475f8c35987130c161ccc65189e69c5f15dc7174ecf8b36236a73ac56b1ce93a1e4d9915a9ceb06ec2ad85190aee236ca508e2f9c5e65cc7674ded9e32426c81e8ff91c2e55d20ddc56b037537160cb8fe894ef06748404829afba274a0ddc6cf10521ba40b78e492ab606ec53b93b106fa274a53bc53d195e1bbc4eac9d507cd27d61d79426837720a4377844d0b8a1b5c0b796b30cd237144fa922906aa0f1c743845b1cee6034241862107fe17b49ea8211042e0fb41c58a771cea3c9415f997332ea44146f690cd0376455a792caf11bde2be2745c0ed01e6039c7454e879b8a05bc41486e9078e5f8c9fa84e09b8b20a4377844d0cd227d49ea83ea93eb20a429e8669332206da4ecc2fb006d2756b5583ea905305bc4fa8f250d9e4eac35786f31e5605bc39985770c261a74aad8f311052275484a89d9115127564ea8e871b893cae1e383d51a96556c4e949f58d9e05bc35786f306ba1384724955f2ab63cf479589f49e7b0f1ca1349f58d9e1abc0b78f251c921384aaf86f306ba4eac1aa8e5f0a8a5ee44fa4f33af425c4a798c09706f205da797d441094d27d66a388c093b345d40c78ff293ab27d425a89d50b8e2762796cf13031a3fca717d09b1e32471c7178ff89e4b1b3c0b38caf1e4a3ca4795d56b0e653ca636786af07ae1bca792c16f0d9e1abc37983e11aaa15dc1aa986707ba3c1c4608e590336067c7f14f0fa0f6400c19b906a9b2b3c3c6ca8ff902fe3eda77ac143029a407276fcb2b15c60e5458c4ec79dce334476381791de93b5e269848282df47d40b74a77945a28ac5138a25147229dc76b417d9b2a3b7c0be4f1f90ee2892787cd9502f206448314d959b2a4112785c18103063c0277ed7cb13ce1cca760cfb503323b02775c641050135166a28ad69287456c89d91cb237e46b4820814701e6250a769d041202a3b2e33590389c0319ac8cb4deb9c0237aa007d1332202454c81c800f1f3139568538fd121f643a48078307008d003e0728147001d355e19c833722912996816900f066640724e5c35d064d20a61f483e701fa20a24e0d565094d19c61e482ea82df15ac0b78671260e146415c85770a9a4c4446d8ed282df19c49838537118214f429d86af0d9e19c4334816f1382371c6a396c10ee63b246cf8efd07d9270653289cb1e1105be914853d0d5e14dc3678671260e15dc2a693111dd606dca51860f0c3a1194a5483b907b20f1c1eb950b00d2037c07d8281138205bcb6081c303e2396472a8ecb1aae154c2ab8c9693571a6c4d5832702553c267738cd102fe3552769c60f0c2a5f447698ea59d4a365c8404efd843614ec2f6417da2fa05f48314ecb9d9644c2764d6c1062a1dca75ec0fd00e5230651f8a2f118228d2338c56b1d9219c40b18543258e3bf428c8a63315235b472c8ed31e123c2c82e81951d793c2e0bd817f1e1d3c26cbc90929dfb15ac77e4ea789aa3a9a783ceef1e3a19ac7894efd9d9219c47598a4309aa3acc0b18ea711b61cb41f5831b06cd3bb67768fd69d9335b47644ef78b36559a776cffd0cd63fca764c56b0ce2146415c85770a9a236c23380bf10d63b4a72acb6716362d14bc08b028ce319c40b186cf262209c26aad1c7226e19ac8e94a9f81d23b9c8378ec90dde00ec72a4a6581fa598c0394a6384da5f32521c66932fa352a435d97310d519c6c5486690ce21b3c29d86af07b64f5437946719ada19a4776853b0ce21a6c3098d4b0bda570450f83b68ce31b3c77685371ada489c77b816f07164ec41768efd076e367c1ae85c507d60ee46aa8f071b362a7c53b870106da1f8c425882b147219c42d5882d14860afc532845114c5290e52393a114853c1e72c8ef29dfb3ba4ae04ef78a6e1abca5183d307ba288277acfd70cd63ff2776ceed0d9e1abc39795c1075e1384357853b1cbd3bce84a8ff302f2417a435c86b21353bb63678eeb8e663ba630a854c9d8f334477381791fe5214e5988b3316762cdccae8b34901f214c4078ec722413b9e91f90729cff392473f4edf8322065c0bf8fb09c6751fc73d488f8cc238cc44780d50c1e00bcbf698209daf0afcc934ecba06e454487f8f971d53051c75447a38c221e8a758c2f52b253a967528eb11dfe05ec82b4ea582fa065c7524e9fa7a2153a356d22d0d5a0caa6a2cd2d0aaa351273ace751d9606540c88e9e9dab3acc75d4ed39d9e28d4519855d1461) (ReplayFast.packedGroup 6 0x2bc460998d0cd20f6c1ef87bb30d2176400480410cd2138c7038e3b1be261a4738820302a2017c69684b90b1210144538e8084e309c480148c19182348427e86b31d4e1384359852709fa0ec41d396011cbd288e5118fde9a4351b4460429fa7a20a7a210c421006d341e7868d21096a341a759c3351fbd23068fd88c09b4f5aac6ca48c1815e369c53183df1cb2425478988c1032a471a6d3c527015e369c02a92670a561ef2746d96f1b5242542c191c89b5316042c7909c9b4f220427d84ff08d202bc1ef83db09c647d4b558e0f0906134c5508ca31b4e3a347594da79c1e51647468f2d1b4e06346d44f3f8c4a5ccc5374f3d8c92191c5d24c8d991a0f045804f33860e42b2786c4b91a413c269e1828d05223d6a023d115202a3f5c02391248ed71f6c3b54ed39fd63c0c0c0905a8d171a2c7eb4e8d9d1a069a511c18d1df1071e0e38a229d1b1e2c3c6877b268a3b4cb818e8d1e693b4e75688631d6d17f60c08cd0883f17f45d6440580a61d2403387ef0ffe0fc4202841e9d273fc40c68f0c9d1b1e2c3c6877b268a5b0c09a4e658212590a6f1c457304124464939893122137365998561168502be05785290cd2350cc3448a789f6399241fcf1303363fca0d8ce59001d02be05785290cd217a2057c0af181206c427f80af1e7a1524bd9811311923864a7689d2836302bc0d88d551dce3a340c88f091dda1346b5b810f107e0faa0d8c0af0a56149c29484fd09f6355477381b11c321dcc776819109a106c678488a71bc502be05781b1299633fa0d8c529015e373427f81b1199a03dc2528d9f146106c605784ff1d1902be0d883dd0a56149c2948e93015e33fc92b810f1d4e0e8c27e89ba815f06c41e983dd199a03dc06f80af110251b446040af9da6138c27e84fb1d4e385c77689372ab21dbc3bd8dd91d9e0b0410280ae9d27363c74984d3090636c451741b19aaa3c1c773819503623a367738d551d1a160c51a41b19e0e03a427d84fd1aaa3b9c0ca8e171da605147538eed2aea55643b8878d0362163c8e582071bed378e7738ed3028a385c6f18f329e7b13fc4404f339e1228d2749ce931aa93cc651e8a41145a036c51547278c921c9a022c3d10089131e2c884c685ef529417b4def8c5637ba646c3bb19190b7632f82dc93df18a44f74f2b82b22a7278bc6250fcd235610088d49d9b050cac34e19822e3cc26c1cd831d9937660a18dd89aff0ebc70c49c382be32ba4b5c2171afd0b1e4b589c2807f00fc163499f8c72267a24cc6510931010e0768042802b03cc00a45d58d4a1752788c6a92a053c16323995a9a4334842598d109dfb0ddc1f54e019c0246226e7c085119e287a268ceed1b9e156c27f84d12029378e6aa858f1bee378c8d880ef040e3bf2268ceed1d1a373c27f84d09dfb014c9814ef78c7a187a749ceed1d26373c81c4edd94b2292406d8a46858b0394067935305893b3e8929015066a4452766c6190c2612a2765c445084905c604681709d930a3c76e4eb39e861d9476649a38b1e268a751c54924425c72749ceed19a23c1c77a954908e2388e0768e229d1b472499d913899ff33fc6aa4e878af638be230854c99ff3bb40cd8f0699b33fec0cd8f1a98db38bc8e28f1708de46a24d8c9b118da33fc1dd8cd898db26c46364e7584e648ec03d81dc9cdb54fcb3d96d72d4a115ca704e5ba50a25e271bc5b10c32184cc094e2f9c5e3c142368f109c5f11c423991a09163182c30882b285a72b0c31288b0859f0b4c16780849c4b1894c0e42f78ebe07cc17b832686fb0df41e64e1f842637126f6cb01191a2bfa5d9cbb30a9919ce9f0867295270e4c57c48b1958a29a45618a93116229ea6e2cad303c5071601681c510f536ae90794750709250ecbb909b1e3205ec83140c99d0e250a01cc0390192058c2a4810f24ae53544ddce931375363e6aa8f07031233420ddc1bb235d2a7e5748b3116062d845a28b6713570e54412488f86ba0fb2064c039153e26ac06485a324fa1a5ca04888e953f363c01c80c9135619a42d18a9e9b3f36accab91bc94ef29dc6e28fc294ef064453b495381ce03cc7b4400f92a6003a6c7c0391101328ecb99816911f0ae44474a9faa7a37b24d5c0390192236c33c8e6c90a761ec5b8447f81d603b489943198e6a1cdc34c94f884e33adc0c68faa8377125c7cb416fa0c63fe40c08f18819300e444085370d5e00e4a0886132562504c36780c92d4e05bc34e82f714460d746cf85c510a505be01c80c90d9e1abca0886132ab6535c34e837d284d032601c97c3282100e60b781bb02c6043c01c80c90256134c138856b09a6025c15c85451d1d09c63678da328fe274a064c1bb1dae00e62bb81bb007215ac0b18dfb1bd900e60b781bb021e058c36780390d5e04acb31960f2f6614ec75e82711d923a541d495651d4500e62bb816f037600e404e810f284a42840bb40398aee06ec36780392c5248043068270807306ec0b7847f063214ec33485ed042e1cbc377803909aa043c0b18643019226ac4b040c982de06ec367847f0a6e0c6429d86691d0a4f5437784d32d660f4c1388e5b1cb22a7c6c78d711c4a39a471b81950191214e72c885312a740e4880833722a511fe18c86ef0a7606ec36786690e66184c13893d507c90c660dd84d50d9e1bcc1ae81bb2bf205ba01cc1bb02de))) (q (ReplayFast.packedGroup 6 0x23c0718547110220d423084c722fe472406c8c8307223222071c16d011e3dac07188350a8e1184263888106e20c8c5c748358d6e20a626e810f1375131e5ec8b9286e318543078f8d2c2e2552191cc79105231e47a540e38a8e2204191408f811e64ac04780e31f690b4e4498827112a1d8cc7040e3906a023e7b892c11ed60dc404782d30af6127c24596a501c645dc83e902522e63bfc8b7843d01e213bc44f8ab917ea208c056985c81c728d44dc8b90811f15ec245837105a63dac5c98b91146a2bbc37f839f22ee41f47238f7902a6038c0d7878b269a45ccb7080cf26de131c0478964897f2af41ce839f179511ee25f847b073e0e5c5ef447b97f20e4c678437186e215ecac685451ed6270451a8d4708f651dc44e827b10820fb223dc09d1f8611ec16880d493833ea451a4371a5823dac169855b0af60dc492c89c128ee0ee45c98b91166e2e345c486a728f927062bd9259091629848bb8e47204a27045c98b91146a2dec5908b8d0d8e13a4312896294c32e4451a839d16410dc60b68f6b03d62e4c5c88a3506e22d2a528c6a729b127068bb907d02a641f48128f7901c63e940d742d385a63a1a191c2e506450b4e1698f6b136f28d46cb99628e4f065484047079722155c5ae44bf95865c94528447d8e4e344223dc17304f638144db928f065e11f423d83c5116111f626d924f07d911ee1fc84a715be510401a807b03bd0b4e2ad82d308f62fec2bd947f0d7252ec17a81732f661adc04b8f6b09b2523c48a80372e8211f432282f7192e07240e58707137212fc5fe8d192bc2225435387ab1a5e312c3918af093730e7c5774707958a2a24b0f8a691b0e2afa23dc2d32b1a156c7b58c5502e651dca5d82350af60ee497386b7012e136453083ff13720fe438389c10396325c685862b0d4e11ea4dcc6b70c82523c4dc470787fe0fe44e081cb192e1c143838d0b0b7620f48ec8f970fa31f446884c97999234fa62ac2d317f71adc04b84dd024e05da530c0fd05be12760e980be85a70b4c530849c94f729ec1cd8a50957b2fe45618399192d29860b9971300f201ecbd980970f825cbc0f1946b081624547d38036893b0b4c7b5971300f2495c0b688b5093920a65fd8cf2893b2e3c63c8f5885a71514169857b046a4b9c0b980970ab63dac7e180bf10523a3c3e086412ad2191424e83ff29020d441dc8a6124ae01fc0f881c903962af464c8d311a7e12fe69e8d3318aa332c25f8d389a633464448873f19924e5c649897d1a5d332669d8d371992171c6984c999f9234fc1ce8c989f93346444a876317221c141ce87070b76324a55ecac314f629a45608abf15122af4354968694c322d45c78a77158a2b045308abc9f8701e41719257116a6322169cf6b0af6274cbf1810f09b63f0cab48fc914ee0b4c5604fc98cba5ec27e1d4952a8d31e663c8fc307364d6a63ccc9718f20e545e54fc397f20e346784fc196962e441c88b209f7f1aa417886829f7b09a470f4005866a00124e0d74913813eee0a8814520353ee66ce83289f6b4ba42a64ad9a3ea60da54bca9715b20e5452b4d979b2e064c0cb8f189f6729dc84d818f1ff131ee31e980c979f2f3c5f0839918f520d694b871b0d664af441a84d89f63289cc7c8a40949329241de8a469f53563404e98f51a8d33ae7d48baa98ff0e3c6754a5b94b631fc1cb8cb294ff529c53f8ad907222a5a4c6c98d31a934666b587209a0f341c68c4fa9967a0ef45a84cab995631746468b569c7738ec5d54fa783e207227d2d5710f15309e6138b009ba705546e94f979ad61c92797c23b078a4ca2358c6b10d3252ba2ecc6330bb12f161cf8bc49dbb0e5476e4adf881e0fe403e8f2e95372a6c56f8adc984b30945aa4f918d4253da618c6bb23fa1b7a191c61508ca5594713993100f25d549fa84d909b61a4435b8323025529c653898c3186134066808bac906b15ec08783f902ee027441a4f7d9a0e34f27b5cf6b32d915fe2bf8f7c9f1b1abc26c4d0b957a155c6854f8ba3e21cfc6c94f898c625c327c2c233006d3df684d91cd0b0e47427b8ce870a913dbe08798609ed7658484b858b21293d8e357948e8aff15fc7b14f678d4e57827b1d09d0b1a473a2bfc57f0b06425a7a5caef16da61445c84f39946e28f42e48a389e6f2de49848afa9e4318ec95c4f1b8c1e185433d4d01b1de2d52637cc6f268e3402764c65d1e964fca748d6a50182026c2544a8d951a2e9a2cac5610b2a33da6d2cffb1e36063484e4a8d952e36945464951967a2c3c5a88b2717520eec4a84cef81720d4256fd8f115bd331e69e8cef01b6331a693c0db166d346668c84b11a4d3a267908e91051a0a447444e919d923a42790cdd103023c8414682911e6d3c8679c828f208d37466e88fcf051e3c82664ccc91a6e361c6294f6199920d2464b4d719e9a63aa239c00908e611b46b84f5f91261f1c44a8763039e3d768f49381061d3d5632d97ae8b7b40cc82085bd201d2fee69f8c991eaa2fea7a8c6331ea13d665c88b2116962bbc7aac6a10c660bc47a8c2250d053d36226867c9e975cdc2534f47a6465caa7a0c05500b61292796d1bb2b424412786c4cf06da08945704e5f8cba653a71dcb51077e2c3a690c555297123068f989fe914f611c2cb45d98c562bc2202c02d3109073631781cc815f2d8c2588b7280bf) (q (ReplayFast.packedGroup 6 0x40a602f9022a04b350c811cba7167a2eac06d8b50a03750ac015901aa04335a45934fdb805650ac7ed501bb18202fa024c7a10e8e231422380488a27145c4df85128dc31aecad186e0a0330f3c53b501391624b527c0d69707f22312700c57f1c0138ce26a8e32807f203c89090f7218246448158f812316039401f466ba2ea447c3359180989f3bd46275011a2b63ff4806c30721a13fb619c90e89f5b41ec829817b1df1288e7f68fad14465aac8a2500ba0f645140cb91569fbf455c7ef819b1df14016afd8fa79f4e4014800c19f033a3ab27fdd0011ff6062c0ce8fb6a01308d4a3a50059e02066c7f45001a0b23fa40c2917c9fff5dec33e4a23944641ea7f6d07b031e3f7a7d6d3bf20f5399e7f68e67203e0cdc8754c9b871e4f5a38cd8693326326a31ed20b0e3218f47d64f13a2ea3c4c0c3905e9fa32e3c7e0983c98ef12d463b4ee1a0923f440c08ee09ff73fe4831818322f9087e2f4821e8f531ea40074ff79e124f6a5e8d24517a13fce7eb9073032244da664ccc922053fbe784912521be0a547b44faf80f2026a799c61126f5011e0238f331fad3b0681e910522ae44dc6648f9e9d7358047e64ea19d42061c0cc8fae9d433a840c18eb89d573b040c181871d553fb67338335066640222dac2030b693f9e27e8e7a9fcb0cd436d96e29fc70ac490b96a49fb73214b5a4fc582c2646a0e2d4570ebe0712648c4250a2131fe148941e98ef31dc63f8c909f27099413c861e88433d0421084a49efb1a442894bd184622f4413f4f459c92498a5e9c5010d3906ee0dd848f09263e4a220cbd30882470421d919e97a710f47a24bd1a45a0ac25e2cbd117a62f123d4c7a919013d1621b843f234d14ce0e88f44888310e422091a28a6314cc29880849b430e3c1cc8bd49843450c81191191b423dda3d4cd051a0e036435d838f0f52036c61a8c209e173c2ca764dbb9b763f141818fda9edb06fc0e24f0b98d25e5a6d0ccc921dd341e6838f7c98af173c2eb8c56979b2f34bfc4d1ba4125f42684c053009a3db2641c43d0e9d32066408c82992331dc6484c818afa3204a6e4cd39fbe414c0c08ef889d741647858fe889cb13942754259839e18bc12c4cc39986334a2fcd2890bf23682609c55f18265df2681cd091a0612e468d4d09896a342252ec51b14b93d7e3558f5e9fc3173cc4f92911e2d3f762e297f326693f6635794648043073c0104f47839625a2267c3bf1e8e133a7e4c5c51e2d3f0e0b6844f0a9d0e8632583a09d6b3a147e14a71873a29fc1c78a711d6a33f47e48b4e87c71d7c91594a504f6619c1f14fd58d4a29727e9c55b30d93f3e35d86a1135d2f161cb8bc49967195c8ed4c0d94e20e741cb8c0c98fb543c7e68d9497cb0a3c1624bd197a62f4463e4bd387320e3c1ce8be4926732cc499839d17a53cce79991149f9b0304aa280c29dc73b8c8368195222116b62e785ac9f971974b5293b31d213f2635298909f874c9c2154fb38d42627a77dc63324993abe7578efa9f530ffc9c54cb399660e646054bf399220e645f94e6f8bae39ba3d6d8b10f5a4a52698cd3123253e9e78c917d03323fe27d2cf032326066c7f54bd1871e0e4c5e84f978d421b727bdc3af0bce223a0adc15b2b213de620d95289ee309fc1db4f598e8253f22fbc3970aae17da7a5c87f23b24c54443882b10961b0c2df848f04593bfe448873f12911fd69dc87f49de30e3c4324c77873a0e5c63b49ef902a5f5a2d6d873102a27ba198d7f706622a52265c5ad099621a2773c8150cd93b9634c86f49dbf0f040e790a29d531acc26c40cb81ce032a744c5d720991e5e23384650f2e00da72ed179204e13b48bf449988361262723d3970e1618cc57845cb8b9e172a700ccc7171d377e35388332fbe16da6bac5c51b0d34fe3548d749a7b198c03b4d39ae8e60aa69bd60114c517de2fb92aa9a671a84aec94fc8bbf058c2ef4d31a112459c0bf8191032a416c7f58f032d6e2752697cad91285230601681ee90cb0efc46088649a334f0483947279e021c9c8be4d118dce0faa685d9512cc529de53b8fb322f933ce82c908102fe45f2678ccd11dce05ec783423f847e0bec0e44ccb8a7a14ec3de409b9102551c05f809b0a9d2ff6781912501d62ff2664c0e51d513266148829521b5325e30786150ce932261ce8c9498f31adc1948c558d321bca4e0c9c1222d2ff6892902d1f0e452475490fa97f72b7c2a64bf99de23f640c0905097eb380489245fd9dda17f47834bdf8aae3432270d52709c12f2e7448ee495bf183c30a8ac588b65f42561cf4d2acd2af607096f4951307ec10290de94f738240708f4294d30b94baa40af9c2602ba530c2312c31117e22f90609383459485d8ddf1df507060e0998a91bf022c0468e9888bf44d48bc91551e2a3fd4231949b11bd0c8e22f83232eb9117e32e845e9373038c76f49b7a312162c8c94965a2363dec14790f092ab0a340fc942c8f0f1bac372869c898f05c43c3952c86ff0cd409940e39cba0e341cd8b54811f0494071808f25d5038e04780e31ed647e426340e381c61164047837f23a1227ea47803686ff0dfc047888086ff038c0478f6b06fe26da25fcabd097e29ea1bfc5470c2a183cbd9954706fe3f0a41ac2352fa90dc61e282d128d60f8c634827a81c7038c04785488647111c25240e39ed6) (ReplayFast.packedGroup 6 0x25c2a2800b318219f4cd88e8e83635aec33e40718016090c0b0949700e206c40058243249e50ac0188d6d04ca0fa41c583b71f8a33c481a4265a49e0f3c752424380165264651407180165264038421f94b61e646064071836201c4005886b1f8a33c481141b18016526400581b11f8a19f20d8c86b00e3002c927807101d30f747d340718016493c651400b81d206c4038800b008f60d4b75400b81d206c407d81b7028225fc00585772a7e270c96382790aea559ca518071048a250410f83e5076609cc2f884291ca607c41328eed19a200f40c28e17008d087e07481b101f601c4005872f043e47d431f8d1a843f002c07483d30362270c96382790aea559ca5180710cd506c603881b10486087c1f24243801615d407492c704f2559c03883d31f6a232461988bf1b1e37a20d8d20b001615dc07482790aea01c42ad854d2a1a119c7319843245a47d40d882431c26003a13cc0710e79090e5d38b27171a2ea45b18b8116e61a94a5e40e980e24c44074800b0aee15d41f583c9128654fc2a6845b15be01ec03c82b9027a3dac6ca8e6503da06c2074c00b07da196c7aa89f1076d01c60058071258e090c07485752ace57eca5185f11f4e5c549058de91aaa3bb40ce8d452301090e06c807081d3002c2ba97e30aee01c496384232e3a3354ab395fb294610142a283d31c6207cc07485f104865c546578273048a0ecc0a082651aaa3bb46a2913b1e12331c60a91ca84cb37046ed8b3d1c861ea476780f312be4e5401e8dd084874b1cab382af258e39dca4840e987a64b1cab3956d26e501c61f684050a8a002c1328071208a025c1f5872f079203a41db80c104862b5477b40e984e61c647c94071afc601c463d8ca32bf2495c0408d0480e315141db824501d209941c597e3001615dc2ba83eb0e5e0f2439692c1284a328cafc9257021e04947b58081028227d413184232ec630ac6ed85e91ca6110413c8ee3197a4e540388f251e0d09e613c8d69192909e66968db10191099620285450016196c1f583c904f20edc13290451c923e4a13cc63707662b5469c426580160fac32d83b70c76328cafc810f024a2582005c2650f7e3ed43df826504f2002c96394a308fa32c407d8ccd0cd717cc6f48eed19a2060c3354cb1a58e528c27594a70be617f23dfc26523ea002c132847d04f21efc65841818bfa2e9c36d8f1d20ca06047fe4cb1a58e5c64a4847bfa58e559c666805f0ae603ecca591f51a11099613c800b08fa10143df80fb2e2a3334132920b258e528c0ef85f31fa2343c2aa8de91dda06749c8983d196137a65d394a73079343e8be8d55294d099600587bf2e2a03ec666897f04f24b1ca51847d07a60ecc13982650e32563420285f303de5efc7608c6f936e2fd40f58555184a31ba663d00d22b526de5d38ceb198e25d64db918e8f7f11f47d3800b08fa09e44ba97e3258e0edc63d840f0f7e5242686c58b107d1efe96395671c721efa4bacfa707a6151473b97e3258e52447d292c712ea559a684c0af1719341e8e68f1503363fd2661c39d072e2c625fdd31117f52a8601681da91934b1cb8c91f529211e661df8c25073a2c6239ecf1b0a991a3eaee83b684f3002c06cd2c7294663aa005c00b08fa328a005c279001615cc23e89d3004a0364b8982b9011e0abe95e83b684f311f443580d907da087e6b683b681b30364005847d07da0fac139826504f21c649f483cc81b3002c32e89f107da5ebc1db400b88fa328c34780d907d60fb423e953f1bd6232455089d3004a38642a297e30af639243df8489076e09141398f931fe6087caa3949300be13f427d955f1f8e22fc39e8e170015087e1398799079a0abc10f468f87d60fb466186372091036668383eb08fa0ee48fa8d6d01b23bca285c50b0d1d341e1f583ed1ada330e1db863b209125d602f8cea8f7f1acc7a292bc8f335f2c05d8dfc8a6713f4aaf404d8ee2048a005c2cd272a1efc3cc8053009a002c68485331e451ea621f843d1bd11226295816a88fb25d424487a92bf657e492b97e30a8a0fb41f580811a0a0ee4092855b198611f2682c6b328b511f67b5838b081e11f20d8c1b1171911f626c8db10d3e343423e8d0e99875774c6e83b68f5338bc3d44c8182be04ac019867f2dde10023d4d039186603dc6b6848912ea411c3d48c8107ca2f441db4c8187720f4c78980d99a0e320406c8d050d761a941c780db05e25dbc66147a982be04ac0188c3301ee528cb0581ed0f51411e81c815f186601a496394a30bde19fa81cc975128512268fa95fb24ae043cb0083ed00fe05dc1db802d03be1222732c02d006253c405f4e599cb22e324bad0451386582c82890472dae3f341f6827904ca0fac1e68287204625d49f4902530d125d62bd8e5909c6417c84a90391f3239949028974a0af138c2bd5051a08a3f344e183ed04f20fac824d2ef0799411e82291f49f9b47d47e65045821e274a820c05f007140fe07f8c32a06f09b475c83b6803f2d2c5778b5d003e2cda81ac3432c0e2cf44b88ff7961e2e7c4788b509cab2e9c7fb8b0e92ab2b9c57d8ae501b62bda4a8d1d70849011e0288047001e39544a8895312aa2fd2818c0fb31292b1613c8ac51f253a86530820a97f3529c7338b3c979f3a845fc49c19c762f3c4e0495f92be507a817cb6916ca40ae5a280db1661)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6630b86111edd1c1e5d3851b170119c659e89c916a118f64a180050746185c308974702ee043c6514637875e00122f9c4a12ab61cac92844a18ce26182120ca891b79061e1cc8b2a800b00140c391f4800b00140c382410016598c22c43b3aa1e030cbe698c107d509060058005074a061c8fa8c7c830f0014005818730ce5c543209921030e0ecc00580052e2a0e9465781670942090cc33864104820ffc07d900929464b1cafd92d30be653b41ec827d039618f431b8ba88c7b15541ce8d552e423272250c0052e2a002c1d28caf02ce40c4a5192c72bf62e3c96985f329da60f41ec84a10c6f3554275c19d1dd912866448d3a8767002c00281872e2a25a42a2971505ca619c07d80971ffe5c2a120c5450901061e002800b030e275492798c12e260e9453b418780160ddc53b924f2bf2402c7b5824080a335ec6f8817b1bb9001602880050016061c90783b32946128496b949909d512861d980050016061c250815f02560bf497f83888943014400583b307ba0f7c0028187322e483ca518ed319a61a2c81084a104760e2417e87970a9912860f68ed106663b820c3c00500161284a5183d307ae0f64ac2845f03b621dc5728ae315ee0d2477c9053030e4512250c00b00a200142ad8ea5078e19ac1e283b907160e941d383cf07a23eb468c9977204218f42509877069218947c88b2c89d70f9425fc0ff05d5117e0ef827a80a30144002800b078e18dca7d4291967e146c59a4241966e2e3c1a48b2080a318dc002800b0e0e014481f815f02560bf40f1cf33070d014638c800b000a18dcac2870700a20e0c1c281e30d2a1a6417e824105d225fc66681b70a2a01aca59803680a3002c00294a3258e0f64148805126161a541c385ef32f50a460ac8f332a2204e2028c00500164b5c41a83d92b0a528c0ed81ed0cd2156c39383b91c7a52645e781a523ee12fca8584eb00a240044998291151221dc345845f189e1954a8d8e8b087a4e52393d4a31ae11c6638392c70af6118438c8c3300d203dc64047198c6e00147fd44bf897e13aa383c0050c6e3a92347d2e50af519ae33586c10d8e2eba335cb3f0d762d0a31ecaff16862d046598ae48c6f14cc1d944a196222ebc57b8cb317590ece002894286f717bc33b42b3873e2bc2148cbf3073a0e7c5e4426d873a0e7c57141e3a9464bc41f24005800a401400280cd9b2e1c9a002c26d07be002c1bb80cd2e3a1284af8837b05663a8424580f7199a3cac504863707ba528c96395fb074e0e941c58fa51fbe341c4d980051a1a0a42002cf19207a471c8dd80ed0009033631b826d07ba0f7ca5192c72bf6002c1bb83a5019a5c9c2f8863d0cd655b426d87330cc249ccc3e8cd51ca6376c0f18e3d1fbe385c683883f1a1a313c1d98e8b0e9d19ae6aa8ba71fbe341c31fc6db23a518f696385752acd033631b826d07ba0f7cafd800b06ee0de41d383a507163e947ef863d1a0e0334afd8d071a1a528c96382919a0e3f7c5c786db09b60ffc7b08def03c617cc8088c92819b05542868ff91e3244dc7cf91c7007a38a41028291087a4c040668c7f1046122c25a90570a3d18f696395fb199a559c27e82af00be39fc6d88c868c6f09b4299c3df01b1121e96398ea88831c1c2a9855516cd0ece4eb819b1fe213bc7d5426d801605d4136837706f60e942ad8ca324ae493cafc807f00f20fac1758f6b171e0e9c1c5826f3222198c98981e5171a2e445908b8b166e1a84a23426f971e2e345c88e25172509b665195f900160e9c1d2980f1ed609b4af2869109b20ffc3838b9116422bbc4b98b8884db002c1d38377249e0facc0782db2bf23dac5848b8f074a0e2c2ad826d0fa2195c5ae8f89172109b65ae98fd15dd05e62b982b880e343ec6ab902c801701c4137817904da3f34005903f1d4909be136817900e2495cafc95fb208a5f8c040825f178a1c9a136c07100160b8c137826d23ea02fcb318e6500562eca137c07102f2002c1718c331d4a09b6038800b05c630cc0bc92572bf24114bf1808104be3dac7e0872682f3002c038903707be250c03892572bf25f8c0408179076e097eb008d0482f3002c0388179021e05dcafc81250a8a40dc1ef83d107160b4413783b304be19147b5848704da1cac17f97631b622d72136cf6b171e156c6988e3b17222e4c919970c82f30b94347407180e2002c07f826d17f605e2136c071001603fc666897f07be0f841ec94a3258e0af420281792ea2025c31e82d105ca035413685770be207bc5fc8fd1048630342208a71003a470c72191530db631ca136c00b02f25d44168807101fe0b941ef82bd0c7a33341f083d929464b1c2f98fd112ea087c121d17d22f2162c8ba4179801601c41ef8fa680e329dc0058071076e34dc651407184da328a005c00b00e240c40bc924f23ea406a0bcc0710016090cc60817923ea030a0bcc24302fa002c0bc80710aee54fc4a0847d3182090c1a1838b079e14cca178ec71fee2cf2299c65b26e61a5c5624179848605f4005847d04860f3c299817919d650bc7634533801606c423ec08101060d9a220cc771f8105e68448feb02f2416a157c3ff001214cc15c424380e2101400582430aea15dca9f98c11daa5c4c7b589412c0e406413ccff304cb3c2458442438016090c53b838b079e34c40f58ceb1ed6017c76a424380e2) (ReplayFast.packedGroup 6 0x1bcc1eb823907025e3c4e041f780a20f7c309860d0cf6014400d82e10d2e1a4ca5183dd32fa1bca028c01b0d2e1a4c02886f303ee0d74b1041f79c921a5c34980510de60d740fb40518036184c0289411052e0b842948e3717b23a02028c01b0dde4ef400d8e49054e588400483ff0c3218342428163089a0b8434b8613024e01445068d830af61ccc1bd867b019a0ddc0bb8023095d0dee00d8d830c1a58a41708441015e39a21a8d99b064d0a9e0fb800907fe18640938da32c1e15320fbc6192c9e1532043c217064d006e34b86930dea006c34b86930dea3214043835d249d021e043926e839313bc6e14087990a598430d869b0c1a021c6e3831b06aa0f3c1ed83891ee1021e64281610d2e1a4c378962b06f6598417080090082184c30d869b0c1a4eb41ae960b28563f6c153802506a20e1c0e48fc101fa3b6c2f38de51c8a36dc6fc8e0b1afa10b4b3781f7010d0d46cd9999106a10dee306869324123ae418d871486a347d405f401b86a201f4034801b27a50d4617086970d26625437a42e18a6e049215cc4af0f750726309861b0c1a19eccc8887a813f044c4e94047808e027c32d81c901fa64c431c8a448393027c32d937f013e011c32d9931030301f403d98ea82f32dd43938b32813f027c023801f000a05e417a97db23ea564a0bcc09f008e05e41728ad882f3007c00286b72616027c0be8127008e56340bc83cd2ac607c40c091f5088105e63e48ad90c7651cc4a6978a813f001435b817905ea011c04f9263012e1f240e4975101fa0b8424e41c9808e05e415c810f012e001435b809f05ea498c26c87c92486007ca5d82f706f648f4bcc97b308160d4448a81c886f7007c1f6409f85721514ac6800505ea007c35b857b1a16027c04742b9803e29da0bcc047012e007c00286b702ee5f8c822802505f205e475f41819fc606020bcc4dd142605a40bc426587260e7c5aa4181901e2bfc5808b1501b62c4204fd2630bbe10042bd4047819a007e02381811386007c023800503020c8404f85e900120ffc1d783df181e66545784181803e011c00294a3075e0f744fb409f803e011c309860d07be4b1ca51837a808f007c00283b1008e61a4633841f0aaa39f2023c01f0d2e011c9b980050746184c306809f0cea66e4b1581eb1cad027ecd7801e808f007c306861307a219ea00fc01f0c6e0f4c1ef83dd008e027cb5292c7294663ac13280f7186633344bf94a3258e001418085f1030109962b9971c8303060431e409f808e15d4002801f008e1adc132801f294600141e983df0746027c15881ef04721014774409f803e528c04f800507a60f741ef83a30c6e0ae425089c3064207c43a794a3258e3b044db85f117ea307c5da858b32d5128600286b709b90ae604f8005003e0f4c02383a3199a017c27e8ea701f638ec7d2426582b2142a04fc533003d011e00f83df07a60ae402394a30aee542cc218663013d011e00f83d305720f741ef8005074618dc18092c72946236c71884a12a1a011c4e198eb03e217c431e826505222ff472a8a651d9e0ce49ee4047a94638c496380d90be2011c2fe86711da5128600f82b907a60f7ca518e3111b64b1c1ee800507460ec435b8cd5080a5f8c0f6868f062e057c08784a12e5e12ac2f88ec10e9e09942aa858b083e472a132cb8f04ca4f6a3a7d03b1f36455466491348e5726ccb5047199e06430c124912485730ae4743463da0c240ec8c79155138a44d20c0c18119a50ae600f800507461adc46d82b92fc2137215cc0050746007c46d97e3258e18dcb8a83dd07be0f4c1d886b706021c6461980df09b218f445f850d05721cac9228c6e8e576034207463dafc612ac31e4719800a1adc347c8db09b918f638c868e8be7532c43542afa31216448c740af815e396213cc6a11fc1007e00f86371a5d05e693185428193299419a8fec803f05e400283a32fc20c5c18d82af076218dc35b8301208a1014bf194cb0d3a03242f985750aee1cb4395842b07d6376c00f86391dae09e47078f6b171e0ae4a108b7b032a275a00fc01f0c8509e610d88bf2c9a557200fc3eb057a411416d801f04f2134c7b542799b622a7a00fc01f161109be6808bb0819305e400283a3076209e406490450716156c76b826e84f30324157974104f215ea064c00501921adc0bc83170d3a13f41d8838b0ab609bc13cc00507461adc0bc83170d3a13f4087831b071609e41e88f6b03d634c213cc6b70d3a13f4bf183eb079a197c4b084ab09b103260bc94cb000a0e8c82297e106420c6c1d8838b060215ec245827901920f4469884411e32455c81e909b1f3e4334b70876b2d390326a6590450ab60324137cf6b04dd032626981630bbe36c46fd80c90903350c5b142b99e32455c8e6848123a509e62bd8005074605e42a297e10d6e10041fc85df09b105e66518da71b2a05e465186372d4a0abc00283a30d6e1014b8989d31c3201ecaad85f30aea1cb492282b903da3dac13c41798c6e328c00283a3071618f41e783110e9e34c46ca81eb2e2605e47b5474f800a1adc2bd869d24c655b2393cb4701b62de231ecca31b2a00141d18097080a386473a832a895712ac33e44818076374a157c005074618f4157904525fd0abe31b863d0c2e1844c0491f50c6e18f4a3a86170c22602430e80050d6e386424082af09b9)) (q (ReplayFast.packedGroup 6 0x1b1cc1440a1a8f2028406e45f58bea3634343495da62a2e7a34fc6d10ed50dde1bb857528d90dde1bb869f27e22ac234fc35506ee2b44aee8acf00722aec5638abf096a29ea1bbca2b2bba0d54365895d0d3e289c913940928021a442ad921514ae296452785cf2c02292c2bb837714991a7e4ae8a7105e657741aa83bb14062e9c52c9215311e1a7c5408ad715964e84a639687108e0c0c9f14a0387760bcc50185cf298e0d245148a73b11e2892501d5dd2416295a4aeca712bba0d545018a27077625743d88a3a92bb0eec1128ba7057e25745654a03a44e1a4450193fb145d280ea008a71044a28ccaee8a7114765774380940928022b1c539855b06aa00e425c8a030aee2ad453dc51b238529ce2ad8ac11572280c2bb8aac94e3528451643178da214a448f869b0a2a0c5cb054a638d5e276a30cc56b0a9219e4414450b8c32142a507c75f141d291678491248e2f18cc38547138d661c4c30787172c0214e4c9583b10d661534b8c9257156d246622b891909525d6c8eb92392f952126522884918c2175c6314a4598b6315c62c4237846e3e12521c0e709221fc2506c6a12bb50ad679982b494135fb425249f7984e31745ab40a18142187a4fac6c7145527c651f8a39145a28cc5188a2f1456289c37e85ab0ca208a4318845123be11aa18cc3c70631275e41183cc89331b2424c460dafc61832089c113273a50dca0d49d58da21adc37a83110d3527261ea83db0701271677e83ec80931d1c9de821d009127062d582292b5500260049012808f002402349b780122f4a4ccc0091c6525d60048fe682b700240ad496b8012508a4b0c0092631257e0048ec884c30024130495980124b9a4a6c0091e41250e004986092670024753491580125642131c00904c523b60048e9491c70024c0d48cd801239ea152c0090549232600488e2918f0024a31426b801209aa461c00930651dce004877291830024b9b48bf801258b23cec0090f39220e004924a90fb0024ab4483f80124fa241ac0092095208e004978a901f002492c47d180125e823e6c0092e811efe004947e8f770024b84431380120c4a3d4c00929e91e66004958c8f2f0024aca47878012557a3b5c00927611d3e00488828e8300249314715801221f234ec00912c1187e004861e8d37002434e4697a9963e0209fc13f02d51a4e59982ef16391a3e58792bb167918f65d3972316e518de35b8b2c8c37184430b86748c330e5c1cf8be28c272d2406d8b3484db0f0459a418784da061c57c42fb85f62eaa306c4650a9d17f61728fff12d10cae4b5832a8bbf0e8c4b64533873e14ca2d9c22904462b9a2d8d299146115163a089308a670e5c573450b99fa0e4c603432d865a2ec2267cdf513f2195c58644ab873e2bea0b5c12902d5128659a83c1160d0cc6350989f110a209c37e86470b9e0cc44bd449d8d7a12020b0c00902c251543c34485a64a289a14fd26701f3002407c829e8903191cc384473813a5622200cb8325322dd2061d91d035a2d3a060c0c32f9a01ec060437b88c2600a1bbc451096612621b8cb2d175e0d245a140c1adae030446082b086bf2d4c1de8b3e85f72da42598b78847b118496582fb04790d4e00494da86a31a54772432d96ee2e145898b41016a2e8a024c04927790b861c88fbe8573195c267428385de0a0a086c471021904fe09f8958815302a453d42ad874a0dc200dc14700350a9e07788ec84bb0e9441a415382a63eea0e0c25d03810a5e36687cc800f10dc003428387823392092ce73187d0436076899880a3039c086404b8c66356a00dc1fb06a500060cd80008013006c00483ff1b45006e73e80090c261834092801b0cea0144141401b8036012a141c01b30d2006c24041f788da1322025c44d19f5006e00483ff1b460a0c02a804b1b0601a4011801b0c3207dc74788cd118e230c25884731cd101462368e7080971a4c34b86f5050601ac012804b00360f741ae9613117604ac0284283824a012c34b8693052e0a9c09282970d2e184c30686930de619eccc88282854f047c379429780960f8437786130c1a19d400d800907fe352c564835d2c26303a141c04b02ce06dc0fbc04b0b36317a0eec06b0559012e0ee804b0b6607dc34d8283064e548430d87bb2faa66d2141c28300d60094095804b2a6e07dc14181dd003629ca141c1250a7a012c34b869303ee1bcc092844d057107de17081250dde07dc6f886130c1a19d47418e711cfa163cb0e41f7824a05a434b869300961bbc0ee8e490a76598475e82830012393c7418d7b19c6381a028ce4f1b5e0c24703404b824a14a42d881252fda012c34b869300a21bca0eec00907fe368c0ee86970d264cbc09281dd1c92298c0b1801b089a4f5473e8473118612ba0eec04b0d2e1a4c3798e492d6e4c42025c00907fe368c17081250c26183433d997d2c46085c7248e7d03ba11cc0fb804b1be107de30d860d04fe66545f441ddac224c42028c1250dde184c30686750036352c56793ad262d006e02882e103ba40fc30686130cf60a5c1ae81f700361a5c34d869306a21bca14bc1dd00a20b844e1829683bb006c028816705c253a434d82e1003601440fb8c090b663a5c14b8329065a0d7c0ee429783ee3a5c309860d0cf6014400d82e100120ffc34b861b0d3616cc34981e129463334cbe8a4301ee) (q (ReplayFast.packedGroup 6 0x6947f9819702fe065488f904f09a23bba2eec4fb28bd16ce0a2814b202a15bea658fd68a5f1e647b44513a26601fc2be815902ce057c0b2814101f644d47eb843d12a600f488a90150a1a144c85681230ede1dd43bc877b260220646b3834b26e9048e76681230602447c91d82731541144e0829561060e572a0cecf69011a3f5c01e986708d203ec80a89530a1a44dc0db857d0b3644d421e8051225a14ac289819d222a447c9f783d3215a26cc767830713e514ae0a18105126e04840fa87750ef20c7c6f387f3103244ec89384090bba4d5a046d8672e2a190404b808d2bf6043c4e186b7075e166ca3988a9113d02360af80fb29961e640db90151ed215f400b95fb2e2a619c82286b708d2116c440922105ea166c89998ed226a1eec028912c802f44dc7b49015036e413c0c58109011a447c1ee83d3222a3b3c892837f0f061e043ed87690a92166c899913512a65ac421e80172ac244b489d96d52159144e89b819d07ba447a246cf9f1f1e3e6421b8d84885b19342e78ee730e5109659f81e716210a860da81b3010909ae2b3852e82a7054c13586e30b4e14fcc0780fb02a609ac37186990d22008c01292312f6218542a6817709ba53b403a95fa84d714dc0a986af308209860b084dc82a719f429b8e0d0df104fe238875880e70ce44509602808b259c2d983d507a20f241e383d9057a0ee444e8045054201cc09f826b02a64ef4970860b0e360982135c2bd2ee2578c130c9b91569054e15e8bb719ba04f4214815313be4c1c2d08261137200e44128b0e82a733745db81530d9e0d5435786f5137200e45448ff6827f01141e4889d24ce259c46983d507a20f6415e82e5314604fc212826b091a276c39744258b4214e429a85e684d71abc398413f85ca01cc022896711a60f541ec82bd277a15bc9708645027e2ac42958e40827f2e345908e1b171d01ce022889d07920f1c35b813f00e61b4c3d4879d05f209ac17182df084a04e428944258d6e14ac0948bcc84d73374306842480e704fc022889d12ce16cc46983d507a20f241ec82bd077201cc98385a1007214e429a826b161d01ce93382bd085a0b8cc5180730e631234397caa30afe2e345848b8b13de2e42246c0391d0a367c5b940738d6e1b3c9e2943f00e6533a216c2bd176e33740a98355299e00e45878b9f15ea26ac5d441538a862a8c2bf8b8d16122bbc3d88b8a827f01144b385b307a20f241e382bd07720b94bb895e3156a2adc2998a92808b054cbb583c907a20f5421681530e5a234c53d82e5113a0f1c1ec848d008e04fc397812900891cbeaf18dfb25ee27c209fc6b707a2578c1ea83d9027e12bca2289f0891b0f6454085a6885b054c39688d307aa1cbc4b385b307720b9453d8731000a28a451b8a2531ce28f2130c2f30e022dfc5d08af3164a1b341a486a517720e3480b8e2d22821f8427b886882a71cb4397889d0b66259c46983d507a20f241ec83b915722b040a98b0f04520bcc15e873104c24c1ca1f826b9752179c57a8395104a2e7a130cba7171a4c1c5d486a1172e18acc868a3a82a704f493382f3007260c4246842d19ba0914c51873115760c0435b8a0f159a5114787826b04c202bc0a990cb1c12261c8804abb800a2aec51f4a719eb60cdc79a448d8072179c3989267260e123455f98bf15f1123678693d722ea3dfc72687e317222c245778b6d091a29c2560c72f30292afe1cb839514492ae6397981507a20f245db98a30e5a0f549e2872f113a16cc4b383d9157200e409f8731000a2aec5c88bad16560d246b24abb8c4a289c4468a289573628c3988ba9174e1a845b9855b171a1c1c9fb8b6308b6098473b4ab7944a0e5451f4ab585e63c34991888b156a20945d08ba332e22bca55acb11162665c45704a9f961220945c5489d913a15dc54f4ab18e5e15fa2b7c56f155b14942d04aa3974e2e3c01c857e953f1984b06489d87922274c549266950314e429a84ae92cf259c1ec8a810b462cda540c96707b23a3250acb3304f22cea4b3c3d90ad615d44b38b3d00723dac59b49678e5a234c1ea8a7b0ad60f640238a2a8b670f1c59783d5078e16cc4b38b51277a1b3c01c983092cf234c2d983d50d9e29ea2d9c3c7169e259c17283d507a20f241e383d916a62c042d981e70ca6257c3da92892f1a2d324b3c96707920f1c50a49ef8c4a27ba50ac2bd16a62c045a8862513de2d3a507c20d141d27be4f7987292cf0f1c5a783c9078e2c041e38b530ca6079c1ea83d1078e0f641dc8b55169a5e34427874512be16ccc4782e516322d441a482ef2639234e1e388f307aa0f441e483d9150223bc4698967072e22a24b3c06900da285454f8aa312cd2856034806d142a2a8e359930b23fe0baa54fc22903ce194c4af87b52512246cbc6890e91a70d544918397144e0e5c367822911a61b2c0f3865312be1ed494485c10b8a4f92540c3c9057a23bc54088e49513409c19b90f2950320944894a7ba78a50fc2574915a76a2452538c6fd1df529661d297968f5f18cc38b87af04a9257e1f383ed07724e1a47ac05727911f36a1b980089cf13dc273903a89d346dc274903281331f3431c845b11ea257c04c85732a4d293e01c94ce8cb319645274a578da21a6a527c7011545293631397ea9407191c2e547198d421aecc114687824a541c38c40dd8782) (ReplayFast.packedGroup 6 0x447c026833721be0c141f280fb023604cc0e28325055628a4b658183209d04ce04a9073000240c488a8017202a048c88f804d066e04d2026c105026601343be4123812a41cc00b9015020a00f400094a3016244d41ee83d3222a44947678fe506fe23bc89d87830efa1e043ed877111aa42b409d807902463bbc899809520e60f7400b83d31d9e445480a8105224a0dfc3c187db11aa42b43c087690efa1dc405891351fca44ec01e8149009e10f40769301048206fc09e8f692a92413cb8e95f10cca1184131925c827b25bc143945682771da404a907300024b1ca518017202a02c489a8149009e06dcb51913301be03dc777843d1ed24c044b78241050e06fca2b40b1816244da09ad22d21bd02c6058813b012a0f7483940b1827602548398001223e04d40cf80b0826b04d48998581227204ec04a907302ce00040db903101ee3bbc09e8f68827704d404a907302ce000409d911f036e44cc07b80fb0b023da47779139033e04f62388765145e122c6d685dd090504ee04a907300024b1c09d8135012a41cc00b83d31d9e23bcb798eef226611c45158b310aaa58045a0413b812a41cc00094a2826b44cc04a907302ce00040db8a3501f63bbc238819b16ba3b5c7eb40b1a0623bba04ac00102fe28d46fb9136811b09ec78f40638ee21e346f0405d837e593200bd13302b200040db94cb2e3e0564000807d01ee03ec00b8f691dde1a2c3b28a35146211a423784b9224e28ec32e8ca8802f3da424584931b5a44e4b8385093281001e13d8e0514c1000600b95bb000e0504000813d2029005e003814100024e7480a4007800e41cc0a8800720e6005c89a9137000240542be91330b4604fc27f8eef00ba122c0ae813b2a7e00ccb6f8dac80bb001c839817f226e44cc4d1878b269a15f409f8eef01e254b42974007802e44d40009015000e0a648274007800e05b4add4017800240542b79137002e053c827805d00025c7c80a405d8a32169a00bc11b0afa1dc43c6801720e63fcc0d44017800240540ac857d0ef22064899843d0a3e138c09e40078002543480a400182e215f40009137002e44d42ce819d1fae001c899843d18e2413a020c1890161001e899843d0292413c27184ef225a0104777847f0312022c23880b10eae1d849a688170356130c264912709161e5400383ef2f1244ea020c4ef225a413c07d96f91ed2254c020846908da0232020c4ef225a13c4271843d0292057c02780cb0916517c893805d063e44ec2da90ad008208240fe911521be0c741974041809e05242da8041087a5d7c033933910261fdc36d84c9128e102202ec08303ea108c1f78dca802f06747eb815f226e00048278109226615f42cd9139034e3bbc07d81e1225a018c02e84e3002e0254b6b4017a09e04b47b48953002e131a04ac44507f602542698e8e80c744cc249852e80bb0424b80882f10621dfc3fd8769026a018c02e952d09863da423496d683c30424218848f09f25c0441788310efe1fec52181351ed20174b7b96d6833b00048279137030a050c08491330afa04843b78775269a1d740ce91350b3a10f49af84e309de44b40d5912708da281477780fb2df2254c289852a83575a34a2f8f6912a6122ca96419d828600048278109030a04843bc881b226615f42cd91392aae156427c846908da44b4046c3f9224d0006899812d03563da489b80011fae050c08281f71dde619c289819d11010006910913703563da40009127226615f426991350b3a0234777847100a244b42b3945e835744cc2be87992be25c7404e8eef091624fc23f8fd7028604140d5912d086244dc238819b0986602c09041abae3a127c751400183c23f5c0828143226604b42be820303561e647778001226d06ae096913303c23f5c0a18105040606ac21b857d1ed2254cb69420389165c747b48493227244dc0fb8eef0a2606720fbc19b2a965c120f0c3ff2bf61adc0f091390b3613620f0d133035610dc2be855b1d463da44a984932da506ae234846f30ce3bba0b8d07302a205b48398145226e05fc89989a30f161e142be904f027e3bbc2d181711ed215a4a9f41a788fe062404584712a8202c20a8d04f226e37dc0a84195820a49c20a8c151034e06541a1817f226e06945148a3503c250e480a82551fae5adc4208d9909a61dcc88f98e90a6e42b48938a3f147a1c140d587910ff6388489985a3050a10dc0fb855b0e5a080c6148a40835705fc0d5425582a205fc0ca9439202a16cc89b80130ee21e344d1913283c316cc12a96b71fae0784c96901500261dc43c681a99c4206a212ac1a507d107862718aaf287240520d3d137226a16340bf81a50b4e28d20cac15102fe44dc180924f1fae052c0ca91350b1a06ac3c6878f0ee22084aac9015325a138c28f843d22650656710819509c60544180924f1fae052c01e817f034e1e2c3c8877b10c64054281912d0a5207840fa821d139e44ea0f0cebb02a106560a8992d202a0544180924f1c423f5c0a5817f034e1e343b8955882a306944e281a502fe4f7c0a883ed07160ee40b68a2d080a0bc41b793231116065451f9397146d0656180920b03c228dc93b8a2482a34f7c1dc911502da05fc0d289c507da0e2c0a88a29145a28ac1d783b105e60dbc5128a3f0fc618cc11286830f561a8412b825524da080470e417fa26e)))) (q (q (ReplayFast.packedGroup 6 0x2c241df82291716193c5bd8b370b2e079c3f193231096226414b84ce81df1c7448486d101de1efc5668823079a0b941ae98de81df2c8407789690d3e31a49de40ef86aa2e4451a839d16962e2cc5c86c3161227a443293230ab6222cc89888116b9022600a8b8d171e022405ccd27169502265c48b370112579c5c84089971e022458492bb112a212cbc68b8a811328d4044839d01dd02265c786a3272e22143e394bb16420d241778f47061500565c68a3515de02245a58015171e02e45c8839f0d421c5c44287c7171202545848b370d1a03bea5d8b20812b2bbc51a839f0d42025438b40b98112579c5a5401586aa2e345c48a35002a02345778b91073e02245a589a5110e1d8c07780b916f503be36885290f421a7c3df81150f9a5c4459040b995de28d45c8839f002a02344d2887f23b21abc0448b4b25322db444091e31f962d7405c83530f7e070c5358b20817328d400a808d15de2e441cf89a511121e24353887f23b24a645b691e302da22045ae80ad0346046c0d081a501122d2c35788870ec603bc3198b8b256a0ee405c82db1a2266b2077caef172218cc51a839f002a2c2404680950e1d02e6353863312e616ec59081cb01630e8c17a89ca812b21fc8ec92bb166d00565c48a3515de01341aa808916961c7404a8887110a1d8c40187ab0f8e005459083a305ea0d74a5d83270d3e2c240e580a9044647b45ae401586aa2e443198a35009a241c48181cf209a17143a380a9166e2d7422082ef015a47b43b682530c0e088c1a3801508f102265778a35072602245c4809510fe487cc468b36815302642bd4095a72e2e42046c881088102261aa8d27171d01ce59b81eb2eea2e4a026c399073e2c846898b9080370564a65813905f20ca200bc69109b1000e0018f7300ae3cd4012804d00363dfc0398f43028a063c793942b1c06005a039c0031ee601647ad80571e6a0f841eb80011f0e0ac4784894e803701340018f7307ba006c7a1404d80063dcc0398f7f07ba01347a1407380d60094039812b11760224793407380063dcc02c8f5b00ae3cd418088bd06723e1c1ea83d700023d0c0778145002e06547934017860201ac037806d00d2005ccdd824500063dcc02d8f9500b23d6c18e8073130e3d2200dc0031ee60094b5c8f2703223e7a00bc0171e863a640358025003604ac793818d117601347bf808986124ebc7a4404d80063dcc02c8f5b00ae3cd41e783db1f0e0a9c000401b9d32005c0548f4300063dcc02b8f350602006c18d8f27020a0634938401b80063dcc1ae830100ae3cd400b8f43028a3a6405480591eb63dfc0c988bd11b20ce419d8f8707aa00040fc824b115a09ec0e5831d11a23c9c4a3955126b9005e74c80031ee6016401280171e4e50ac18e831b1e923dfc12883e107ae0004158827b1e1224b200bc0031ee601641ee83e107ae3dfc00082b103323c244594003809a000c79380571e6a006c02c8a711bb2051c7ad81fb1b69000e044801b00b2015c5388f5b03f63cd40a3805b1f2a01a4011850d017e01cc0468783026e000c3a580171c063d0a046c04d00b2015c5388f5b03f63cd40a3969e8113013402c805714e23d6c0fd8f3500b63e542868e99007601cc044987901d600041ef8f7f117a067c7cf40898076013402c805714e23d6c0fd8f35028e143405496a080e710bc2198f8f09a63e6a026c06b004a009c0368301009a3d240ed807304e63dfc182898080e701b41808027009a3d240ed801b00b2015c5388f5b03f63cd40a3805b1f2a3a6401d80891e4e376418287811efe099c00080eb139e58d47d1404d8602013200dc0730eea006c02b8f3500d2008c0468f27060e0c14aac8f491efe48ec74c819b1f3d023600d80898602077200dc0571e6a016c7ca84f91f4213bc7cd84e300b229c47ad81fb028e01ac037850d11363e6421880730fb21dd400d86d70a86166c7668f431e4e380c26987490fde1232039c05b1f2a3e64218805900ae29c444d8f3509f23e842778f9b1eb607ec0a3850d12764c047a1859b132a12dc26084bb131e267472f898a809b01ac0128a06802f005c019d71515b1005e7cc8641320e057c07d81b729963cd42be84d309ae3e6c21e80172bf600cc6388f3a802f057c07d81b709a63e6c20586410172532c79a8127075e01346bb8017208a24fc06983d728e6488452c875f28be3dcc01b8f9514e213bc4c9404d89a63e6c21e815f01f606dc2ce840b09ae532c79a8f3b021203ec0db857d009a08ba019d4cb1e6a138c07d815f025600cc01580bf009a3e8448c84ed09f23e6cb6f8f94809b138c2cd8f9b09b213bc20684271f29005e1ec8d76800302548398017202a02c489a8149009e00040268fd702be270c6198eef01be03dc899803b1ed210f4039911f07ba0f4c88a91251d9e0224afd812b209e00cc0818abd1fca122c6d697792275022618083210e5501ce04a9073000201347eb89c31dde01cc0cf913680e700040589135226628d42c59136809b02548398001016244d400b90150246447c0268eef033228d40468133060a4454c4a922f01be03dc7b4808900e6437c0df96068267046c5148aaf0d62146c51e404d8246447c01e809520e600040589135002e405402790310f324454182804d2276374c4a99132809b025483980012062445400b90150246) (q (ReplayFast.packedGroup 6 0x154002842104ad099eae793fc84c7016c02a84ac849733648e841a98352092c02d80552711095e6cf88f8849706a447c81c580b601546cf41a983520154bcd88f90352159c480824b038a244c48d890f0b92274212ac6d50f7d092e0d4802900de054c29b86af28b506a60d487c8838b07140d4c1a904ae0954454806b00d206dc02341a984ae092c4549393077206a44f688e5009a23bc479822905e62ffc48742578ad60956af788a900b601549c492c307725dc432d824b11f2246c47981a911a61a84472937f0bee23da129c5c52691092eaee892284831924339423380b6016402b8203a01e43f4277910283fb157cbbe895c83ef188cc5041e189ce13a20eec56d1e81076e2b48f40838b01ac034806d00de5b3a0dfc5cf003906ee8c48491230506be02a800300b6015c8dd903d238e418c84d84912a6906ae95d8a268353196c02a806d05b60f2411c41a78aea220434b87a0833b55b426d83f90a1d06563658a848327045c4ec8176832306ec7ce418f8d7656fcac04181b0ee2ea20bfd527094505c644b870c82bb194c36581e72d8a530c20887b5100903963658653077608a417985c3108e213c8f8873f0e8a1f4c4228d9305364a1c19e80e5040a0b349a9952c827f194c09f41518d6e233c34d414f8c8208cc30f4141872e225c52f413f8d96079cacc413d872a23c209dc56b0a9104e632d8834826f023cafd88b4826b3a14ab786f082671184bcd865d11824e12091c5111efa49cc26c40ef81fe0602067c66513f502e610282090cdd0256157908881270e345208a2d0572289a046c52913a9022600f930680e714a401c404d966e00642ad804d146a01cc5c7800501122e4c06d986d16962254a5d884b161261cc5c54089946a00640398005171e2cdc026808916965214a5d8aef161216b45c54089946a006403980050d6e007c0448b09079202340498b912c0248545ae8aef018262da049ca35166e2e3c02686250d420e5c3858885035a2e2a046c08916120f2459b82f3003228d4039801f171e0134334808d17221894350839728ba05b42bb91f5015e4582046c3c9146a006403980050d6e580490a8b5d018248445774089966e0bcc51a801900e6001435b8b8f009a0eec0448b912c0248545ae8d5115dd022631286a1072e4c6c3854073966e0064026835517221894044922900e62c245a5888d1642533c2ba803881130d545c88b370032156c0268a3517261924363872111221cfc0448b4b072e4e5c5c4408986aa2cdc5c986c7146a2e4402686490032156c39088910e7e25f45908895109652ec5848b8b2efe2e22039c6cf009a18943818a3512120f1c4f58b2100e6211c39f94510882606401c87c10ed501ce5c595c10cc22db49148b09003211ac2ba8b7a8033013451a8089172200645a5839700e62c2459b85972646222c0468a6e80e728d40448b9100322d2c1cb804d00e62bbc0498b930c92622c59b409381122e440268a352452521c5c78b370da62e2c046833116f501ce0448b91012a0ebc5c486a700e60f24049407381122e445c486a7146a00645a5839700e6013204acb2101122e443548a3500322d2c1cb804d166e01cc9148971171e0794a238b8a81270b441188a3501122e4400c8b4b072e0134039873b1cf21e6413d401980320e940498b09078a52ec168873b2bfe1e6415694a308bd024e0448b9101262e4c59b8a352576224439f808d28f62e22049c019166e0e940448b91009a28d41e392d129ae2c245c78b8b03ce02344bd401981122e440268a3515de0e7c00c8b93078e535c5c78b8b011a191c2e5897b057a0afc0f28d3d161100660448b9115de02545c78019161202e40498b208173013415f822301122e4451a839f0162072c39187af0f4e1a0459b91d907824a32049c04d2f062e2200cc881146a01340448b9129762c844be888710062bbc5ae8441252a2db43328e91009a28d40448b9129762c844be888710064a5405688890f1220ac44286a9078a0a1c324839f0c4a1bf44838903121226f40b68b37132e068c36382ef034a052c25e811b023a57840d7878b0f1a4d3440080cf0aca138c26592c10032258c27a82708033181430185af0126006204ac04d01122e443248a3515de0e7c1b486250dfa2424350970d0e321c2c1dc808d110e221444488031056209c3c48095161252ec590888116ba02b494a8b6d0cca3a446bc89bd02da265c0d1814b097a06bc3c587e910020f0c2b282ef09ca3f52044d93706aa2e3c04480b917250226359804d146a4854a50960115de2d2c59b940916ba3544584404d802a2e4c5c68a35009a02245a580ef161248a400f94088113196cae095ef07460012026cb8d002a2e4c59b8a3501122bbc026865b1212048c58480ef16960f1cae095ef10aa53ecb9d94b7000a011c52a92c72e2a399c4cf8eaf015a2d72091d22905b62a0ca048005008e0d6424340ef971a2cdc51a808915de013414385972646222c07785c502460af454f4123802a2e4c5c68a3501122bbc026865b07562f1c5c88441134a2e22077cb8d166e28d40448aef009a165c991888b0fc61d8c1dd8369171235cc6898b910d4e1734bf8844107fe6422044cb8d002a294c5c94015971a005404480ef16f6048c4078b6d166e2e2cc5c80b51611048e5a58a3506aa2e441cb80ef3172) (ReplayFast.packedGroup 6 0x28dc0138a410d760864514920b144a073c7448e6f107a14648ec8fd30b39093e1aa8f30843329cc0138a411a260d5451d8a3d1e6252ec5138fb1057e54cc51b405b846a1adc91a83a9049e57f407e821900b614d4a2240a9860601340548a2f124a28da054c0a911010c0e51b8303147602a40138a410b5218ac2a3860f089e185418d8a3d0d765ec451292ef1f624784513431b84c6488a181c0a9146e28e49108a31110228bc2598547089e009c52085c724060c0c51986b70b3d0c0e0138a41244228c44e894f314650296bd185490a8e1a6c052800284c30a842d340a98ab6009c51b826114760c6c0268925272e28bc0548a3d146e18ac3538027148228e43619315112a224c3b188271e7250c436e97a70b6e146418183ff14520b3e35b84d8815302a436882cf0e8d0c6e51b826114760c6c198c26327d50c6e0138a370ab6290451e85690ace28c45199723112a212cc858a3884c3156c353802714824e5c1c58261147a192418d8a29072228b451586c70e422254425833105fa1a6418e8a2f280a013429b9841285622d2198d46b144e5dfc51c431da3ea05d495b80028637156c0138a410c920c6c44a89f50e410c6e2ad86a704c228f41ae86af0ec60c6c29b8a391f52136218dc82b0ec6156c9cb838b04c228f4315804d124a28bc8fa816d14560c6c18e832703965e9c2e38a38863b009c5208d9b157e21bc43e8a26863701340138a310af61f9c169cc010d3d09860138a410d761754c368a2902bb1adc16940e585e60db2013c0e50aee0ddc51f831d1476196c0138a2d02ba0e54bd88a2482bb05745148a2b004e28b41798377147e098451e86a1063628cc08b85c514621bf451c956f0ca2106c54a9171110a0ebc38b8a2482bb28ac1308a3d063628cc08b85c5146263941988878804f28ac18e8a3b0cb6098451e831b1466057408b85c514620ddc51f80272eda28a45128a3906920e6c7bc431d822e1714518831b14660cec42f928906390cee51880e506ee28fc08b85c51e2e0aea130c6af0d9e057408b91f5035e28ec0398261306106be32d863926e606bc471433190960c7643a8a3885c3011433d415d81ca28bc0ae82e0859f1abc9de8161123d05760728a31022e0aec2e2995d1471045e51880e50ab60ddc51f82cf022e28bc18d8a3302ba28f43578d250de2013428c93f70d4e28da0aec55b06ee28fc350815c863715d4072411781ca045c170c5751465045e16780e509c60b8451e86af0de200e43b591f51476045c32d93930c721a72170ca3714620b8402688ab25ee28ea170c56b01c90b3e51886910d9e1b4c5198a3908363ce475a91be82bb15aca5e804c81cb28e4072815d14660b3c36786af256204d496f8a30859f057407293f1059e3ce48ea42cf946628e4518956f25bd057651c8377147e0aa4ad4940b02ba28c451d8a27009a189425a8a2b286a10b451e40e581ca60fc519415d85521b4c97d852529965fe493984da81cb0ddc1708a3b0cb65dc49618a3d0772502416795ef144e28b41148a391456079c51f86a109c61bf444089f1091611840ae84f301c90b86170804d09c600e4185c5a1102204ec30c867909ba0f1ca3795fa85c315749f88a30859f28ac17782f31452535451642bb8ad6013207cc0f90575064e11482e08007000c0c941518006054209bc003026d0b360018a808543000c1504237800608da15cc0030a610abe0018f7a855b000c66542ab8006227a153c00319dd023e001808e8537000c167429780062eca142c0031b9d09ce0018ebc84e3000c1fe4263800614fa12fc0030ded047e001811e84af000c61642338006565a0f4c0031599077600189bc83b7000c33f41d38006074a0e2c003136906f600189908377000c4a541af800623820d4c00310ad065e00196a28173000c98240b380061ef2051c0030bcd0216001854080df000c290406d800612ba035c00308b101a600183b480b7000c9304037800600da02cc0030109015e00188dc80ab01548c68591230d01562c39184804f0e8c0134029a726007c9614027804e196c9bf4027808a196c42a94fb2726028ca3b8edb05ea18e44fe86752eca1e8a012c6a10c4a1c244428827110e20ac42585ab0c8e173c4bd987b0d7a5f5cbfb8023017219b40aa844f2ece20b43cf8289037a07a2011d4530901000e02a805b0006129447c81c50007000c3e48003009a244c13188f9004e24040d4891700b61f12001c55b0006166c0118923016601ac036806900de009c0d4891700725b3c480973111221cfc31286491152016c02a94590a6e246c350970d032e627a011c7130007015c2ad806b00d20094011806d00de05dc0ed856b11f25b3c0148923115206a448b802712025cc4448873f12fa23a4a5d88e500b601542d3823300060a3c14a800107b206ea014c02900de097a02bc06b00d201b403780570ad65b3a02bc0b3004e24040d489170a9a47d422788f72d06244a013c05711f2009c02d80550ace367a02bc1dd004f24bc0d488a900b60094011802700aa015c00f842111ea017c6cf89dc80af138c49a930700ae22a40128023124601340bb8555035d015e98382570d6e06a4454806b00d2016c02c805700da01bc17a85f11186245c491804d1236244c47796cf0c4a155435085bd12f60ce495a42579152016c0128023004e))) (q (ReplayFast.packedGroup 6 0xaac0eb805a81a700340878107011657ec2398f7f01ce30cc2cd9179087a014c81381490afa45f435b804102be013c01d847100a245c499380d308861362069c059084607d424597c6801b041c045917d2bf61adc180804100a6409c03e80df01fe03dc07d80011efe3c0423880d309a6166c8b488db086e1b5c1ae9145028e081400640d380a6409c8bc824300a245c49938426811745f4020805322fe16040458e5d0b3a2dea045c10700863c048bf917d021e57ec2699169086e04347bf80f708e5010e07d809a8083041c020804301160b3cafd408ba0b2014c8138109008245a402191790872138c121822e808701048b4808b09f645c41f884d50e8213f42928053204e25d44768315217e45140a38201020e014c813804f138645d40218f0081171494083808b07323dfa045d17d008245a4c68905922ea11b421b81072bf645fc2718493021a55347809171012e034a020c4d300a601048fd81228083014c81391790292138c083804f02323c0401d808b0afa45d421e80ed1906147c152881f07c24d14000804103fe416442090be8117090c0264041811645d48be847101da010208cc10701f6159c6194107a10245f408c8107009904662c79174820f45d48be85a709a645a423685250a6a420417c857d020e014c813814502320fbc1f891710ad2108a08cc43708061fbcb6c4107a10245fc08380198b460062069c5012f460542029c053023102de2d2801880a7034c0a58053210207acb0296a71fd202dc82c40d380a64204069810722fd07ae0a580532d4e33ca0a5c0d3059245fc0299081029645e42c380188297138c0f580532102140c8b891750756052c7f484d322fa5b948b443ab80a64204069917f22ea162407883ab0a0645c416484e303d628d41d68f7f0fe24db21d6d4cb0f32351a1d5c50322e210c48ba42c980a6034c556411980a6046406985a083d7014c08c848b01a645fc8ba85a5091e0b2208cc0532102034c8bf804d020f160c8be4053a2ea034c8bf805322f2161400c80d30b3a014ea54852501a645fca54850322e245d424784312e3e014c28284e324f6532c08a8fe9007a07ac1ec800101e61e1c8b481190ffe0f5c8a28107029a019a0f5d17f22e245d424791672bae0e0c0f583ab073212921d5cdcd16f20ef45a3439981ee3332164d54f22e1034e47380d2820f45140fd820121e648b485f40d381a6041c104cf0101da45d2083c0d30f32040e7bf80e722e9034e8bc81031e02532c1da90591fd2041c069914502aa0ec4104917100a610ccb3e82050402447c7de90be84130ed482c8107075603ec069914502aa0ec40ac96f9074e1434b3e81f504120c7c8c0410381a645148bc8155076a0ec482c83ab02b20eb48b88509074e5c1cb0281031fd245d41cc846f22d20b24152967c875b034c8a2917902aa10cc01d8053075a4c043ba83b520b25524a658fe8875b0ed482c808b0762034c15283ad22e90ed6b8f83aa81a70eac06294cb076233547d380fb01a640c21d8d4cb1ff50eb66e49168854b451410082a5217d0eae06294cb14ed0e9e21e917485f303c48ba42a5a28a07ec102820921e6447c15291808593014c286968d22e10a9616482a505f2049c19443999c465522037c21300dd086e10d80b8871b0a8cba7437f8d5e23249de43078d5e0c7434d4061853608c43208eeb04fa02ec0ec80588027143c46485148023013c10083071b02004c0308775002236221b6c35d0a6e610435886f92b3a005c0949991042e02e216ac2d50462614a1a9cb2d039e2bea0a9c15331d506be35781af23e90ad611980d105ba497c15a433b8d42146c19d4089811251b219ec8090bd50cee2ae93f6833b1494adb856724421524091819d02ae4e7218dceff2ef90c0e6068a26835305d40d442198cca28720d5c39f0e2d042e78d8546818b28e40138a41035628ec0498a3f015221fc8ec88852566031451e86a1035a28aa062c3030da2009c5208093147e06ac51d80a910fe476495983b9021628944438763043228b40628a29154a28da181c093147e28cc0548027148221fc8ec93150abe013491085b08433009c5208093147e06ac51d8649021628946c58a2a8357009c52081ab144e024c51f80a910fe476410c41ab835628e215fc55f04d7488402641ab812628fc054887f23b2221c425802714824acc1dc82db25de19f450d88b08217024c51f80a910fe47640138a41145606ac0498a3f1456009c52080a910fe476415f8a2d077a57ac51d863b1e62042c11882d5060609ac519938531950afe0498a3f015221fc8ec802714820e9451592bb144e093e1e294bb05a21cec3cc80068217024c51f8027148202a443f91d90216289c10cd2bb1455042e0498a3f004e2904054887f23b228ac95f98b91475024e0138a41057e01340498a31049e289c10c8a2906aa28f467b88950ec620ac9058a25044628dc2d491e908a6042c1ff8a3b321228ba049c09324162892049c21914520cec51682f1004e093c18d80928677009c520824f144e08645148355147a28dc51589452bce28ea18dc55b23f10c0e026802714821584181424f8636009c127431b863628941d6823b078a0b449068e6d0e750c6e10c8a2906aa0e9c1e28a3d285228dc515869514ce4c2c51d4303907e28c215fc355057e577451d42bf947a) (q (ReplayFast.packedGroup 6 0xf6419a811105a2032c18281230286177caff92d72ed25c54571900704a23ada0a1c3e107be044400b8143281248a491386990652051600280c482870f841ef80ed01960c14090811105ae0b445694123ae3e543400d92d72802048658c83bd165904460768111060a032a088c333066a0f7c1f083d90222177caff8bc11b722cb4a7d971f201d04461ef83e107b204841dd811115f904861ef83e107b22c64088ca0f00362992076c0ed0213005c07f897e81f31d7c168820a81db0f647f58fab07c23aca06fc11f0b39034e1ef9215261612fa019c0ed2059005e0d980ff07c20f6406982a10a6a042410d803313be005c9b985e8806703fc06981b302120c7c10d83d9006603e4afd83df025604441c180df0056035401881ed2c160a8429a930707c204840628cc314b630345a08b5516561b1c5ee41219cce2cbc57f8c5d1eea407c82a916322ba45840e4915e823345248c786db232d04261f0940f07b200cc07c95fb07be06cc0958111070603fc06f802b01aa034c01881ed260e00344dc80c505ca0464a5340f981a60a8429a81090c3203e208ccd43003a303207cc0d305420464206810907be4c1c01980df07b200340628fa730ce03e208cc0d3054214d426d410981a60a8429a81b301fe042410d84da821b1a5426f410981a60f7c1ec82a10a6a0424969948082130f641ef80df01a60a8429a84bf0c364b4c1c040d387be4c1c01981b307b20b7c06995fb025604441c1810281a70b7c1ef9307006603fc1ec810301a65c546d54105820a2ca2083c38305fa522207cc21f01f104166dd8bbc820726e400640f9a0b6060c7f540e79e0606647f540a59f7a0c92037c9f7184a32341cb8b2e806701bc01982ce80df0f841ef86b70a6a166c037959d014900ce1ef81b307c200cc051853501ce4b4c19440e781fe06cc10d8033014614d420683d928ee0b941ef9307018a532c1ef80df07c2283c2ce86f907b2003407c856b01cd03e61ef800d07c215ac37c80f9033e062c46b9867020903e681291d281cf039c4d8807081db0cdc87d40e799ae0e5c65c403381fe06cc10d83df260e0f841ec80e709a603b415089fd05ea532c081803301f1040e1ef83d9054227f407f81b31c560f8437c8d9d2292463c81690fb232e355c36d8a8e81db03fc0d9821b07c2039c26986f907be4c1c06f83d919ba1034076959d064e1efc9b981031b36003454d8edd13c9040ea8780f98df2003428588d7033e455c31f91cc81db0f7c98383d9038251bc06281030019039e1ef83e1064a38446e240df81be03b406240df836602cc29a80e701be0b4416d82d707be03fc1f083d90ae2198cc43959d03a648b432181c101f1041683090530db64192076c1b3016614d407383d907be037cbd582d107c20414065850b01da041c0cf818b02120434b8a88d6821b47d4bce41098a6a1adc07f821b09b1041e1ec83df01be5eac07382db05a2019432481050a1606cc059853507c20af48ab91cd0db21b6c11580f0820b06cc059853501fe0f84c2086f90436005a081c53301e3099457c40ed9c7e2f9c1cb8c0a81cf0f7c98340df87be4c1c16883df019626e496b97152bf6034e7d380c481970f7c006408b95e20e4c1cf8cf480cb01941cb8393180501965f0839f19f1018e668818b1aa9017666180c480a717143aa40518d760efc7ac9824809f149409140418da24eea006c00d02061e64104800d801a00f4121400d801a014c813804f0082138c01e8e5d00a245e427791711ff63e9cc3397150c82126a027c03d22f2014c813800d1fd20414117803d074e45e2020c03d22f2014c813800d1fd2041402780412d5a45d2020c053204e00347f48105028604843bc8819007a45e4032852300ba420464f834b228a0f84020405d80a6409c00688cb1fd100f60299027001a3fa4082803b0afa00f484082f92d1e00f4028c00d14ed010600081f9040e07fc879918100ba42fa01ec0c50076166c8bf917502ce15f40299027001a3fa40a1803d009e3fec7d380fb0f32619cb8a8f7f08d209140738939092645c422289bf014607d400097c7058a10fc1479181042243ca01dc0c50076059c0068caf1f4d00ee8ba8053204e00347f48105028642040788a7700c60482006d1750082003482c805101be041c07f800101ee3dfc07d8f010076022c8bc843d0196122c03e849122e2108c01a807b01a65a2c966828703da43ca069c10700a203ec7808041001a416406f80ff000203dc7bf803b011645e421e80cb091612448b8945f22d211bc03e842307de1d9c3f686348197014c81381092a5a1d9c3bf975f2a46081c0fc91712302497c879408b801a4164083805101ee03ec46f8f011efe010426991691b6245f4abe8189091612443ca917107de5b7a028c051020e057c045859b036d022e006854880a345e421e8053204e05240069059020e057c027917d04860144780803b031211c407696e70eb61d84410874d102e07d426480590a3e148c27785e122e2111c8c04051820e057c02886b709ae04ac0158e8f020e057c095802b08b602fa028c2430082041c8bc843d001a41640af8053204e022c095896b0056005c05f84690f323dfc02880cb1bfe45c2045c00d024e47d405f805b805a0a5a006c1072bf6043c35b808b001a30cc2cd80d31e02025cc339715208a) (ReplayFast.packedGroup 6 0x78a00ac0110cfa0e8c1c58105002a047c5a1401587160e8c1d78355002a2d545978b4d0bb21a9c06e401587160e8c1d78287011a00441ae8105079a0fac131866906aa0efc091801502320482091c5d9103904666b586570b8a048c9d081191a56165c2af87e48247195c423928923e2224c2cb8ced1be9048632b83af07460d545978b4115ca0efc025411f8b8a047c42393a11749047e8f8859716ad042687c9123051e3e0a083c0110746223a082c1050242171436792ed24520d5408f8701020e2e6c5a08b13174618b432989c108a215dc5bb4107823e041c013839704c60134082855308d2042208fc10704c601340828121004e154c2e2939307a627b4914835516022d545978b4d0c620464353884710661cfcbd387110396323c2994105824227b408f865b002204149bf8cb4820b27b41aa811f16aa48a4580810704c64e4c1e985c50232211c419873f024604146708cdf0d4e5e9c2aa81cb3246323c5ed4123823e27b45164121820e3ca49c9411f8cb6004408f937f1661047e0838263009a047c114939307720d54179810516ce2d7c353862b321a031208fc10704c64e4c1dc865b24520d540268b0316262bfc58586a70c560bcc013990d044220d208cc5c53279041e0828107023204261aa922913da1b3c9769393077204242b585772ed61dac02682ed023e2c045a28b4f168e2d2419e846a823f1c0408f812116c22c0c5af8b590d96079c11485970c561252090c7010c62048434086a7172a2c2c4538b6e824318c4a7298a5100e08a45868b050bd62c1a08fcb9b16ce2c4c5bb93c70c5a114432c4119820a0d549f58441018904263678b4115fe2cc45978b39045204242a882ba82131a9c31898a505da1daa083c9ed00220d541c5888f1eaa26e2082c6cf035d03b634a8c5481cf1a540e340e1877a2aa206ac065152d034e3528c1c80d301a40d440cb8cb629a2064c3e500160f9a052c62b1bbd02164998e9c80670e94785401b8caa3d2a008c2e905ce004400bc53b0a7a0162008c00b1ed60ba4173804d010a169a005c3d9014a0f7c0068011002e03fc1f092c72946002c1bb8a8b00362a44aff83cb0242035451381ef297e2a3c53a839b148e0b9459e930d037d002e052801707be0f841ec800b293a048406a8004801700cc07f801718660f7c1f0800b064a24f47d3400b814a0f7c0068011001500ce052801707b203fc0db8c3307be003400894fb003600cc005c0e105a2002c073403387be0f6405294fb001a00441f08325065200cc34c80c926e609a459e96091d363aaa00dc0a5002e0f641f080ff036e056461983df001a00441bb801b01963ee408240a587be4c1c06980d507be0f64aff80a502120034008801707c203b4168920f1b7257ec7d88105a29204141828fea81db034c07680d5014a0f7c0068011020e02940088a74820f0e6c52340ed814a004454840d3814a04241ef800d0022005c1f083d901da034c083411196822cbc1ca8ae4820f0c040068a0f020a27dc59783bf15fd041607f9149205a43ec0a381fb069e1f543b88a0b18663faa076c0a507be003400880ca81cf2d0458b8391165d02961ef800d0022005c07f83e107b230cc076810501920b4403780e7014a0442082c0ed01fe005c61983df001a00441f083d912da04141688111020e336c1ce8c74822345247f58305162d041e5e0839d168104161f080ff002e30cc1ef896d01da03e60c3800c81db64ac1f083df01fe005c6198033001a0044c5180e19b4213145e140d587be0f841ec95ff28ee0bd4cc5832681a70b445438a91072a291a065ca8714ea0e4454840339c2200ca064c0c9072e2f5a064cbd5073e32ea049cd6f23290046008815f002e53a2038c0c900e100cec478ad2803708341f0837724561ab416889b8802303b41ef83e107b2024c00d85df2bfe00cc00691491dea40b4038829d1b720a8c07c838505a23e1c86197151e06039cbd680e1002100ceb8f81068037006c16d8017258e00cc06583552619032e00d82d107be032c0888102819700cc00b92c700360b6c986403381fe005c666801b05a20b5c04983df07c20f6437c81191c3e2b4c082401b802e034c00d400b87b20f7c53c979106aa005c07f81b706ee2edcc47800a8037024c1f083d922920f7c006809301da0f7c1f083d90066006c1828b18806703b4182814d0196024c1ec82f301aa048c01981e50ebe36e4861803103720804a44902d023e1dd43bb879b0fb607441ab824501b6285a019c305029a43ec01981fb2e3e416c23187770fb60d5c06d8b2c824748ac01998192a19047e18282bd08c6282c9878bc5072e1f8c17285db1959035604983df07c20f6400d40cb81260f7c1f083d901aa047c06583030037283c00d8032823f005c069d4a30d66034a088c3df07c231e408f86b081ab024c1f083d92291024e1ef80ff07c20f64088809324560034091971f291200ac08a80d5070643a48298f7306d60a54580412387c20444049922b02450486a4f86cf0242276a091cfed2039024e1ef800d05a20b5c1ef83e115a60b4408880ed07c2024c18490b901f25da487480310672522480e4121823e1bca049c2d107be0f841ec80930e3a048457195ff25ae5da4b8a90b904a23be2049c3df05a2005c5969409079648a400280931371044607683df07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x221c415884b0f560e7c59f81bb1622055cc578b651bc610440ca8ba083772cfc0408bad018a012c5c7855503522bdca8b887f243e221c1cf8ba10b56191c0dd8b2929762d4c11298e31f8620ea0ddcba101022eb4062804b171e15540d48af72a2e221c3b1821e835302240628081175a18940258b8f03520f241688941046239e43cc8ba104f626a4323838b075e2d9459484b91a8635320d4cb3f162205045a99485078e0e94a408b290f720e745d0842521e102260448baf018a02045d68b3f03762ca41ce897d110e212c1158b53078e2e8411983a52902483c96881a90f722c442128661032a2dd4a1284971e9d08ce0448baf018a2cfc0dd822b16a60f1c0408bad165225f4443882b00962e3c57b82330da615e4a4381568467012c5c78b830aba47e45ba422b81022eb4594897d110e212c44282ef0d52189437e804b171e050458894870d721b4c5d08b830c8e5fa42798d430b7d06ee59f8089175e012c5c78081175a03142aa86b7045629bc43f921f04660ebc1d18af716a6089441d816d0376230c5c191e30aba2dd2119c081175a03140448baf045f0034115c39f072e6332044c0c501022eb40258b8f011260bc8fb816d17422cfc1158b29045e00341cb8b5329762c446a18d86845f0e2c1d180e116a508ae59f8ba101022eb4062839d12fa3014006888716a61d8c1d28af7043f2a945cc404b843e2ca402581ff175e52ec59f992f162257ac44a884b17325dfc5d0404b96a6087c59486b5175a03141cb800d075e07fc5d78649043e2ca435a8bad16a62bdc1af804a843f02045d680c50602167c4be887f23b207fc5d79221080107fe2b581ff0615086e13489cc84235784680420d81ee5c7474f420980e22cf2102d02f096605e2100c6b72fe907ee2b581fa83ff149401c41fb905215220f7c62504cd06be2058036821307bc084416b82d21bbc6fd4163a8120aa43308461315218340d7960c82af18a458883a116e902262af8b8281035804062808106aa0222040c57d32560202093c3af0019041e29b8f8c820324744e3890a8107040404181991e66055c1ad816a81070bd40cc867d0106040408381990cfa1adc2f7844b09b1020e041807b03fe287a080c2f5033219f40fd81631e660e1c0838f1b0d6e04042a387411bf64884a5d942482030bd40cc867d1e9a07ec0b181ff020e3c6c080854705ea3ccc1c3809709a6058c33e8f1b0d6e1d046fd979b32123ad475881270c7651ca0ffc05904ae021a0fdc199020e0bd433e8a1f1ae107e61ad835900b107be64c8f57051a3d920f6c0eb0595055e17a83872872055c4b64127824e134c13841eba54608ecbdf416185623fbc513410d8da21d1c357869f0a520fe40b0810c83c708cc33e41df840e07e488340199d1a00620eccb3d0bae2ce20eac121167d07462a980c4838f15540624189b10605962ab80c4805b05940164185873e031207cc01f018903a6442889328cd02e6c6c815280df1d8ca2640638772032201fc189030a3ab2019cfef00e22bfa016c00b005a03a4b8a80fb30ce0744019825f0cf900ce1eb83dd005a03a4b8a9867195e03ec0e88641252e091403195fb001603e40cb81c70b3602e40198405013e15ac0ef87a503da01bc01f800d09d629fa0e8c641320d071e3208ec50b3901be037800c81d300b4afd80e880c700b41ee8799200900b60e38799038e03ec031825f01f2065c1ee83d7001600b40e881e32e925f2ca8741d180160f5c0f582b1038e03ec0ec83dd1b5607440ea41eb838e03ec1ee800b1eda581a016c32f038e03ec0ec83dd07ae36ac005802d001a0ac40e8c21f148a3032016c3d7038e03ec031825f01f20744bc7861503be00b474741d181f20d9a031c1d9038e074400583dd01f60f5c6d5800d00c629fa0f1d78f08f90746005867d038e40c4131991a838f03e41b383dd038e07641eb800b03c607ac0ea81d11c0a5454bc7821f1da507aeaf4942a83c70f74005827b03aa07460ec818681f307440ec80f883a30f7400695fb041e085403d83dd07ae3e9c005971530ce5b2c3cc9297046a08c40f140f986c6083c03d83dd07ae002c07c8dab03a259ec00681e39fde303207cc36707ba284407c41d987ba4c1a0eac3dd001907461ee83d70016085410788b103931e9400692791371071e802836700160f5c003835525ae02320e0d5ff03dd010e02181b8837f06e407d8235037e4b2c43d41bf838a06e4c33816701f65e8c13b81bf1d8a01620dfc1d500d106e6713854683670e7400641afa882509403e8e5083534b3ca404199818a062e008800b031606640c581a902c601b42268c970a8d06a60d4800b194506a617482e52f9a48c422e818b2ea20044005854b03330b34023418b8022002c0c585a7008d062e00585a10afe01320c1c0452585056602380c482a300441f5405580aa42148419086829b650c5d5414b9102619c7d34149925654941ff85192e5e01e4b854147a6d20354500814315320e5456e41438d760574c3641238c5e3d9a090c3bd05e61b1c2fa411f8d6e523c35b811f046e049c26e411f8c8209f414081d90176074a08ccf6b0b4e0132040c04d0e261ad46b68ea92e32103c35980810892495c26e410387220032046c3b7020501d68779119051e3dda00ac35d002200541f680c900ea041414383cd05ea) (q (ReplayFast.packedGroup 6 0x64d42b580288067002ca8683dd006500a6014804c81130e7c0064029878e05bc044810b15ca1b3c59f8277167603142aa839f30f62cf4014800c82df022436786d30521042e34c816e81eb0fa4af88fee81130f1c3698691011203d496097a300d2567caff946f021615fcafc8a13194103d618c8089878e03d434c83c701121b3c36992c101f251acaff81f3038e62720dcc1b91389042e1e394a307ba4be4085421f8a36012c38341b9a45601c2044c1b90d9e087c0448144843f1a640b786cf043e51ac0c7421f83721b3c013c01f004d06e6af7869902de5024367818f84a209bc12f82110b5a09f20b7c3c729d9057e1cf80ad1d5d03fe2e7862530e610b40f3884b12f621e42c58f9681130f1ca3783a31e66020c1f080c8810b171c3d99291124901f62aa951680b3016403e815f010a06d42a1408580b203ec269848309aa03fc04489991b62021449988ed001a21dc5258bdb072e087a044c0590dc614dc2698088821707c4038408981fe03ec33e84831b6203141678d5516c5016602c80c480ff166c02dc0890a8d0166619800b00b2166c440405980b2619c05f802b00b50166666859b0216057c666830b0a6a016429b84d3077201fc0b785c5042e063c13d8db110ee2faa0c7c27b0a3200e46d8887717da087c5f886a1031d05be03f816f1aaa3c1c0cf800c82df3334269859b00fe05bc08789bb06d206e4c948c6d22fe08b41cf8bea861701fc66680c9005a14d40fc407f999a166c0b7815f24ae043c03f416f999a166c2a4403f807e05ba184c02d018904ae7d7812a81e314cc07842e18cb60b82182c44d02d20162181c6fd29a1020604093cc82030204080408d810202320c3c081030d0be6040936882230204088408b8102022a032c08100c903c604080f0830302040c042e981020cb216bc0810a150b3e0408440859702044dc42c981023402162c08108f50b0e0408a7e81ab020406a42c1810261da15fc081083d038e04080e28577020461742b38102529a152c08112410a8e040891c853b0204632429781022e12147c08116ed09f60408b1284ef02045a0426f81022eb2133c081176109960408b5484bf02045d142578102314a128c081175109260408c48848702046a9423381020eda117c081165508b60408d16845702045b3421f81022fba108c08115f10816040864283b302045cd41bb8d8e54ea07ad2ff322e15341c4846508ce0bf401b40078e7603d400341ad82be270ca74984c80ff0e8c4dd407980f201fc29c81d28273204409c419b965a0e6c57d4109810209ba021c081001604241e989650086061a048c0812fa5020e1d18082807f00fc7db819b1d85019e413882b109618cc11286830dfa1af42e78a032e5a1274bfb86dd0f660b0416183f5012210cc0aa845500cd06a61b0853d025206a437c832b2d2906a6188835082cb19842bb817712860274bad415d87a600320abc5550e1d052625a898c828f1b0c55293a725e5037e0e787eb0f8e3d72061ce93212102262d18f1b01be325a031c19d16b5009644a86291871008e011804b0d4218940128709110a209c4438763168619ac5ce97870c6e6382012c02502ca2da2012cb430096018c22d8b43009600945ab91f502da2e7406285d70d42189417983970d0637bc11283ff31da2bea035c8af0189018e59680c512fa22144139787173900960628555009a067412a4023804a008a028c39d01890096324866b00961a843128703004a01ac0b2902f1102156c028821118620e2c1a1806280d703142aa8557009a067406283b90c921a84312922100d647d422d8881063a05d42ad94ed2bc20524159406b9a3a2d645ad94bb0ac6647c58d40258c9219ac02586a10c4a51843ef838b004a01ac06281750aaa155c1ce804d033a4884044815d16362c7c58e845b0ac60522044c2551645009602586a100a200940c740518cd2175c0ec80db1699009628c866b0c921f7c44a882b0c4a012c3509461071608b44bc858b057a01340ce92210c2605e41028563004a047c02e40258e0619a44aa8533028e26e2011c02500961a84312870910fe4764ac0986d110a008c028819d009a33dc6e681ad16e1014635086250e1221fc8ec958100a2022494c84a081132ccc95d8b0480a31a84312870910fe4764c36855b2b020ee40ee92c1110a209c37e94bb00a2158c5998693163a3f5427284ed1b7d014641380888047012c35086250e1221fc8ec986d2b022214413802300a252ec15f8089966a2c7cbc38b7c80a3014415f826c80a30afc583402388c2012c35086250e1221fc8ec986d0ab656041dc81dd02da221c4158649033a013401180510b9e61ec2c2822c80a32cec95d8b0c80470134062855b00961a84312870911121e2444288270f8e221c425866b297619940118b3b164a3f541ce85850b0e00340698f3f03420e941248af2804b031402586a10c4a1c2443f91d930da156cac08885110e212c37e808902f2244406188eb165e2cec1cb8051004a199457f4089b0da4a642b08613033a0132025c081175a012c0628089000a007c117804b018a022400f80050ab62e3c0408bad0aaa18945d7800d073e0e5c57b8b5328ee0ee43358a51173102260258b8f01022eb406285550112055c5d7866b135e1a9c5cc415781022eb4062804b171e15540d48af72a2e) (ReplayFast.packedGroup 6 0x8acb8d8297114a076206dc66301b6042c95740db869e228c33180c304a200e41e4857708c2478c39c869102ca05fc08784de81870c5406188810aea0a5c2bb802923ea05b4132834f04ee09f442287e3109611ac12f40c3818a030c06e865b302a0a5c03c804d020a09bc023851b0c1a097c06d842b134e00a206ec0790016528c963810531d5036e2bb81628187196cc0a8079018604140ac40c380f2030c9768105008d030e03c86cf008e058c115804d005212c419e40798ad6016a037c41b0185014600d8267052e00a494c88951096097cc5381d88037036c029806f0c4a19a4014807916fe2df42e3801b272e0e2c0288b1f06da0c2c653814280f3036c014929911221cfc44a884b00a601bc32580dd172a274420d92651a86079435785371ec63ad4062897d164647d445a944500f2043c59c80b51292041c5788d8b29762d32083c2372f3e0a9c030829b064226a206ed8a7272e03141c58669072e25f45a78b2506da095206dc0db170e01bc0148b9d0c4a192c3538ba5314e171c423928910661cfc42f97a72b5e19bc0e58247057a2bec3208a5881b72e1c0148b57018a0e5c5ce9397110e212cc538ba480df01bc5b480c50cd20bec02980290aae18943258669013a221c401882b2e6a19b41ff8b9d0bae041c185409da8f62e72037c06f0052031404e8b5f2532027444a884b314e2d8204ed29911221cfc44a882b1016200c2b186250966653442d84cd149a155c4988413082e081cb9a947b0d42101c42885e280df2d6c01484b3018a155c8e34053805201342bd84b500a62e1c5ec91c880a700a4026855d196d00a6147804f009a049c04e80db16d600a45bc857b135a22042a88b588053036c5b5809d024e01bc027828f0dfa00a401c80dd0d5e48a44f58b05163a245409a86f116662dc40f0805281bb031402780db16d6013404e8669043e2dd4147855510a5036e04e8669009e013414780db034e15d45ba888116b202bc2a88f0516e1036e147809d16f21924011828f013a1894093806f009e013436886af0a520c1c378833716b1035e35b82f50d3e230c011409d82f20274368806f0a524ef4a1a837f0a2a0c1c086409d82f22dd45b9812700de013c026828f05062c7418a8b79018a155400280db1a420e74440888516b21f1c413863116661a4c1a480dd01a63f547888b050396161c2c283c51e5e0774106809d01ae6304730428380de1adc17a88c316662de40378369009e013414798f7018a4aec2aa88910e7e0a0a0bccb7316d6049c0378369009e0134147831516f215ec5ec86c5110203145ac8555031624c431894d910fe0ee48ec890d0c8a195c58298f71e5e01dca9f8ea104ba433c5754127824e0a3a037cb47009e01341478b3300de2de4090c0c501d315541cb812080df0d3c5828b33051e01bc07481278d4e2dba074cb47009e013414781c702e101be5a3822d051d013e0378b73009e07fc5bc404f818a013c093806f01d1049e5b586c500de62cc38e828f16e6189458e86a9073a57842ad88b70045013e03785250ace16840da804916ea013c074c12716e5013e0628567009e14940378b73051e2c74b05897d09b6221c5dd8b6e80df03a42928b6b00de2d64166833116ea1afc29a85390a320a3c0ed8f1b0b8a151c7cb855b0ad6166c439887116f21cfc8ec91dd0e4a0e2c47e406f86622dd4074852516d61afc29a85390a320a3c16681db26fe1714be58f9707fe2dbc43c862b00dd03a60748b590c720cbc0748b5906622dd45bc86bb02f20d54c5e8b0486ab195c390855b0b3905e60748b59051e0cc45ba86a111221cfc0bc838b0b4e031400581ab26fe19f45758c3d2f9505e6448873f051e4e5c5b740e9851e0cc45ba86a106aa2de4599817901d203141e2855712522c121aac1f316660d3c02283c7160a2d1c2b58b710a92151c0b6825331890d3e1e4866301b10a0e1a7828e824f0314141812731ed0a0e147871d0506008a093c649051e2ccc6c58397024e2baa141c28f16664aec448873f050601340628555069f51ec5b7428396660d74a078d7516e103a618f8b7906d20a3c5998b750d4203a4c7b947725762bac448873f03560312074cb75063e2de45998b1d01d22c1495d88930f9e0a0c5b840e996ea2ccc58e83490d260c7c1a780e916e50d3e14798bd31722d645758b6f018a155c4c140e980460a3a06dcb750d42155435d80e90f8e3f3c5b9871d166605e406d834f160a63dc7978b1d2a7e0e7412e8aeb0d1a2dba1a7c6a10d7615541e094d90c562dba076c351089a03b219ed1c7018a22041674339a62a224439f8d2101890bae0c582ea866b0cd45a1855f16690cde2e2832c865f0b840f9432d9a525012195c10b09090ca608595c2864b0e5c006431f878e07ca18cc3d100010c5608595e4835f0ebc32094730a6a14e48fa80613176641cbdd8173035d0c4602281f283df0c4418540d983e6013439986b90da61b3c01480d9061607bc188c251052e0a3c45581d88617012c5d341ef84f62dfc5c08b6b166a2d243288279096a173c07f855103de2c1c5ad8883157d09ee28d827b16e62dc40e3987a84f7146c350827b173e22e45ca427ba89626145cb415980162b0a06cc7370e661b3c0f9815903e61ccc367800b01b108b61cb80c483e715acc9a416fa872577ca1b410b878e))) (q (ReplayFast.packedGroup 6 0x157c36283b90dfe09f432b8729112a224c448884b0f9e097c0488195068213dc43381d880c30094117806104fa005405883af03020c62058c0c5045e018413e8015002600f4059888f018603c4058821304360332061c2df05c6005a059c081045e018413e801504a2013401283b90026002c666800101ee03ec0c081d90c4602cc2e3825e8167389c702807304ce030c01484a90ab6263473b84b9045501860128277050e0aec040804d0772004c0398267018a14a429e853b052e157c05983af00c20abc11582cf034a304cc5c8250816701cc133821101666232018c3a50b3606fa012c0130a6e00c40098119045e036c37780c9074a084437486e30b8a021c14b827700e6099c01283eb199a358c0938f2f03b2070c13e809130ea3b7a093c07304a2014c00080d103010096026807304ce0af400882510c920094bbe411986ba0e8c06440db80e6099c093827d0cae04640098031010e52a414b82770d8e0204026855f0e52225441580db057a0044005825106ea08ac18391f50dce06e206dc1190cfa036a093c0130a6e00c408c8087052e01cc1338013009a157c8ca857b01a2333409382ad07d5046608c80110cf90466128803104ee01cc13383c104fa004c043811901a2049c1568537199a0faa093c363002d0466039805081a30b6406880ce810f14a40094031802614a4040804d010e09f4018834304ca09dc179807304ce0ef436382970abe27fc44987cf0122308a043c03106ba08bc00986e70dda099413b8119010e084208cc01300621bbc132807304ce09dc1de98b905a2036e5fa8250810f01cc13383bd039a0762018c26500e6099c13b83bd002603241c58529052e00c413e8081009a157c04382112eee02ce991889913f2097a043c2d107d633340b392c72946065c6b18bd0810314dc009403185e601cc0dd8266802700c49de803100260ee4039826704ee0ef41e0826504fa08ec04080b31c961a7a040c01300e6099c13b83bd04ca036c1e0827d00620204a3583dd0231020636886950de2145422394328063004c03982670102021c1ae8277077a0f04132827d006204dc96b40b380224b8a018c01300e6099c0438277078209f41de826504760d7411782ef06860ee41c583db074a084435780b304a24b8c0ec9607108600c41ff96b909bd02ce043835d045e09dc039826704be0204026829700260ef413283a50422157c0a381d8810f004c1dc80c901660d44039826704ee0ef41e0826504fa08ec6d98389042260c404395fb2ad9021e37c85c5052e01cc1338081009a157c00983b904be1b0c0a883eb04a20af497986291cb5020600983b900e6020406480b3045e021c0a885a104a202de2b480508167004c0398267074609dc1de8264810f09dc1318251036a002c37c85c506a2004c1dc825f00e6099c1de83c104ca09f411d8db307120844bdf81e510da211c0ec8833154902061ae83090b4d004e00986f906ba031401685a7002609dc37c835d045e0bbc03982670686097c062802d01020a5c04389f911261f3c6118091009a02541e283cf19360992043c55b0abe02da040c7470027004c2f2825103b2188c2e286af287a0944039805104ce5114910822b009a12e46f9401384ee01cc133825f0c9e004c37c83510b8a4ef414b808113f22254448884b23e221d4cce93a100520244059822f05760314c468211046225641d780870bd902ce00993bd052e01cc133825f0df202044fc85c5112a212c43a80290c9e6674048882b0ec6488402680b304a22efc115887d04222a940ec40b3b1720764826821081030a5c03982670abe09ac040401380e6099c12f864f0d860d0c1ae836500ae08bc17781270b8a1b9437594c704fa02cc0a18895109616fc208801282870d94039826704be193c36187290ab622fc37d40b381661714039826704be193c3618297028637d4946808104a2197415a414380e6099c32788951122212c8f88875333a00a40f280d10432033c1088bb904c9049e1ae822f05de0d0c039826704be193c36186ff03b21aac3a38297024e094494685c7112a224c42587cf2a0216fc27b833e824f0d940ed40db84ee01cc13383b9078205bc11d827c818715840a4407380e6212c061825101b6044e13e8277021b097cbbf81d880e7036c13e87e300e6013418f826504ee21140b6813a80e70434061825100e612d401484b904561f8c132845701b609f413b884502da15dc2a7410d8186094403984b5065200a2039c0730ab61f8c06d827d01860944062810d04ca044c14b855d0052049c36791e304de09dc12f816d3101049e91b80288227036c13e82770b2e21141c7816d058e08ba086c0730ab621e408587bf045e220411580c304a2036c13e864d078e573439c826f03de0afc014825f0d4a575440a8a4c80e715f406d827d01860944039826502161efc11780c5078e1ce401480dd04560b3c3d68211074a483c1f1942504be02442d590f51ea6385414940dd8f7e2204183800480e7036c13e82290e0220dc061825100e6164c28c80dd04de347c14b857530fa2204208822b055200a4735860881bb146406e4107822660e206ec6cf0ed61abc08340738186094406e86cf0ed61abc039810785da1bc42e280c304a201cc36780db04fa60c413b83430776531c12f40dd84de21e4061825103a2) (q (ReplayFast.packedGroup 6 0x1347218bcb1a06311c61d995d18c100ce015802f0aee00fc0b381b7008600cc1e983cd043203c401d403382ce00ac0db80f70086001c00582b10065010e015846102ce06dc07b94a303e2491cbac403f805652a40b381b701a203ec0038059007e1974cc894a303e2002c67f8b3d00e20f4c7d3403f8056118446d86af02ce06dc07b805909c2129a019c033019100be01588db02ce06dca51802f007e03dc005832301a252a400380590bbe57340158a091102096c026805700c2010c0348b4316d22e9425c81e71baa4392034c55f16b609b414b8b1f1b222dfa030cb15160e0c6c13e4057829a010c587403f8056236c3578167036e03dc02c802911020b3c6eb8190806302bc610402f8a92059c01581b701ee5f8c50496df010100ae00581670b3606d401785250a6a016406282a100fe00c401f85492f4626ec04d8547005633fc307861d050a085c13f8232807f026c7d340318a4a031402c81b50b3600c404d824a806300bc2928059018a14d41508031327e05740f94031858635fc032402f833a03142cd8059005e092c2cd800b00b200bc01f97a306d2015c018806880af19f467f9928806306d40b3844d1abe0a8410b823e805f002c018859b2dd61e640178a092dbe367c0274007800e166c0da83dd061203140fc852d00b2052c7fd4007800e236c02b80c4800f01ac1ae800707ba059ca74806107ae0d0c01d807b0122021c15494a52a163fba043ccab010d0246a6094a501e9021e0b394e90cfa14645fa8ba71756094432b86a10dc101ee000867d00f6021c5fa8b0e810f1adc6f694c124d20bd43a089b72be25d34040cd9f005101eeaeb82a90da6529427d950b03be0c4c42491cb237e43448838fa30922091c5f2406b805a001c0b394e907ae333407b98c10dda1b9c0b080e714ad001e03583dd02ce53a41eb808100f603dc00382b103820232040c06b07ba059ca7483d70102085410788b103d60722040c2b91d7501ae0b38a9d02ce06dc1eb83dd0e76059ca7482b12802018433e835d001a52ec1ac8519034a03ec08880d505f20b1411c922d17ea3c1c1af866510ee29240cf85950e4d01866a4821d060a1bbc077405b80e6099a02bc35d0059003e198800f244200a2007c19d001e015c03086a100d60314498887f23b25c8c2ad805a80f31a840c4406b8c621a8403c8b8703e6622409d83b902162cd40b68b4905e601aa03cc07910b21a8406289310316221c425867d0b8a21d45d240798d7e18c4350807916ae020458a808702da064c596863108d2024428c85350a72076c2e280c50aae2832048c6b70b4e1364005971927ea19f2043c54d0c1e185433d82cd0016169a040c2db010205b439e408196ae2d0c179808131722552040c3951ea1018e05680c480af0184910819d00ad003e030800f045618e4adb813300af0a5c01481d900e6099c94c88951096642c12f400f80c21a8400780570c7204cc01495b7320e04e45c383ff081a2e74315806305ce0b3413040638cfa17145d287dd0b6d015e0078b690cb607ccc44856b02162cc45a28b610a922aac0b68311079219dc1298b02801f4884007802900ae21fc8ec929900c5015e00786a100ae1c5c574800d074a40aa02bc18515d20b940628397073a2d1402b8b1a801f00a432a86bb0d4218e4adb980d320e54fca2f8d9f0ab61c8444a889311221d8c413873f23ea1034080800f2e2a391c2d3838b059a02e41f6400fb17a14343508669048a0b942fe8405013e000433e81530362515c2e281f5001e1b7c7cb80f3087a05549ca406184de01845b28639027256dc0998baf01021004448873f272e2e62030c06101022ebc043826f16a603142ab81d4810f0204006826f074a0e8c57b8b29018a062c2ab867d0b8a353c5cc408184de02045a980c503160e741cf8b2900ae2bda040c22d04dd0186137988902162d4c1168b3f3112042c5a982f3174215ac13786310a92151c55592ef02da113cb2d8b1080af18ec041825d2fb619ec2fe97cb30cd00f61338657004b00f4012827d00e6099c13b83c100260424108826f0d761f7c44987c7018a015c11781870d1a076202bc00100e6099c009826f0d760e8c17a800d0cfa09342e285b903b100f60cc802584ee063c009c07304ce004c01283b900c20c040588057042202041288649007a0b2c1e2827704fa0604af58223000222541ea800b0f6e02444af408180ae02c40308081004a0ee4039826704ee1b1c043827d0cae02ec39480b3112902ee03983cd009a099c2ad855f038a0a5c1be869e816707643b1805704220184008904d0b8a19f2043c27705de19a410883b900e6099c15182a5050e0f1413280e303b20894bbb985b039e18bc3f187e10ec61eac3e391e9279663fc3b6843b040e0d1ca0f4057802614a402b825f010201340128073052e021c115986b31720ba2043c07304ce0ee42af89f9112a202c2f5802908c2203c4eb40578102013401283b900261464039826704a2021c14b855f00ae08ac25c81d11ab1015e00980b1010200f4030853d0a76028c062838f04ca08d477580bb00ae33341f640b180c2020402680250772004c28c807304ce0e2c29482970d8a157c05883a5018a0994778827d04ee62e412880e102da47d411582cf1ab902c6180804d01620f1411940b184ee0bbc0398267052e) (ReplayFast.packedGroup 6 0x1543068e01258e3242005c881033a60fc005805586d264a405791c88017532c02b819d00aa3804b8f800b0a9d015e4408f808017119c30a861d1102002ca4496ed041a045415b869f07a62a340068e2700c9015667594cb110206741e680570a9e0134233805529125bb408a869f1da62a3202bd4392e3e015a022c2510aaa2f7a021c25117020cec014404185fa1b442b997b725961f5c11e403f803a0f1c62886cf020e15d44bb85170c1a3b2a00cc01907d900d65d58251297664e4347402b874a093a013c3c7003900660648017818a0f4400580191d4a05f40068045002e009c16883cd07a2002c00c8ea5001a05f400b8027031600ac02283b9057a5f6c185902106e254cc591839d03b1009e07e818b008a0f441dc82bd28ea00d41e2838705d60bd43c9401787a2002c00c8ea501fa05f40c5800d07aa004c00b803f04d2009c96b80f0802f0f441ea818719860b7c11a8387002e0d4201fc6af02520c9cace835101da09ca01ac2f901aa0b5ca99808a803300d40c583d1008a002c00c80cd14ee03f404b9751017e41142b482d10cce1f4200cc00b003100d61e8800b14ee01141e883d5001600d401f80cd011e5d4449e83a92bf100fe08783d1001a002c4e98d96806b002c1e880cd07aa5d4449e8097021e05dc1d4812b277a0012015c3d107aa002c80580c4804f084c10d401da726606400e802700722e02013d393004e606400e8b80804f1b3cc43899b003a6064399866103e601340148b7f160e2cd425a8058803b00d436787330cc2007420d8028803b01043679887133600fc01a802b004e1ccc330860b29ae010c00e918321fa0a3414a8001053e3e5200ec0410d9e621c4cd803f006a00ac01398190e66198430b969b2ade04d47f786f9003a1a5400589c90b8e025465f83bb19cd010e2ad84b50086171c59c805983ce440201fc0410d9e621c4cd8035004e60643998661272600fc02f841b1982079c3578059306100fe36798190e66198401f405fa1fa079c59e4041b03200d401386cf310e07cc00180570dda1bbc1b1835d03e201047f7967b0e6619840018e850e661984466802900de045a020c1f33032000c02b86cf06ba1bbc0b487330cc2001c006853b0146061c08b4035b03207cc01a8003008205ac02bc0c9000e0faa020d819006a1b3c3998661272600e469182430a3200ac01394d70ab6262465286a927ee34541218989194a3504667862b111a0c1c5a740358d9e1abc3789831006a00ac0139819310e017c0ad8041051a015c000405f8dd601660ad899b040500d6015802730321b3c3998661310e5a6c215956f006a1be4be28fef00af002c7b5403faade4eac214402b83e60132013c0270d9e07cc01598870e66182c30a8257189a1984620803f10ea211c41994d70ab6106c426880d10b630dc62586a720864e2a01fc5c7189500aec0c802700721b3c399864529ae156cc43802b160200fc02b80591fb2010a02cc4b5053a30641c88fd91a99015ec0c8a4f004d010e25a84990bf221d201fc6cf310e00ac5809819004e1ccc3308645188a00fc5278c10808350748c1403f807200fc36485ab04921894367970f1a7e221c42585bf0d5e2454273403f8b8e310a015c073004e1b3c3998661310e07cc01591c7060e30d2015c5550655009e367988727262c3a008c69507d60d440208002800f066400880070ab60e2c02680270616004c01d8625007e010c42e873f0055010e0088ba51e7a004c31282bd143219ba01fc0270616004c1c580070ab60044026803b0c4a0f6c15e803f110e21fc41591d912f207f498a85c516fe14a437c403f80261894026838b005500ee5cf8bab262a224439f8033a72e2e5a018c62b172d00ae0ab80a8804f001c36b80f88023001c00886d7004d00460038011245203e2008c2bd071600ac008831516222cfc5d0882516a500ae18583d1000e0f6c531904111ce48ac104400787a20e2c00381830e6a1ae4b6694d72bae1c7415e804d0616016c13d8b8114062dfa003c199000e00ac026800b295215fa015c04d000e0f6c1e8800b057a0e2c0158031182e00cc8f14031812609dc59e8b43166a00c431286c51b520902019c38b182e05342c48583006201c41c6803300b6157c14b4033857a0e2c79f86452c1900c613b8b4313c62cd2015d089200641ec19a909c800f002c003804d0a92043c2bf81bd2bf20e8c20240078056001c026402b8016153c23380bd10d60312003c02b001600cc051800b005600cc036800700620e8c814857e80570f6c005802b091100ce293857e80635aac003800b04660da4018804d018a00ccafc857e80670b6c0058da53252017c2bf403184660da4b5583db001603140c58bb724ae3694511992906e2008c017c649004900ae005802b0a9e119c05e85f3018900ae026800b053215fa003c3db2779000e062802b000e236c01794a9006615ec9f3810500721b3c9148797167a039c00183c7060e02bc72140038056236c01780330af61b3c914800727ce1e5c07381050072059c0db80fb01ee528c02c800b000607a4018803b015e39dc569403b961e2d4403a839700e500c635783d31441000e01588db005e00cc2bd8105245200e433886cf000e4f9c3cb80e7167a171435794a902ce06dc07d80f700b2002c17f82b31c6a000c8fa803107a6)))) (q (q (ReplayFast.packedGroup 6 0x134009802b018a348443f91d925761b1c44287cf073a00bc35492c50e4a51f495980290ab6157c23091e3161a0f140068379011e0bbc00481e518460d245bf869f174100ae0268013038e004c0158afd162e4aec448873f28f62c8a015c0310026017401880c50056061a018c01316461a9c0188b192f9e2c5a018c013009a2c8c353862b006200a467486c7162d00c6026801316464e5c43f91d900622ca401e86a70c560344592864f262a35842ad8049163d00f657e8013162e4aec448873f272e2c8a018c04d002603142aa8b1716462684592402f838e004a016c23100a100964ad84b107fe5f042cc4013804a004c018402583b200b401e822f06d20aec13b8025045600bc44a884b002609bcbc6825e807b09dc012822b005a00bc4498827002609bcc7281d90b92097a017c05b257609f411d807a805b00941158ca7004a08ac02d864904ee1b1c0398721005a00bc0ce803e805f09dc1d1822f05de0e94108838b018a03740ec86911ebd00b6012822b005e00b418e946a805f016c32482770d8e1c8444a884b0056044a016c02f00b5009602d8073007a192401680250ab601140ce80b6804b07740e283c5074a0092022c469018a0b3c01e804d097200b4313805b04ee1b1c95f8241112a0af44018045074a084416080ad191608ec1e2847908ee00a4060838903ba645c22783ff014e033c17e849f04e10116026805b007a09dc25c86c70c4e090401692d704fa0b04bed8045045d00b601e805b04ee1b1c016802b04fa0f04c12889510960432022c27700b60f0436398251126209c009826f2f0e0762016c02d018a016c01e8649004a0034a5d8186805b03140b98469074a0e8c10897b3015a004c11780c504ee09bc1a48ef92d7200b4651403d802611a40ec803d0bfe1144014804500d203141088025015a52ec1e2822f024a0ecc69a403d83b218b4234827700b600f430586110082084405883b9078251bc13e822f024a01fc0e7950700c63b62058c03d0082084430581d90b52023c1b4805b04ee1b1c8f0827d05760f14343807e807b07642d4808f0002016c13b86c70dfe01cc036827d0cae0f0401e9825074a08d41409797112a59ec3af882d05160a247ad4051907e00a201fd22100a1003e334803e8007003c00140af8cd2087a054d8b900050296334827a81470b8400140838106000a04fc1ad0005026e0f18002813304140014015802a000a04bc0cb0005025616a8002812702640014091a5c6000a047c199000500260048002808f011c001408b9e66000a043d2c300050206cbd800280ff3cbc001407b92c2000a03cc94d000501d616e800280e325a4001406f978e000a036d2ef000501ae4ab800280d3203c0014065abea000a02fd5a9000501669f9800280af4bb400140558e9e000a027c65f0005011632e80028087196c00140418c76000a01dc639000500d63348204806719f400140278d421aa45944017804e005c18f810b078e051439a40318592016a00cc6af062d002e37e91ef0ea621fa001c003009a00cc128800b1102000c00c80c5000a155406e810b006900665a880c50016220400182510066007c192400b8032000c1288033174e1a840058b3d0082010c062804500621c24442887f104e487c5c08b510e0e00ec53e82f3072e62a40b6883b06de18041998b9f28922e5a021c0410066408a020c01904a200cc5d386a100162cf40188041018a1554384888510fe209c8ec8b811756297434794bb164d01060188329007700cc5d3800b00862d8a018c003009900660188250802f042c3df4003818a006418f8369325248841288033174e1a84005804f17022eac03c863d16c6224418e873f172e06ac9cb8af507160e74a768b27002e047c00181ae803300cc8118251001600ec2b58547089e04ec0b68b3d14da0c44a04804100320e2c5a88b63173e2c3c17986312cb500661288e2700322bd45a88b9f161e0d0c09e40418cf2000c0fd403b827629b42b598670b4500ce019800b167a09445c080271756031401d94bb161e0f045cf80b50052488402685552a3e2e5a01dcb2704a203141ce802706d264a401d403380822cf4914801d002e0ee4367800b04a22d44587876b045201541a8800307da0e2c0729323111600ca02ac25106ba0f3c0818b268083002c59e825119d601045c08bab16a2488429b88b50d9a0bccc9f98b3009e046c39488951126212c3e3805706860d7402a8b2680af503c2e28875173d01563548391061901065a88bab009a2cf4090825080172cf4c1f800b0082015418e80c5033a1a7c12891f502ea05cc22d857301ba007c002869109fa141c006946b05562e7c2f4839f0cce0bdc0a78f2d0aaa2fda02ac00b0ae660fc0ce8055174e015c02280350009015e1288aa715b628d44f08ab280ab1b443df800b0ae6156cc1f825114762eac5b18b2731661b1c31886a9323d010659e8041307e2eaa020c0410a521b4435786f10b8a60fc675800b0ab6094441c8891014a2e5a020d83f2045002ec1f8041204660fc0208ceb00162e7c8fb86d10d5e1dac29487a1118a1bc4176812d282e10442e2813f06f62184635404180162204c1f80550da201043b5405586d264a45cf8251174e1a845d580c516c6151498a400b910260fc0ce800b0a520154811400b833a2204c1f800b0f42) (q (ReplayFast.packedGroup 6 0xe2c0008b2d0d520134062855502e22c541188d2111121d0c4438803000e0bbc4418b690c62007c15b83b9079e5174c5280a90c02181c01184b9065a11e42e2817b32661be200fc00916d22d0c00983a516ae0e2c0008b2d0d520134062855502e22c54690888710561e6404a84b9173a07dc5d24015802600240008031165900060008021011e00240268013003e2d5ca5d8b15002a2ebc33586a1005e00ac4428827005a0d0c36f85c5006500b60048001003e2d5c01085df0746023c00480130106003404580c5013e12aa015c09d0025007e004800116860084047804d002603142aa8397001a0ebc57d8633044a545c0a0888710fe2c54401921f01ca20ec1dc816d0056183c01d924516d2153c79b801f093e01d40d4809a8057008403640018042010cc0a802b0042005c02680130dfa4fc4014834f005a000431894b108a20cec4438b4916fe306c583400180520d3c02180d9077200b4360808f0002005c0098035169223ec47f8b7f16b62c1c1798651007601bc0f380a10b8a55bcc3a85c11eb6531c87e8847018e0d2c1a684151f164e5201ac51b006a2d844c28b5e806b00ec051402d8132005c0098b5317062e84588846b108e47c411685968057008404c808f009a004c59d8b3f0d4200b401a8b3500564cd4014887300b21cfca588b30806b00840219814805b172459c402b8026026459f86a10086023c19d8b311fba01ba010c04d00260084025802b005a331401a93f1014a2cd201ac02d0042012c662802b0026013401a80af006e071c7d940378026012c44288271a863e5a01ac04b198a005c00986a10c4a2d2447d88ff16fe0bcc32380ff0b9e0314583832d0aaa0e5c52f834f16b609e4443888510fe21f40338aec805b00ac00b82008057004c011802180120084527804d018a00ac5ab80130aaa027443f921f072e2d0c5d2802d075e2bec112883b02da47d45b48085173900b60048021149e03140158b57064a004a015c0090042293c5a18b870d9a013400994bb162a00bc04e8ba5110e079c425929f1739008602680130c4a00240078747018a17142aa809d110e20ac3f3803c80130084009822d002600243128021009a1c7401580230e8e03142e280e914be221c4158bbf0fce2cc4c8a8028805701340098021001200ac00980c501d22cd2015c1c713c5002601580210012013401a94d30e3a19ac1b48013167218ac353802d022233a401e402d80261c74a69866b008200b201ac02b00420134009803500822cd4362802d845a004c59c86a70c562074674802d15fd00d6026802106d200ac0098b3502222b9459c86c50abe048c3278b3a8057008402681210025008600486b7009a004c38e802b05ea0e8c01792c9018a00d401f8021002a4aec448873f28f601f45cc8af129625f6c03881d716be05cc12a803711021d04a474021809a002401583a3006a1efc35c80c5005e52ec0098b0b28f621fc8ec802100d20224570403f806a1efc35c802f2976004c57f8015167e2ce41d1808f05ea18aca3d888510fe16e48ec85c5304a0204ada4035805e004c06b8035166a26b43538b38806b031438e94bb0026035c03087bf0d7200bc38e8013257622544258911078251f4353868511261f3c3db876316fa04045ca855f1b0e079c0ca85d306821064277812f0262089c6ac402b809a004c38e8b2f0d8e00ac3128649004603142aa80350e8e17145a686a7135e0cb42ad8881168900d60098555169226b43538b4c805701340048013006a0d749de8b4f1692157c0e3802a806b01340048b53006a031401f8b4508b6220402394a300ca33340e9403f8026278401ed1fb005100d60268013038e01345a4855f169e00ae009931511221cfca3d8b4c801300240468013009a071c01a80130056013419c804d0ab6158401491e302da01342b080290abe00d4004803d23f62d2201ec013005601340628d2110fe487c8ec8885110e00246618561005211842ad86c30b561aa437e8c0505e261241b98869044217ec3038079110201341228013166220ac401864f09720dd45df808508f211d410385d101d60fcc3fa8406806b0024009802b169e301459d403183660312004c013005603141ce8009074a0032010c71d0052550cc374009802600ac02680c51a42221c3b18009006215840148035007a2bfc57282230126008201ac04d00620024009802b018a34844438763006a00f65728b3b154a2ce201ac561005208ec23088c70ab60f140ee816d0c4200bc03d8ae51662004c69088890f12221c401839d015a06842c484790c0e00860098ae51662008459c4031802600ac02680c51a4221fc8ec931516760026009802b009a0314690887f23b20e7435486c72576002401a8905262a1c8432a8029161a08ec0688055006100d6026801300560314690887f23b24aec17788850f8e221c3b1839d005e157c01a8ae1160e2c2c3468983209a2c441a182d2806b01342b0802908c200241dc855b03ba05b438f855f002600ac0628d2110fe476495d86c711121e24442888710960e74017823b118e00f41818035011e02440f285c310da10d41fb841d0ff21ff43a887c30002047410381ed034500f62b0802901a20ee42ad81dd02ea199438a8461118e08ec0188035910200d2018c3b9011e01ec048820b16c22e543448af28013) (ReplayFast.packedGroup 4 0x221c1e7882b1f921be2003c009168600045968013002a066c57d91ef110a1f1c00381cb01a62ebc17780130d521abc06f8b9c800f004c0008009002a2bec5a1804d018a15540038469002202ac5ce8013165a2bec8f788850f8e221c3b1819b05de1aa449385a9209a1a341a9898312e62ebc3e58345068e0ffc21d8dcb02365a5c1f9800b170d004602680130aaa00245968afb23de22143e388870f56066c1778b9d0d1a0d4c4b98259175e1f2c1ff822502362d5c4f38306800f03140008009002a2bec5b480ad000e5ecc76c83531739001e062801300020024596801515f647bc4438b690f5600640108b15078a0314009800100122cb400a8afb23de221c401804d16d23cdc3d584610a9e00140108b150cca006411d8b43322e007c00380772c0e00441c440218a3a2e7200fd1f72b8a4b5ca5b838514aa057a00cc001011a005600a800100122cb45a182ef00261aa4026838b074a2d5c06285551a4205c4443888511122c5440187c70e8608c400f81cb04ea034c187883f175e046c01486af00322da43189219031a009200cc231107e0e94035845b23ea014cbf189510031007e009800100122cb402680c51a42221c4158b43074a2d5c1c586a90aaa05c458a801f009e19940148ba5096a07dc5ce401f80122d0c00983a516ae))) (q (ReplayFast.packedGroup 2 0x12c6a198e4801b004c7d988871096005c58b8b1902e22bf44b881e52ff62c92005c013004e005c04b808700be015ca0485c507721ae4386888510fe209c90f800b1a661b7c99a829106922c7a005c01316522d4ca778b108013013400980070132189400e80170002003c6288039005203146618157001a) (q (ReplayFast.packedGroup 1 0xe0018001800e00140008017011900160038017000201340098009004e03142aa8cc3000a002c025800d0096004c7d98885104e003c9f88a14801f) (ReplayFast.packedGroup 0 0x1000a07fc00140058002004c0018005033a006a002d2210001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38421 : (runProg 6 (evenMask 217) (s38421,get4 s38421 0) p38421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h96 h104 h106 h109 h110 h114 h115 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s38421 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R Z7196 u104 104),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R (R Z4676 u114 114) u115 115),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1718,(R Z5186 u115 115),Z1718,Z1718⟩,⟨(R u53 Z2729 53),(R Z6378 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3874,(R (R Z7452 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1126,(R Z4796 u78 78),Z1126,Z1126⟩,⟨(R (R Z1971 u104 104) u110 110),Z5352,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2914 57),(R (R Z6706 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4088 u15 15) u79 79),(R (R (R Z7622 u64 64) u104 104) u128 128),(R Z384 u104 104)⟩,⟨Z1288,(R (R Z4923 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2223,Z5586,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z657,Z4303,(R (R Z7768 u64 64) u128 128),Z657⟩,⟨(R Z1495 u125 125),(R (R Z5025 u15 15) u79 79),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2456,Z6038,Z2456,Z2456⟩,⟨Z3427,(R Z7005 u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3727,Z7250,(R u65 Z23 65)⟩,⟨Z1023,Z4726,Z1023,Z1023⟩,⟨Z1802,(R Z5218 u91 91),Z1802,Z1802⟩,⟨Z2753,Z6454,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R Z3954 u115 115),Z7491,(R u65 Z214 65)⟩,⟨Z1160,(R Z4842 u78 78),Z1160,Z1160⟩,⟨Z2023,(R Z5406 u114 114),Z2023,Z2023⟩,⟨(R u57 Z2947 57),Z6737,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4115 u15 15) u79 79),(R Z7656 u110 110),(R Z462 u42 42)⟩,⟨Z1331,(R (R Z4945 u15 15) u79 79),Z1331,Z1331⟩,⟨(R Z2266 u42 42),Z5737,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3232 u64 64),Z6892,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z676,(R Z4362 u91 91),(R Z7805 u104 104),Z676⟩,⟨(R Z1526 u32 32),(R (R (R Z5048 u15 15) u79 79) u115 115),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6118,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3501,(R (R Z7035 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R (R Z7292 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),Z5261,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2789 117),Z6542,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4002 u78 78),(R Z7535 u110 110),(R Z279 u78 78)⟩,⟨Z1195,(R Z4885 u78 78),Z1195,Z1195⟩,⟨Z2050,(R Z5460 u91 91),Z2050,Z2050⟩,⟨(R u57 Z3003 57),Z6777,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z546,Z4178,Z7690,Z546⟩,⟨Z1367,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1367,Z1367⟩,⟨Z2287,(R (R Z5853 u114 114) u115 115),Z2287,Z2287⟩,⟨Z3335,(R Z6940 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z843 65),(R Z4490 u114 114),(R Z7835 u104 104),(R u65 Z843 65)⟩,⟨Z1571,Z5072,Z1571,Z1571⟩,⟨Z2635,(R Z6218 u110 110),Z2635,Z2635⟩,⟨Z3548,Z7080,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3829,(R (R Z7391 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1105,(R Z4770 u78 78),Z1105,Z1105⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5303 u115 115),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2846 117),Z6642,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4050 u15 15) u79 79),Z7578,(R u4 Z335 4)⟩,⟨Z1221,(R (R Z4904 u15 15) u79 79),Z1221,Z1221⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z5526 u114 114),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R Z3075 u64 64),(R (R Z6817 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4238,(R Z7735 u104 104),(R u68 Z586 68)⟩,⟨Z1436,(R (R (R Z4997 u15 15) u79 79) u115 115),Z1436,Z1436⟩,⟨Z2409,Z5958,Z2409,Z2409⟩,⟨Z3380,(R Z6976 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z915 u114 114),Z4546,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u96 Z1649 96),Z5111,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2684,Z6302,Z2684,Z2684⟩,⟨Z3593,Z7128,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3683,Z7217,(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R Z4686 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1738 u42 42),Z5191,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2736 53),Z6402,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3878,(R (R Z7460 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1130,(R (R Z4806 u78 78) u91 91),Z1130,Z1130⟩,⟨(R (R Z1976 u104 104) u110 110),Z5366,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2922 57),Z6718,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4096 u15 15) u79 79),Z7633,(R u1 Z398 1)⟩,⟨Z1305,(R (R Z4930 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2233,Z5676,Z2233,Z2233⟩,⟨(R Z3179 u64 64),(R Z6863 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z661,(R Z4322 u91 91),(R (R (R Z7786 u64 64) u104 104) u128 128),Z661⟩,⟨(R Z1499 u125 125),(R (R (R Z5036 u15 15) u79 79) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2463,Z6062,Z2463,Z2463⟩,⟨Z3456,Z7009,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3742,(R Z7259 u104 104),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1816 u115 115),Z5223,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u53 Z2757 53),Z6486,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,(R (R (R Z3976 u15 15) u78 78) u79 79),Z7501,Z228⟩,⟨Z1165,(R Z4846 u78 78),Z1165,Z1165⟩,⟨(R Z2027 u104 104),(R Z5411 u115 115),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z2953 57),(R Z6744 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4120 u15 15) u79 79),(R Z7667 u104 104),(R u106 Z482 106)⟩,⟨Z1337,(R (R Z4949 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u106 Z2271 106),Z5798,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3237,Z6904,Z3237,Z3237⟩⟩,⟨⟨(R Z780 u15 15),(R Z4368 u91 91),(R Z7812 u110 110),(R Z780 u15 15)⟩,⟨Z1531,(R (R Z5052 u15 15) u79 79),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6146 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,(R Z7049 u110 110),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,(R (R Z7331 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R Z4754 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1859 68),Z5266,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),(R Z6554 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4014 u78 78),(R (R Z7551 u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R Z1206 u32 32),(R (R Z4890 u78 78) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2056,(R Z5492 u91 91),Z2056,Z2056⟩,⟨(R u57 Z3013 57),(R Z6787 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4192,(R (R Z7704 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1398,(R (R Z4970 u15 15) u79 79),Z1398,Z1398⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z5858 u114 114),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3351,(R (R Z6958 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z859,Z4505,(R (R (R Z7841 u64 64) u104 104) u128 128),Z859⟩,⟨(R u96 Z1588 96),Z5077,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2668,Z6238,Z2668,Z2668⟩,⟨Z3568,(R Z7089 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R (R Z7410 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1114,(R Z4777 u78 78),Z1114,Z1114⟩,⟨Z1924,Z5308,Z1924,Z1924⟩,⟨Z2859,(R (R Z6658 u104 104) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4060 u15 15) u79 79),(R (R Z7587 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1228 96),(R (R Z4909 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2193,Z5538,Z2193,Z2193⟩,⟨Z3092,(R Z6823 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z592 68),Z4250,(R (R Z7747 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1447,(R (R Z5001 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u109 Z2429 109),Z5974,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3386,(R (R Z6981 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z938,(R Z4598 u114 114),Z938,Z938⟩,⟨(R (R u96 Z1656 96) u128 128),Z5131,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2713 u114 114) u115 115),(R Z6326 u104 104),(R (R Z2713 u114 114) u115 115),(R (R Z2713 u114 114) u115 115)⟩,⟨Z3606,(R (R Z7136 u64 64) u128 128),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,Z7231,(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z4698 u115 115),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z5197,Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R Z6425 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3882,(R (R Z7473 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1137,(R (R Z4811 u78 78) u91 91),Z1137,Z1137⟩,⟨Z1984,Z5371,Z1984,Z1984⟩,⟨(R u121 Z2930 121),Z6722,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4103 u15 15) u79 79) u115 115),(R Z7639 u110 110),(R u65 Z421 65)⟩,⟨Z1315,(R (R Z4934 u15 15) u79 79),Z1315,Z1315⟩,⟨(R Z2237 u105 105),Z5692,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3183,(R Z6871 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z665,(R Z4334 u91 91),(R Z7792 u110 110),Z665⟩,⟨Z1507,(R (R Z5040 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2472,Z6082,Z2472,Z2472⟩,⟨Z3472,(R Z7016 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R Z7274 u110 110),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),Z5233,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),Z6498,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,(R Z3982 u78 78),Z7513,Z250⟩,⟨Z1176,(R (R Z4854 u78 78) u115 115),Z1176,Z1176⟩,⟨Z2032,Z5415,Z2032,Z2032⟩,⟨(R u121 Z2976 121),Z6757,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z509,(R Z4130 u91 91),(R (R Z7674 u104 104) u110 110),Z509⟩,⟨Z1343,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1343,Z1343⟩,⟨Z2276,(R Z5841 u114 114),Z2276,Z2276⟩,⟨(R (R Z3258 u125 125) u128 128),Z6910,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4398 u114 114),(R (R (R Z7822 u64 64) u104 104) u128 128),(R Z784 u32 32)⟩,⟨(R u96 Z1539 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6170,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3536,Z7058,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,Z7343,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R Z4761 u78 78),Z1093,Z1093⟩,⟨(R u53 Z1874 53),Z5295,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2818 53),(R Z6578 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z317,(R (R Z4028 u78 78) u114 114),(R (R Z7566 u64 64) u128 128),Z317⟩,⟨(R u96 Z1210 96),(R (R Z4895 u78 78) u115 115),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2176 106),(R (R Z5502 u91 91) u115 115),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3028 121),Z6796,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4198,(R (R Z7719 u104 104) u110 110),(R u4 Z563 4)⟩,⟨(R Z1416 u32 32),(R (R Z4975 u15 15) u79 79),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2362,(R Z5862 u114 114),Z2362,Z2362⟩,⟨Z3357,Z6964,Z3357,Z3357⟩⟩,⟨⟨Z885,Z4528,(R (R (R Z7850 u64 64) u110 110) u128 128),Z885⟩,⟨(R u96 Z1634 96),Z5086,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2672,Z6258,Z2672,Z2672⟩,⟨Z3577,(R (R Z7106 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3858,(R Z7430 u110 110),(R u68 Z164 68)⟩,⟨Z1118,(R Z4782 u78 78),Z1118,Z1118⟩,⟨Z1939,(R Z5313 u91 91),Z1939,Z1939⟩,⟨Z2882,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4066 u15 15) u79 79),Z7594,(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2199,Z5570,Z2199,Z2199⟩,⟨(R Z3099 u128 128),Z6829,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4266,(R (R Z7753 u64 64) u128 128),(R (R Z621 u15 15) u45 45)⟩,⟨Z1471,(R (R (R Z5007 u15 15) u79 79) u115 115),Z1471,Z1471⟩,⟨Z2435,(R Z6006 u104 104),Z2435,Z2435⟩,⟨Z3413,Z6990,Z3413,Z3413⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z4620,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R u1 Z1663 1),Z5137,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2717 u115 115),(R (R Z6346 u64 64) u128 128),(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3635,(R (R Z7157 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R Z7242 u104 104),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z4708 u115 115),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1779,(R Z5203 u115 115),Z1779,Z1779⟩,⟨(R u117 Z2747 117),(R Z6434 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3886,(R Z7484 u110 110),(R u65 Z207 65)⟩,⟨Z1154,(R Z4823 u78 78),Z1154,Z1154⟩,⟨Z1998,Z5402,Z1998,Z1998⟩,⟨(R u121 Z2938 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4110 u15 15) u79 79),(R Z7646 u104 104),(R Z436 u105 105)⟩,⟨Z1322,(R (R Z4938 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2242,Z5704,Z2242,Z2242⟩,⟨(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R (R Z6880 u64 64) u110 110) u128 128),(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z669,(R (R Z4350 u91 91) u115 115),(R Z7797 u104 104),Z669⟩,⟨Z1517,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1517,Z1517⟩,⟨(R Z2480 u64 64),Z6102,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3491,(R (R (R Z7026 u64 64) u104 104) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R (R (R Z7282 u64 64) u104 104) u128 128),Z35⟩,⟨(R u117 Z1062 117),(R (R (R (R Z4746 u15 15) u78 78) u79 79) u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1833 4),(R Z5252 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2782 117),Z6526,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z264,(R Z3987 u78 78),(R (R Z7521 u64 64) u128 128),Z264⟩,⟨Z1180,(R Z4869 u78 78),Z1180,Z1180⟩,⟨Z2044,(R Z5428 u91 91),Z2044,Z2044⟩,⟨Z2999,Z6768,Z2999,Z2999⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4154,(R (R Z7686 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1358,(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),Z1358,Z1358⟩,⟨(R u106 Z2281 106),(R Z5846 u115 115),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3263 u125 125),Z6923,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z811,Z4418,(R Z7827 u110 110),Z811⟩,⟨Z1553,Z5061,Z1553,Z1553⟩,⟨Z2582,Z6206,Z2582,Z2582⟩,⟨Z3543,Z7070,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R (R Z7361 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z4765 u78 78),Z1101,Z1101⟩,⟨(R u117 Z1903 117),(R Z5299 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2822 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z330,(R Z4040 u78 78),(R Z7574 u110 110),Z330⟩,⟨(R u96 Z1216 96),(R Z4899 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),(R Z5507 u91 91),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨Z3068,(R (R Z6805 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u68 Z577 68),(R Z4230 u114 114),(R (R Z7731 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),(R (R Z4991 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2370 u42 42) u45 45),(R Z5867 u115 115),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3373,Z6969,Z3373,Z3373⟩⟩,⟨⟨Z901,(R Z4536 u115 115),Z901,Z901⟩,⟨(R u96 Z1640 96),(R Z5101 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2678,(R Z6278 u110 110),Z2678,Z2678⟩,⟨Z3585,Z7118,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3862,(R Z7438 u104 104),(R u68 Z168 68)⟩,⟨Z1122,(R Z4790 u78 78),Z1122,Z1122⟩,⟨Z1948,Z5333,Z1948,Z1948⟩,⟨(R Z2908 u104 104),(R Z6690 u110 110),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4080 u15 15) u79 79),Z7602,(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z4919 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z5582,Z2207,Z2207⟩,⟨(R Z3103 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z653,(R Z4294 u115 115),(R (R Z7762 u64 64) u128 128),Z653⟩,⟨Z1479,(R (R Z5011 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2444,(R (R Z6025 u64 64) u128 128),Z2444,Z2444⟩,⟨Z3420,(R Z6997 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z976 4),Z4658,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),Z5176,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),Z6362,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3644,(R (R (R Z7169 u64 64) u110 110) u128 128),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R (R Z7201 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),(R Z4678 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1734 u42 42),Z5188,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2731 53),(R Z6386 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3875,(R Z7455 u104 104),(R u68 Z173 68)⟩,⟨Z1127,(R Z4797 u78 78),Z1127,Z1127⟩,⟨(R (R Z1972 u104 104) u110 110),Z5356,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2916 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z387,(R (R Z4093 u15 15) u79 79),(R (R Z7626 u64 64) u128 128),Z387⟩,⟨Z1299,(R (R Z4925 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2224,Z5654,Z2224,Z2224⟩,⟨Z3158,(R (R Z6855 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z658,Z4306,(R (R Z7781 u64 64) u128 128),Z658⟩,⟨(R Z1496 u125 125),(R (R Z5026 u15 15) u79 79),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2458,Z6046,Z2458,Z2458⟩,⟨Z3428,Z7006,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3729,(R Z7251 u104 104),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z4730,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1813,(R Z5219 u91 91),Z1813,Z1813⟩,⟨(R u53 Z2754 53),Z6466,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3958,Z7492,(R u65 Z218 65)⟩,⟨Z1161,(R (R Z4843 u78 78) u114 114),Z1161,Z1161⟩,⟨(R Z2024 u104 104),(R Z5407 u114 114),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2948 57),Z6738,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4116 u15 15) u79 79),Z7657,(R Z464 u42 42)⟩,⟨Z1334,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1334,Z1334⟩,⟨(R Z2268 u42 42),(R Z5743 u115 115),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3233 u64 64),Z6894,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z677,(R Z4365 u91 91),(R Z7806 u104 104),Z677⟩,⟨(R u96 Z1527 96),(R (R (R Z5049 u15 15) u79 79) u115 115),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6126,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3503,(R (R Z7036 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,Z7295,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z4751 u78 78),Z1070,Z1070⟩,⟨(R u68 Z1848 68),(R Z5262 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2805 u114 114),(R Z6546 u104 104),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4004 u78 78),(R (R Z7538 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1198,(R Z4887 u78 78),Z1198,Z1198⟩,⟨Z2052,(R Z5462 u91 91),Z2052,Z2052⟩,⟨(R u57 Z3010 57),(R (R Z6778 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4182,(R Z7691 u104 104),(R u4 Z548 4)⟩,⟨Z1394,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1394,Z1394⟩,⟨Z2293,(R (R Z5854 u114 114) u115 115),Z2293,Z2293⟩,⟨Z3337,(R (R Z6945 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),(R Z4494 u115 115),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u65 Z845 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5073 u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2639,Z6226,Z2639,Z2639⟩,⟨Z3550,(R (R Z7081 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,(R (R (R Z7394 u64 64) u110 110) u128 128),(R u4 Z156 4)⟩,⟨Z1107,(R Z4772 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1913 117),(R Z5304 u115 115),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2847 117),Z6646,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4054 u15 15) u79 79),Z7581,(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R (R Z4905 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2189,Z5528,Z2189,Z2189⟩,⟨Z3086,Z6818,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z587 68),Z4242,Z7736,(R u68 Z587 68)⟩,⟨(R u96 Z1438 96),(R (R Z4998 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2418,Z5962,Z2418,Z2418⟩,⟨Z3382,(R Z6978 u110 110),Z3382,Z3382⟩⟩,⟨⟨(R Z916 u114 114),Z4550,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 Z1653 96),Z5112,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2690,Z6306,Z2690,Z2690⟩,⟨Z3594,(R Z7131 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3684,Z7220,(R u1 Z10 1)⟩,⟨(R u68 Z999 68),(R Z4690 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z1743 106),Z5192,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2737 117),Z6410,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3879,Z7461,(R u1 Z180 1)⟩,⟨Z1132,(R (R (R Z4808 u78 78) u91 91) u115 115),Z1132,Z1132⟩,⟨Z1977,(R Z5367 u114 114),Z1977,Z1977⟩,⟨(R u57 Z2926 57),Z6719,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7635,(R u1 Z405 1)⟩,⟨Z1310,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1310,Z1310⟩,⟨Z2234,(R Z5687 u114 114),Z2234,Z2234⟩,⟨(R Z3180 u64 64),Z6864,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z662,(R Z4324 u91 91),(R Z7787 u110 110),Z662⟩,⟨Z1500,(R (R (R Z5037 u15 15) u79 79) u115 115),Z1500,Z1500⟩,⟨Z2465,Z6074,Z2465,Z2465⟩,⟨Z3469,(R Z7010 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3749,(R Z7261 u110 110),(R u65 Z28 65)⟩,⟨(R u53 Z1039 53),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1817 u115 115),Z5228,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2758 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z242,(R Z3978 u78 78),Z7510,Z242⟩,⟨Z1166,(R Z4847 u78 78),Z1166,Z1166⟩,⟨(R Z2028 u104 104),Z5412,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z2955 57),Z6746,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4122,Z7668,(R Z487 u78 78)⟩,⟨Z1338,(R (R Z4950 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u106 Z2272 106),(R Z5809 u115 115),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3254,Z6905,Z3254,Z3254⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4374,(R (R (R Z7814 u64 64) u110 110) u128 128),(R (R Z781 u15 15) u32 32)⟩,⟨Z1533,(R (R Z5053 u15 15) u79 79),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6154 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,(R (R Z7052 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3789,Z7334,Z88⟩,⟨Z1090,(R Z4756 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1860 68),(R Z5292 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),Z6562,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4016 u78 78),(R (R (R Z7556 u64 64) u104 104) u128 128),(R Z303 u15 15)⟩,⟨(R Z1207 u32 32),(R (R Z4891 u78 78) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2097 57),(R Z5493 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3014 57),(R Z6789 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4193 u91 91),(R Z7712 u104 104),(R u4 Z557 4)⟩,⟨Z1403,(R (R Z4972 u15 15) u79 79),Z1403,Z1403⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5859 u114 114),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3352,Z6959,Z3352,Z3352⟩⟩,⟨⟨Z864,Z4506,(R (R (R Z7842 u64 64) u104 104) u128 128),Z864⟩,⟨Z1594,Z5081,Z1594,Z1594⟩,⟨Z2669,Z6242,Z2669,Z2669⟩,⟨Z3570,Z7093,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3839,(R (R Z7422 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1115,(R (R Z4778 u78 78) u114 114),Z1115,Z1115⟩,⟨Z1931,Z5309,Z1931,Z1931⟩,⟨Z2878,(R Z6661 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4061 u15 15) u79 79) u91 91),Z7588,(R u4 Z346 4)⟩,⟨Z1231,(R (R Z4910 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2195,Z5540,Z2195,Z2195⟩,⟨Z3093,(R Z6825 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z595,Z4252,(R Z7748 u104 104),Z595⟩,⟨Z1450,(R (R Z5003 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u109 Z2430 109),Z5986,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3388,Z6982,Z3388,Z3388⟩⟩,⟨⟨Z940,Z4606,Z940,Z940⟩,⟨(R (R u96 Z1657 96) u128 128),Z5134,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2714 u114 114) u115 115),Z6330,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3613,(R (R Z7144 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7232 u104 104),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z4702 u115 115),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1770,Z5199,Z1770,Z1770⟩,⟨(R u117 Z2742 117),(R Z6426 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z199,Z3883,(R (R Z7475 u104 104) u110 110),Z199⟩,⟨Z1143,(R Z4819 u78 78),Z1143,Z1143⟩,⟨Z1986,(R Z5397 u114 114),Z1986,Z1986⟩,⟨(R u121 Z2932 121),Z6724,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4104 u15 15) u79 79) u115 115),Z7641,(R u65 Z424 65)⟩,⟨Z1316,(R (R Z4935 u15 15) u79 79),Z1316,Z1316⟩,⟨(R Z2238 u105 105),(R Z5696 u114 114),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R (R Z6873 u64 64) u104 104) u128 128),(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z666,(R Z4336 u91 91),(R (R (R Z7793 u64 64) u110 110) u128 128),Z666⟩,⟨Z1508,(R (R Z5041 u15 15) u79 79),Z1508,Z1508⟩,⟨(R Z2475 u64 64),(R Z6086 u110 110),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3475,(R Z7018 u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R Z7277 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z5234,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),Z6506,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,(R Z3984 u78 78),Z7514,Z251⟩,⟨Z1177,(R Z4855 u78 78),Z1177,Z1177⟩,⟨Z2033,Z5417,Z2033,Z2033⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6758 u104 104),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4134,(R (R (R Z7677 u64 64) u104 104) u128 128),(R Z514 u15 15)⟩,⟨Z1346,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1346,Z1346⟩,⟨Z2278,(R Z5842 u114 114),Z2278,Z2278⟩,⟨(R (R Z3259 u125 125) u128 128),Z6912,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4406,Z7824,(R u96 Z803 96)⟩,⟨(R u96 Z1541 96),Z5057,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6174,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,(R Z7064 u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R (R Z7352 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1097,(R (R Z4762 u78 78) u114 114),Z1097,Z1097⟩,⟨(R u53 Z1877 53),Z5296,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2819 53),Z6594,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z323,(R (R Z4032 u78 78) u115 115),Z7567,Z323⟩,⟨Z1211,(R (R Z4896 u78 78) u115 115),Z1211,Z1211⟩,⟨(R u106 Z2177 106),(R Z5504 u91 91),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3037 121),Z6798,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4206,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u4 Z564 4)⟩,⟨Z1418,(R (R Z4976 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2363,(R Z5864 u115 115),Z2363,Z2363⟩,⟨Z3359,(R Z6965 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z887,(R Z4530 u114 114),(R (R (R Z7851 u64 64) u110 110) u128 128),Z887⟩,⟨(R u96 Z1635 96),Z5087,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2673,Z6266,Z2673,Z2673⟩,⟨Z3579,Z7109,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3859,(R (R Z7433 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1119,(R Z4783 u78 78),Z1119,Z1119⟩,⟨Z1942,(R Z5324 u91 91),Z1942,Z1942⟩,⟨(R Z2883 u64 64),(R Z6674 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4068 u15 15) u79 79),(R (R Z7596 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z4916 u15 15) u79 79) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z5571,Z2200,Z2200⟩,⟨(R Z3100 u128 128),Z6831,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 Z644 109),Z4270,(R (R Z7755 u104 104) u110 110),(R u109 Z644 109)⟩,⟨Z1472,(R (R Z5008 u15 15) u79 79),Z1472,Z1472⟩,⟨(R u109 Z2438 109),Z6010,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3415,(R (R Z6991 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z4650 u114 114),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u1 Z1668 1),Z5146,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2718 u114 114),Z6350,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3637,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,Z7243,(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z4714,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,Z5206,Z1782,Z1782⟩,⟨(R u117 Z2748 117),Z6442,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3914 u91 91),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u65 Z208 65)⟩,⟨Z1155,(R Z4824 u78 78),Z1155,Z1155⟩,⟨Z2014,(R (R Z5403 u114 114) u115 115),Z2014,Z2014⟩,⟨(R u121 Z2943 121),Z6733,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,(R (R Z4112 u15 15) u79 79),Z7649,Z440⟩,⟨Z1326,(R (R Z4940 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2248,Z5721,Z2248,Z2248⟩,⟨(R (R Z3209 u110 110) u125 125),(R (R Z6882 u64 64) u128 128),(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨Z670,(R Z4354 u91 91),Z7800,Z670⟩,⟨Z1518,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1518,Z1518⟩,⟨Z2487,Z6106,Z2487,Z2487⟩,⟨Z3493,(R (R Z7030 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R (R Z7286 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),Z5254,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2783 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z270,(R Z3988 u78 78),Z7522,Z270⟩,⟨Z1181,(R (R Z4871 u78 78) u115 115),Z1181,Z1181⟩,⟨Z2045,(R Z5429 u91 91),Z2045,Z2045⟩,⟨(R u57 Z3000 57),Z6769,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4166 u114 114),(R (R Z7687 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1361,(R (R (R (R Z4961 u15 15) u79 79) u91 91) u115 115),Z1361,Z1361⟩,⟨(R u106 Z2282 106),Z5848,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3317,(R (R Z6931 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4470,(R (R (R Z7829 u64 64) u110 110) u128 128),(R u1 Z814 1)⟩,⟨Z1564,Z5066,Z1564,Z1564⟩,⟨Z2585,(R Z6210 u104 104),Z2585,Z2585⟩,⟨Z3545,Z7071,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R (R Z7369 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1102,(R Z4767 u78 78),Z1102,Z1102⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5300 u114 114),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2834 117),(R Z6630 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4041 u78 78),Z7575,(R Z332 u79 79)⟩,⟨(R u96 Z1217 96),(R Z4900 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z5508 u91 91),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨Z3072,Z6808,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z580 68),(R Z4232 u114 114),(R (R Z7732 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u96 Z1432 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2401,(R Z5868 u115 115),Z2401,Z2401⟩,⟨Z3375,(R (R Z6970 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z911,Z4538,Z911,Z911⟩,⟨(R u96 Z1643 96),Z5103,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2679,Z6286,Z2679,Z2679⟩,⟨Z3586,Z7119,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,(R (R Z7443 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1123,(R Z4792 u78 78),Z1123,Z1123⟩,⟨Z1950,Z5336,Z1950,Z1950⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6694 u110 110),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4085 u15 15) u79 79),(R (R Z7604 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R (R Z4920 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z5583,Z2220,Z2220⟩,⟨(R Z3104 u128 128),Z6839,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z654,(R Z4296 u115 115),(R Z7764 u110 110),Z654⟩,⟨Z1481,(R (R Z5022 u15 15) u79 79),Z1481,Z1481⟩,⟨(R Z2452 u79 79),(R (R Z6026 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3422,Z6998,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z978 4),Z4660,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),Z5177,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),Z6366,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3647,(R (R Z7171 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,Z7205,(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R Z4682 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1735,Z5189,Z1735,Z1735⟩,⟨(R u53 Z2732 53),Z6394,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3876,Z7456,(R u68 Z174 68)⟩,⟨Z1128,(R Z4798 u78 78),Z1128,Z1128⟩,⟨(R Z1973 u104 104),(R Z5357 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2918 57),Z6714,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4094 u15 15) u79 79),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z4926 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2225,Z5660,Z2225,Z2225⟩,⟨Z3177,Z6860,Z3177,Z3177⟩⟩,⟨⟨Z659,Z4309,(R Z7782 u104 104),Z659⟩,⟨(R Z1497 u125 125),(R (R Z5027 u15 15) u79 79),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2459,Z6054,Z2459,Z2459⟩,⟨Z3441,Z7007,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3730,(R Z7253 u110 110),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1814 u115 115),(R Z5220 u91 91),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2755 53),(R Z6470 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3967,(R Z7495 u104 104),(R u65 Z219 65)⟩,⟨Z1162,(R (R Z4844 u78 78) u115 115),Z1162,Z1162⟩,⟨(R Z2025 u104 104),(R Z5408 u115 115),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u57 Z2950 57),Z6740,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4118 u15 15) u79 79),(R (R Z7659 u64 64) u128 128),(R Z466 u42 42)⟩,⟨Z1335,(R (R (R Z4947 u15 15) u79 79) u115 115),Z1335,Z1335⟩,⟨(R u106 Z2269 106),(R Z5745 u115 115),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3234 u64 64),Z6899,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,(R Z4366 u91 91),(R (R (R Z7807 u64 64) u104 104) u128 128),Z758⟩,⟨(R u96 Z1528 96),(R (R (R Z5050 u15 15) u79 79) u115 115),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6130,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3505,Z7038,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R (R Z7306 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z4752 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1853 68),(R Z5263 u115 115),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,Z6550,Z2806,Z2806⟩⟩,⟨⟨Z281,(R Z4006 u78 78),(R Z7540 u104 104),Z281⟩,⟨(R Z1203 u32 32),(R Z4888 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2053,(R (R Z5476 u91 91) u115 115),Z2053,Z2053⟩,⟨(R u57 Z3011 57),Z6781,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4186,(R (R Z7696 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1396,(R (R Z4967 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u109 Z2336 109),(R (R Z5855 u114 114) u115 115),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3339,Z6952,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),Z4498,(R (R Z7837 u104 104) u110 110),(R u65 Z849 65)⟩,⟨(R u96 Z1581 96),Z5074,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2666,(R (R Z6230 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3563,Z7086,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R (R Z7397 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1110,(R Z4773 u78 78),Z1110,Z1110⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5305 u115 115),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2848 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4056 u15 15) u79 79),(R Z7582 u104 104),(R u4 Z340 4)⟩,⟨(R u96 Z1223 96),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2190,Z5535,Z2190,Z2190⟩,⟨Z3087,Z6820,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z589 68),Z4246,Z7739,(R u68 Z589 68)⟩,⟨(R u96 Z1439 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z5966,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3384,Z6979,Z3384,Z3384⟩⟩,⟨⟨Z917,Z4552,Z917,Z917⟩,⟨(R (R u96 Z1654 96) u128 128),Z5113,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2709,Z6310,Z2709,Z2709⟩,⟨Z3596,(R Z7133 u110 110),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3686,(R Z7221 u104 104),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z4692 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1749 106),Z5194,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2738 117),Z6414,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R Z7462 u104 104),(R u1 Z186 1)⟩,⟨Z1134,(R (R Z4809 u78 78) u91 91),Z1134,Z1134⟩,⟨Z1981,(R Z5368 u115 115),Z1981,Z1981⟩,⟨(R u57 Z2927 57),Z6720,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7636,(R u65 Z415 65)⟩,⟨Z1311,(R (R (R Z4932 u15 15) u79 79) u115 115),Z1311,Z1311⟩,⟨Z2235,Z5689,Z2235,Z2235⟩,⟨(R Z3181 u64 64),(R (R Z6868 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z663,(R Z4326 u91 91),Z7788,Z663⟩,⟨Z1505,(R (R Z5038 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2467,(R Z6077 u104 104),Z2467,Z2467⟩,⟨Z3470,Z7013,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R (R Z7264 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,(R Z5229 u114 114),Z1818,Z1818⟩,⟨(R u53 Z2759 53),Z6493,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z248,(R Z3980 u78 78),(R (R Z7511 u64 64) u128 128),Z248⟩,⟨Z1172,(R Z4852 u78 78),Z1172,Z1172⟩,⟨Z2029,Z5413,Z2029,Z2029⟩,⟨(R u121 Z2973 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z493,Z4124,(R (R Z7672 u64 64) u128 128),Z493⟩,⟨Z1339,(R (R Z4951 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2273,(R (R Z5838 u114 114) u115 115),Z2273,Z2273⟩,⟨Z3256,Z6906,Z3256,Z3256⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4378,(R (R Z7817 u64 64) u128 128),(R (R Z782 u15 15) u32 32)⟩,⟨Z1535,(R (R Z5054 u15 15) u79 79),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6162,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3533,Z7056,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3791,(R Z7339 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1091,(R Z4757 u78 78),Z1091,Z1091⟩,⟨(R u68 Z1864 68),(R Z5293 u115 115),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z304,(R Z4024 u78 78),(R (R (R Z7563 u64 64) u110 110) u128 128),Z304⟩,⟨(R Z1208 u32 32),(R (R Z4892 u78 78) u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2099 57),(R (R Z5498 u91 91) u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3015 57),(R (R Z6792 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4194 u91 91),Z7713,(R u4 Z560 4)⟩,⟨Z1404,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1404,Z1404⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5860 u114 114),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3353,Z6960,Z3353,Z3353⟩⟩,⟨⟨Z869,Z4510,(R (R (R Z7845 u64 64) u110 110) u128 128),Z869⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5082 u114 114),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2670,Z6250,Z2670,Z2670⟩,⟨Z3574,(R (R Z7094 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3841,Z7423,(R u68 Z162 68)⟩,⟨Z1116,(R (R Z4779 u78 78) u115 115),Z1116,Z1116⟩,⟨Z1935,Z5311,Z1935,Z1935⟩,⟨(R Z2880 u64 64),(R Z6662 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4062 u15 15) u79 79) u91 91),Z7590,(R u4 Z347 4)⟩,⟨Z1235,(R (R Z4912 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2196,Z5557,Z2196,Z2196⟩,⟨Z3094,Z6827,Z3094,Z3094⟩⟩,⟨⟨Z599,(R Z4254 u91 91),Z7749,Z599⟩,⟨Z1469,(R (R Z5005 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2432,Z5990,Z2432,Z2432⟩,⟨Z3390,Z6985,Z3390,Z3390⟩⟩,⟨⟨(R Z966 u115 115),Z4610,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5135,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2715 u114 114) u115 115),(R Z6334 u110 110),(R (R Z2715 u114 114) u115 115),(R (R Z2715 u114 114) u115 115)⟩,⟨Z3620,(R Z7146 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R (R Z7237 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z4704 u115 115),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1771,Z5201,Z1771,Z1771⟩,⟨(R u117 Z2744 117),(R Z6427 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3884,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u65 Z202 65)⟩,⟨Z1146,(R (R Z4820 u78 78) u114 114),Z1146,Z1146⟩,⟨Z1990,Z5399,Z1990,Z1990⟩,⟨(R u121 Z2934 121),(R Z6725 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4106 u15 15) u79 79),(R (R Z7642 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1317,(R (R Z4936 u15 15) u79 79),Z1317,Z1317⟩,⟨(R Z2239 u105 105),(R Z5698 u115 115),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z667,(R Z4344 u91 91),(R (R Z7795 u64 64) u128 128),Z667⟩,⟨Z1509,(R (R (R (R Z5042 u15 15) u79 79) u114 114) u115 115),Z1509,Z1509⟩,⟨(R Z2477 u64 64),Z6094,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3488,(R (R Z7021 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R Z7278 u104 104),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),Z5247,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),(R Z6510 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z253,(R Z3985 u78 78),(R Z7516 u104 104),Z253⟩,⟨Z1178,(R Z4856 u78 78),Z1178,Z1178⟩,⟨Z2038,(R Z5419 u91 91),Z2038,Z2038⟩,⟨(R u121 Z2979 121),(R Z6760 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4142,(R (R Z7681 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1347,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1347,Z1347⟩,⟨(R u106 Z2279 106),(R Z5843 u115 115),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6916 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4410,Z7825,(R u96 Z804 96)⟩,⟨Z1544,(R Z5058 u91 91),Z1544,Z1544⟩,⟨Z2576,Z6178,Z2576,Z2576⟩,⟨Z3539,Z7066,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,Z7353,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R (R Z4763 u78 78) u115 115),Z1098,Z1098⟩,⟨(R Z1893 u45 45),Z5297,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u53 Z2820 53),(R (R Z6597 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4034 u78 78),Z7571,(R Z328 u79 79)⟩,⟨Z1212,(R (R Z4897 u78 78) u115 115),Z1212,Z1212⟩,⟨(R u106 Z2178 106),(R Z5505 u91 91),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3050 u91 91) u115 115),(R Z6800 u104 104),(R (R Z3050 u91 91) u115 115),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨(R u4 Z566 4),Z4226,(R (R Z7726 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R Z1419 u32 32),(R (R Z4977 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2364,(R Z5865 u115 115),Z2364,Z2364⟩,⟨Z3368,(R Z6967 u110 110),Z3368,Z3368⟩⟩,⟨⟨Z891,(R Z4532 u114 114),(R (R Z7852 u64 64) u128 128),Z891⟩,⟨(R u96 Z1637 96),(R Z5088 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2675,(R Z6270 u104 104),Z2675,Z2675⟩,⟨Z3582,(R Z7114 u110 110),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3860,Z7434,(R u68 Z166 68)⟩,⟨Z1120,(R (R Z4784 u78 78) u91 91),Z1120,Z1120⟩,⟨Z1945,(R Z5326 u91 91),Z1945,Z1945⟩,⟨(R (R Z2906 u104 104) u128 128),Z6682,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4074 u15 15) u79 79),(R Z7599 u104 104),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R Z4917 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2202,(R Z5575 u114 114),Z2202,Z2202⟩,⟨(R Z3101 u128 128),Z6832,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 Z645 109),Z4272,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u109 Z645 109)⟩,⟨Z1473,(R (R Z5009 u15 15) u79 79),Z1473,Z1473⟩,⟨(R u109 Z2439 109),(R Z6014 u110 110),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3417,Z6992,Z3417,Z3417⟩⟩,⟨⟨Z970,(R Z4652 u114 114),Z970,Z970⟩,⟨(R u1 Z1672 1),Z5158,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2721 53),Z6354,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3639,(R (R Z7166 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R (R Z7247 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z4718,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z5207,Z1787,Z1787⟩,⟨(R u117 Z2751 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3930,(R (R Z7487 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1156,(R Z4825 u78 78),Z1156,Z1156⟩,⟨Z2020,(R Z5404 u114 114),Z2020,Z2020⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6734,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z446,(R (R Z4113 u15 15) u79 79),Z7650,Z446⟩,⟨Z1328,(R (R Z4941 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2259,(R Z5733 u115 115),Z2259,Z2259⟩,⟨Z3211,(R (R Z6883 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z671,(R Z4356 u91 91),(R (R Z7802 u64 64) u128 128),Z671⟩,⟨Z1519,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1519,Z1519⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6110,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3495,(R Z7031 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R (R (R Z7289 u64 64) u110 110) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1836 4),Z5256,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2787 117),Z6534,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3992 u78 78) u91 91),(R Z7525 u104 104),(R Z275 u78 78)⟩,⟨Z1182,(R (R Z4883 u78 78) u114 114),Z1182,Z1182⟩,⟨Z2046,(R Z5457 u91 91),Z2046,Z2046⟩,⟨(R u57 Z3001 57),(R Z6773 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4170 u115 115),Z7688,(R (R Z544 u79 79) u91 91)⟩,⟨Z1363,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1363,Z1363⟩,⟨(R u106 Z2284 106),Z5849,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),Z4478,(R (R Z7831 u64 64) u128 128),(R u1 Z823 1)⟩,⟨Z1566,(R Z5067 u114 114),Z1566,Z1566⟩,⟨Z2623,Z6214,Z2623,Z2623⟩,⟨Z3546,Z7072,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3827,(R (R Z7384 u104 104) u110 110),(R u4 Z152 4)⟩,⟨Z1103,(R Z4768 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1907 117),(R Z5301 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2835 117),Z6634,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4042 u78 78),Z7576,(R Z333 u79 79)⟩,⟨Z1218,(R Z4901 u78 78),Z1218,Z1218⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z5521,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R Z3073 u64 64),Z6809,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4234 u115 115),Z7733,(R u68 Z581 68)⟩,⟨(R u96 Z1433 96),(R (R Z4995 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2406,Z5871,Z2406,Z2406⟩,⟨Z3376,Z6971,Z3376,Z3376⟩⟩,⟨⟨(R Z913 u114 114),Z4540,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 Z1644 96),Z5104,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2681,(R (R Z6290 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3589,(R Z7122 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3868,(R Z7449 u110 110),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z4793 u78 78) u114 114),Z1124,Z1124⟩,⟨Z1957,Z5338,Z1957,Z1957⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R (R Z6698 u64 64) u110 110) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4086 u15 15) u79 79),(R (R Z7617 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R (R Z4921 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,Z5584,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6841,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z655,Z4298,(R (R (R Z7765 u64 64) u110 110) u128 128),Z655⟩,⟨Z1485,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1485,Z1485⟩,⟨Z2454,Z6030,Z2454,Z2454⟩,⟨Z3424,Z6999,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z980 4),Z4670,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1706 u105 105),(R Z5179 u114 114),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2726 53),Z6370,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3649,(R (R Z7172 u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R (R Z7214 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R Z4683 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1736 u42 42),Z5190,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2735 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z175,Z3877,Z7458,Z175⟩,⟨Z1129,(R (R Z4799 u78 78) u91 91),Z1129,Z1129⟩,⟨(R (R Z1974 u104 104) u110 110),Z5359,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2920 57),Z6716,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4095 u15 15) u79 79),(R (R Z7632 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1302,(R (R Z4928 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2232,Z5662,Z2232,Z2232⟩,⟨Z3178,(R (R Z6862 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z660,(R Z4314 u91 91),(R Z7784 u104 104),Z660⟩,⟨(R Z1498 u125 125),(R (R Z5028 u15 15) u79 79),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2461,Z6058,Z2461,Z2461⟩,⟨Z3446,(R (R Z7008 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,(R (R Z7256 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1815 u115 115),(R Z5221 u91 91),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2756 53),(R Z6478 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,(R (R (R Z3973 u15 15) u78 78) u79 79),(R (R Z7500 u64 64) u128 128),Z225⟩,⟨Z1163,(R Z4845 u78 78),Z1163,Z1163⟩,⟨(R Z2026 u104 104),(R Z5409 u115 115),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2951 57),(R Z6742 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4119 u15 15) u79 79),(R (R Z7666 u64 64) u128 128),(R u106 Z476 106)⟩,⟨Z1336,(R (R Z4948 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u106 Z2270 106),Z5749,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3235 u64 64),(R (R Z6900 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4367 u91 91),Z7810,(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1530 96),(R (R Z5051 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6142,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3527,Z7042,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3786,Z7323,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,(R (R Z4753 u78 78) u91 91),Z1087,Z1087⟩,⟨(R u68 Z1854 68),Z5264,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),(R Z6553 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z291,(R Z4008 u78 78),(R (R Z7545 u64 64) u128 128),Z291⟩,⟨Z1205,(R (R (R Z4889 u78 78) u114 114) u115 115),Z1205,Z1205⟩,⟨Z2055,(R Z5490 u91 91),Z2055,Z2055⟩,⟨(R u57 Z3012 57),Z6783,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4190,(R Z7699 u104 104),(R u4 Z554 4)⟩,⟨Z1397,(R (R Z4968 u15 15) u79 79),Z1397,Z1397⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R Z5856 u114 114) u115 115),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3341,Z6957,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),Z4502,(R (R (R (R Z7839 u64 64) u104 104) u110 110) u128 128),(R u65 Z851 65)⟩,⟨(R u96 Z1583 96),Z5076,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2667,Z6234,Z2667,Z2667⟩,⟨Z3566,Z7087,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R Z7405 u104 104),(R u4 Z158 4)⟩,⟨Z1113,(R Z4775 u78 78),Z1113,Z1113⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5306 u115 115),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R Z2857 u115 115),(R Z6654 u104 104),(R Z2857 u115 115),(R Z2857 u115 115)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4058 u15 15) u79 79),Z7586,(R u4 Z341 4)⟩,⟨(R u96 Z1226 96),(R (R Z4907 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2191,(R Z5536 u114 114),Z2191,Z2191⟩,⟨Z3088,Z6822,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z590 68),Z4248,(R (R Z7740 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R Z1444 u91 91),(R (R Z5000 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u109 Z2428 109),Z5970,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3385,Z6980,Z3385,Z3385⟩⟩,⟨⟨Z935,Z4596,Z935,Z935⟩,⟨(R (R u96 Z1655 96) u128 128),Z5114,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2710,Z6322,Z2710,Z2710⟩,⟨Z3598,Z7135,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R (R Z7226 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z4694 u115 115),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1761 u114 114),Z5196,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2740 117),Z6422,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3881,(R Z7468 u104 104),(R u1 Z188 1)⟩,⟨Z1135,(R (R Z4810 u78 78) u91 91),Z1135,Z1135⟩,⟨Z1982,Z5369,Z1982,Z1982⟩,⟨(R u57 Z2929 57),Z6721,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7637 u104 104),(R u65 Z418 65)⟩,⟨Z1313,(R (R Z4933 u15 15) u79 79),Z1313,Z1313⟩,⟨(R Z2236 u105 105),Z5691,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3182 u64 64),(R (R Z6870 u104 104) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z664,(R Z4328 u91 91),(R (R Z7790 u64 64) u128 128),Z664⟩,⟨Z1506,(R (R Z5039 u15 15) u79 79),Z1506,Z1506⟩,⟨Z2469,(R Z6078 u104 104),Z2469,Z2469⟩,⟨Z3471,(R (R Z7015 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,(R Z7272 u104 104),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),Z5232,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),Z6494,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z249,(R Z3981 u78 78),Z7512,Z249⟩,⟨Z1173,(R (R Z4853 u78 78) u114 114),Z1173,Z1173⟩,⟨Z2031,Z5414,Z2031,Z2031⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6754,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z503,Z4126,(R Z7673 u104 104),Z503⟩,⟨Z1340,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1340,Z1340⟩,⟨Z2274,(R Z5839 u114 114),Z2274,Z2274⟩,⟨Z3257,Z6907,Z3257,Z3257⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4386,(R (R Z7819 u104 104) u110 110),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1537 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3534,Z7057,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3792,(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1092,(R Z4759 u78 78),Z1092,Z1092⟩,⟨Z1871,Z5294,Z1871,Z1871⟩,⟨(R u53 Z2817 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4026 u78 78) u114 114),(R (R Z7565 u64 64) u128 128),(R Z306 u15 15)⟩,⟨Z1209,(R (R Z4894 u78 78) u115 115),Z1209,Z1209⟩,⟨(R (R Z2105 u42 42) u45 45),(R (R Z5499 u91 91) u115 115),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u121 Z3026 121),Z6795,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4196 u91 91),(R Z7718 u104 104),(R u4 Z561 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z4974 u15 15) u79 79) u115 115),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z5861 u114 114),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3355,Z6961,Z3355,Z3355⟩⟩,⟨⟨Z882,Z4520,(R (R Z7847 u64 64) u128 128),Z882⟩,⟨(R u96 Z1633 96),Z5084,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2671,Z6254,Z2671,Z2671⟩,⟨Z3575,Z7098,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R Z7428 u104 104),(R u68 Z163 68)⟩,⟨Z1117,(R Z4780 u78 78),Z1117,Z1117⟩,⟨Z1937,Z5312,Z1937,Z1937⟩,⟨(R Z2881 u64 64),(R Z6666 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7591 u104 104),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R (R Z4914 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z5568,Z2198,Z2198⟩,⟨Z3098,(R (R Z6828 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z605,Z4258,(R Z7750 u110 110),Z605⟩,⟨Z1470,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1470,Z1470⟩,⟨Z2433,Z6002,Z2433,Z2433⟩,⟨Z3412,Z6987,Z3412,Z3412⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z4618,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1659,Z5136,Z1659,Z1659⟩,⟨(R (R Z2716 u114 114) u115 115),Z6342,(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩,⟨Z3633,(R (R Z7151 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z7238,(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R Z4706 u115 115),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1776,(R Z5202 u114 114),Z1776,Z1776⟩,⟨(R u117 Z2745 117),Z6430,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3885,(R (R Z7482 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1151,(R Z4822 u78 78),Z1151,Z1151⟩,⟨Z1995,Z5401,Z1995,Z1995⟩,⟨(R u121 Z2936 121),Z6726,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4108 u15 15) u79 79),Z7643,(R u65 Z430 65)⟩,⟨Z1320,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1320,Z1320⟩,⟨(R Z2241 u105 105),Z5703,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R (R (R Z3207 u110 110) u125 125) u128 128),(R Z6878 u110 110),(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z668,(R (R Z4346 u91 91) u114 114),(R (R Z7796 u64 64) u128 128),Z668⟩,⟨Z1510,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1510,Z1510⟩,⟨(R Z2478 u64 64),(R (R Z6098 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3489,(R (R Z7023 u104 104) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R Z7279 u104 104) u110 110),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),Z5251,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2781 117),(R Z6518 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z258,(R Z3986 u78 78),Z7520,Z258⟩,⟨Z1179,(R Z4857 u78 78),Z1179,Z1179⟩,⟨Z2039,(R Z5424 u91 91),Z2039,Z2039⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z517,Z4146,(R (R (R Z7684 u64 64) u110 110) u128 128),Z517⟩,⟨Z1349,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1349,Z1349⟩,⟨(R u106 Z2280 106),(R Z5845 u115 115),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6919,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4414,(R (R Z7826 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1551 u78 78),Z5059,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2581,Z6194,Z2581,Z2581⟩,⟨Z3540,(R (R Z7067 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R Z7358 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R Z4764 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1900 117),(R (R Z5298 u114 114) u115 115),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2821 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4038 u78 78),(R Z7572 u104 104),(R Z329 u79 79)⟩,⟨(R u96 Z1213 96),(R Z4898 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2182 106),(R Z5506 u91 91),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3052,(R Z6802 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z574 68),Z4228,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R (R Z4978 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2368,(R Z5866 u115 115),Z2368,Z2368⟩,⟨Z3372,Z6968,Z3372,Z3372⟩⟩,⟨⟨Z895,(R Z4534 u115 115),Z895,Z895⟩,⟨(R u96 Z1638 96),(R Z5100 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2677,Z6274,Z2677,Z2677⟩,⟨Z3583,(R (R Z7117 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,Z7437,(R u68 Z167 68)⟩,⟨Z1121,(R Z4787 u78 78),Z1121,Z1121⟩,⟨Z1946,Z5329,Z1946,Z1946⟩,⟨(R Z2907 u128 128),(R (R Z6686 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4076 u15 15) u79 79),(R Z7601 u110 110),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R (R Z4918 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,(R Z5576 u114 114),Z2204,Z2204⟩,⟨Z3102,(R Z6833 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4290 u114 114),(R Z7759 u110 110),(R (R Z646 u78 78) u79 79)⟩,⟨Z1476,(R (R Z5010 u15 15) u79 79),Z1476,Z1476⟩,⟨(R u109 Z2441 109),Z6022,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3418,(R Z6995 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z973 4),(R Z4656 u115 115),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1674 1),Z5174,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2722 53),Z6358,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3641,(R Z7168 u110 110),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,Z7248,(R u65 Z22 65)⟩,⟨Z1018,Z4722,Z1018,Z1018⟩,⟨Z1789,(R Z5215 u91 91),Z1789,Z1789⟩,⟨(R (R u117 Z2752 117) u125 125),Z6450,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3950 u114 114),(R (R Z7488 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1158,(R Z4838 u78 78),Z1158,Z1158⟩,⟨Z2021,(R Z5405 u114 114),Z2021,Z2021⟩,⟨Z2946,Z6736,Z2946,Z2946⟩⟩,⟨⟨Z461,(R (R Z4114 u15 15) u79 79),(R (R Z7651 u64 64) u128 128),Z461⟩,⟨Z1329,(R (R Z4943 u15 15) u79 79),Z1329,Z1329⟩,⟨(R Z2264 u42 42),Z5736,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3231,Z6888,Z3231,Z3231⟩⟩,⟨⟨Z672,(R Z4358 u91 91),(R Z7803 u104 104),Z672⟩,⟨Z1520,(R (R (R Z5047 u15 15) u79 79) u115 115),Z1520,Z1520⟩,⟨(R (R Z2502 u104 104) u110 110),Z6114,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3498,(R (R (R Z7033 u64 64) u110 110) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R (R Z7291 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),Z5259,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2788 117),Z6538,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3994 u78 78),(R (R Z7530 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1186,(R (R Z4884 u78 78) u115 115),Z1186,Z1186⟩,⟨Z2047,(R (R Z5458 u91 91) u114 114),Z2047,Z2047⟩,⟨(R u57 Z3002 57),(R Z6775 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4174,Z7689,(R (R Z545 u79 79) u91 91)⟩,⟨Z1364,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1364,Z1364⟩,⟨Z2285,Z5852,Z2285,Z2285⟩,⟨Z3331,Z6935,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),Z4486,(R (R Z7832 u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1568,Z5070,Z1568,Z1568⟩,⟨Z2634,(R Z6217 u110 110),Z2634,Z2634⟩,⟨Z3547,(R Z7078 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3828,(R (R (R Z7387 u64 64) u104 104) u128 128),(R u4 Z153 4)⟩,⟨Z1104,(R (R Z4769 u78 78) u91 91),Z1104,Z1104⟩,⟨(R u117 Z1909 117),(R Z5302 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2836 117),(R Z6638 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z334,(R Z4046 u78 78),(R (R Z7577 u64 64) u128 128),Z334⟩,⟨(R u96 Z1219 96),(R Z4903 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5525,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3074 u64 64),Z6811,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4237,Z7734,(R u68 Z583 68)⟩,⟨Z1435,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1435,Z1435⟩,⟨Z2407,Z5954,Z2407,Z2407⟩,⟨Z3378,Z6975,Z3378,Z3378⟩⟩,⟨⟨(R Z914 u114 114),Z4542,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u96 Z1646 96),Z5108,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2683,Z6294,Z2683,Z2683⟩,⟨Z3591,(R (R Z7127 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3873,Z7451,(R u68 Z171 68)⟩,⟨Z1125,(R Z4795 u78 78),Z1125,Z1125⟩,⟨Z1969,Z5339,Z1969,Z1969⟩,⟨(R (R Z2911 u104 104) u128 128),Z6702,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4087 u15 15) u79 79),(R (R Z7619 u104 104) u110 110),(R u68 Z377 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z4922 u15 15) u79 79) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2222,Z5585,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6844 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z656,Z4302,(R (R Z7767 u64 64) u128 128),Z656⟩,⟨Z1487,(R (R (R Z5024 u15 15) u79 79) u115 115),Z1487,Z1487⟩,⟨Z2455,Z6034,Z2455,Z2455⟩,⟨Z3425,(R (R Z7000 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4674 u114 114) u115 115),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1712,(R Z5182 u114 114),Z1712,Z1712⟩,⟨(R u53 Z2728 53),Z6374,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3651,Z7191,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38421 ok38421)
