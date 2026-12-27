import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s28820 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 100067235512366) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 124806381305876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927727) (lf 1153029268558086192) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 837768495797583924) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1022421580158320678) (lf 1728595) (lf 1728595)) (lf 16443416757)) (node (node (lf 14161207443) (lf 1089656) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 119861129461846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087635) (lf 140752723886174) (lf 6376087635) (lf 6376087635)) (lf 3293449)) (node (node (lf 12617777292) (lf 138547525812320) (lf 12617777292) (lf 12617777292)) (node (lf 105015911211163) (lf 119860995489882) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 1153012774138593302) (lf 57731273252903) (lf 57731273252903)) (lf 3359035))) (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 1035923578652573742) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1022418280549646358) (lf 7047159881) (lf 7047159881)) (node (lf 17248919761) (lf 1153040264211398712) (lf 17248919761) (lf 17248919761))) (node (node (lf 9887797105876965343236) (lf 1135006071070359604) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 1144014369366736950) (lf 97318524477583) (lf 97318524477583)) (node (lf 118761551708356) (lf 1044959919931719728) (lf 118761551708356) (lf 118761551708356)) (lf 16577650871)) (node (node (lf 14429905047) (lf 1035940073541779532) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930775) (lf 16912449632) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690034775) (lf 1153030365653811212) (lf 53332690034775) (lf 53332690034775)) (lf 3293461)) (node (node (lf 14966841499) (lf 7527055302971760164908) (lf 14966841499) (lf 14966841499)) (node (lf 139100906021037) (lf 1135026961187078234) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500754985) (lf 1153024869035114522) (lf 66527500754985) (lf 66527500754985)) (lf 3293511))) (node (node (node (lf 1351813) (lf 783720902222528556) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 12080382004) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 1022424877887946778) (lf 5436448781) (lf 5436448781)) (node (lf 974931) (lf 1153030369411907652) (lf 974931) (lf 974931))) (node (node (lf 9961593105863866925062) (lf 1135007170581987382) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450033) (lf 8043744288718243676218) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1022439173821022268) (lf 122610110881991) (lf 122610110881991)) (lf 8389500989)) (node (node (lf 12416458905) (lf 139647037456462) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 981901280690257996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139652943790294) (lf 1153022669206519822) (lf 139652943790294) (lf 139652943790294)) (lf 3293473)) (node (node (lf 1297089471455625232) (lf 14228488236) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 1022413881831981068) (lf 17114325179) (lf 17114325179)) (node (lf 811051) (lf 1153043561135718432) (lf 811051) (lf 811051)) (lf 3227993))) (node (node (node (lf 335889) (lf 819750798753185838) (lf 335889) (lf 335889)) (node (lf 33538393350181) (lf 1035926877187457076) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 1044959918857977888) (lf 44535523106831) (lf 44535523106831)) (lf 1859795)) (node (node (lf 10805715087) (lf 1736837) (lf 10805715087) (lf 10805715087)) (node (lf 12282405043) (lf 1736782) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1044959921408114758) (lf 1777753) (lf 1777753)) (lf 9445881521099734106334)) (node (node (lf 12550627467) (lf 1026938371710943318) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857256) (lf 1026938369496236110) (lf 101717040857256) (lf 101717040857256)) (node (lf 1859779) (lf 140748494503956) (lf 1859779) (lf 1859779)) (lf 3178801)) (node (node (lf 99517413499043) (lf 94564443078700) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 1022418280012775438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693613) (lf 1153018272770555942) (lf 7315693613) (lf 7315693613)) (lf 3539301)))) (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 100617059360931) (lf 112161863598126) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575395639430) (lf 124807857881108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958119) (lf 1153040263674527792) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 918833289090400308) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 126456051843126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 1022435873809694758) (lf 14430150867) (lf 14430150867)) (lf 8121147447)) (node (node (lf 1243022086067363844) (lf 16912539772) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 103916265447603) (lf 14362280022) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610245066907) (lf 1152999579327774732) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 14966595739) (lf 1135032459483644004) (lf 14966595739) (lf 14966595739)) (node (lf 9224218816401005428890) (lf 14228062304) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407277777063) (lf 7969849206241004863510) (lf 131407277777063) (lf 131407277777063)) (lf 3522875))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 1144009971320225838) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1022431474689376278) (lf 6107553867) (lf 6107553867)) (node (lf 15638077617) (lf 1153029269363392572) (lf 15638077617) (lf 15638077617))) (node (node (lf 13758472331) (lf 12214255621) (lf 13758472331) (lf 13758472331)) (node (lf 131403519221903) (lf 12482887738) (lf 131403519221903) (lf 131403519221903)) (node (lf 134154915848388) (lf 1022424879901212728) (lf 134154915848388) (lf 134154915848388)) (lf 13872496543863466033208)) (node (node (lf 2214797335) (lf 14228185166) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 138553766936676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825498701911) (lf 855761998686879758) (lf 69825498701911) (lf 69825498701911)) (lf 3227927)) (node (node (lf 14966841487) (lf 810742496161595436) (lf 14966841487) (lf 14966841487)) (node (lf 16980091061) (lf 1135026961187274842) (lf 16980091061) (lf 16980091061)) (node (lf 108807751456828358694338600) (lf 1153018272367902752) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490127))) (node (node (node (lf 188423) (lf 11543085061) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 138550545711156) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 140752723329050) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 1153035867104346182) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 12482723847) (lf 1187857) (lf 1187857)) (node (lf 1369121227708629008) (lf 1135009369001033786) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804250415255) (lf 1022431477373730878) (lf 135804250415255) (lf 135804250415255)) (lf 9445872513900345131196)) (node (node (lf 50031738707987) (lf 125358553735268) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 116561923735628) (lf 1515577) (lf 1515577)) (node (lf 53332690018385) (lf 1153029266276384782) (lf 53332690018385) (lf 53332690018385)) (lf 3260709)) (node (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196298414) (lf 1022425976460066828) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1941707) (lf 6789194542823244169252) (lf 1941707) (lf 1941707)) (lf 3473755))) (node (node (node (lf 79791760605869320014184452) (lf 95666437734446) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 116560312926260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465414) (lf 1022418281489170468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2007157)) (node (node (lf 11879456909) (lf 14630469639) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 15435874382) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 1022435876628267088) (lf 66526963769369) (lf 66526963769369)) (lf 9408965512754617893054)) (node (node (lf 12550627467) (lf 119855693693018) (lf 12550627467) (lf 12550627467)) (node (lf 101716906541208) (lf 119854821228622) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280644) (lf 140749836845076) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391797)) (node (node (lf 125906229502117) (lf 1035944474071318572) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 1022425976594284558) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941733) (lf 1153022670817132582) (lf 1941733) (lf 1941733)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 119858445107246) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 127558583386132) (lf 5436416071) (lf 5436416071)) (node (lf 16040911023) (lf 7674701319752812838968) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403045515) (lf 116560312565767) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 918834387595395126) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 140754334040102) (lf 14698602707) (lf 14698602707)) (lf 7986798679)) (node (node (lf 84023517546404981246148614) (lf 17046757502) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 846777897163571364) (lf 125358956118106) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1126020317460381850) (lf 1153009474932572172) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244303)) (node (node (lf 12819112079) (lf 1135033558861054054) (lf 12819112079) (lf 12819112079)) (node (lf 68723570860085) (lf 138552693194872) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266394310) (lf 1153030366324899862) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178821))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 102266661453876) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 140752723296278) (lf 14698504387) (lf 14698504387)) (node (lf 1071986469257216176) (lf 1153040264479834172) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 13758734477) (lf 116560447447094) (lf 13758734477) (lf 13758734477)) (node (lf 131403384938639) (lf 12483035194) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775720983) (lf 1022439173552586808) (lf 52232775720983) (lf 52232775720983)) (lf 1040507)) (node (node (lf 3825410069) (lf 119855827861582) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 139653412798566) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451407) (lf 1153006176531857422) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)) (node (node (lf 999903581619568782) (lf 8486313016404165951532) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 34638576148527) (lf 1144052852273938528) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638241449) (lf 1153024869437767712) (lf 15638241449) (lf 15638241449)) (lf 3342673))) (node (node (node (lf 1237127) (lf 116559776358444) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 918833286473154612) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697860) (lf 1022418281220735008) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007251) (lf 8191327260602071187536) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 981886982274367546) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 117661435084876) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068439) (lf 1022431477776384068) (lf 135804653068439) (lf 135804653068439)) (lf 2089087)) (node (node (lf 1270064576834265106) (lf 14228168824) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 66524279119897) (lf 9371927886321861476428) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510288929) (lf 1153040261392826382) (lf 6510288929) (lf 6510288929)) (lf 3227943)) (node (node (lf 12013887651) (lf 139649520484396) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 140752723214348) (lf 13624713411) (lf 13624713411)) (node (lf 1958059) (lf 7674674287159932289060) (lf 1958059) (lf 1958059)) (lf 3342687))) (node (node (node (lf 1384583) (lf 95666437881902) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 1035926877187604532) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 1022425978070679588) (lf 44535523156041) (lf 44535523156041)) (lf 8389566565)) (node (node (lf 14027202705) (lf 786439) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 14363033686) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 140752723771472) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260675)) (node (node (lf 12684894363) (lf 119854821228551) (lf 12684894363) (lf 12684894363)) (node (lf 94905178124558541550665770) (lf 139646433230926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705812644005) (lf 140751447654420) (lf 134705812644005) (lf 134705812644005)) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 9371927868729675431980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 1044959917650018318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980484325) (lf 8191291208715307974694) (lf 16980484325) (lf 16980484325)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 11677925422) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1022405086409916438) (lf 5973286981) (lf 5973286981)) (node (lf 17248936145) (lf 1153029269094957112) (lf 17248936145) (lf 17248936145))) (node (node (lf 13624369291) (lf 1026919680013271092) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 8486466144289054965814) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698569875) (lf 1022425978875985968) (lf 14698569875) (lf 14698569875)) (lf 17114783959)) (node (node (lf 14429659287) (lf 981896877879017548) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675319574692) (lf 139652607492186) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389353549) (lf 1153011673955860492) (lf 8389353549) (lf 8389353549)) (lf 3178773)) (node (node (lf 12819062935) (lf 139646433427463) (lf 12819062935) (lf 12819062935)) (node (lf 103916399665325) (lf 1135024762163822678) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870067985174806694) (lf 1153043560464629782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342661))) (node (node (node (lf 172037) (lf 100064618266629) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 12080234548) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 1022408385213284378) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 1153035866567475262) (lf 974965) (lf 974965))) (node (node (lf 9961448974183116652550) (lf 1026920779524898870) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 138550948364346) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151126) (lf 1022424880169648188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089211)) (node (node (lf 5973155865) (lf 126452897726542) (lf 5973155865) (lf 5973155865)) (node (lf 100617327796375) (lf 981896874993238092) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202699612375) (lf 1153011674090078222) (lf 140202699612375) (lf 140202699612375)) (lf 3178785)) (node (node (lf 1297089471455625232) (lf 9371765739143089799212) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911309487) (lf 1022401787203895308) (lf 105015911309487) (lf 105015911309487)) (node (lf 1007725) (lf 8191291205416773091360) (lf 1007725) (lf 1007725)) (lf 3473751))) (node (node (node (lf 204807) (lf 1035922481355735084) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 9298077846437966217268) (lf 12550758539) (lf 12550758539)) (node (lf 1062962225558880396) (lf 1022425977802244128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 8560289168072744091736) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 1144016568860000314) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 126457528238156) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 140752723673156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544365527102)) (node (node (lf 1532059) (lf 138552693284988) (lf 1532059) (lf 1532059)) (node (lf 11511308765289616048152) (lf 9372081008709192351820) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 827491) (lf 140747554865172) (lf 827491) (lf 827491)) (lf 3440941)) (node (node (lf 88253503491431971867082756) (lf 8486421102795223040044) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 1022405085873045518) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1663147) (lf 1153030367264423972) (lf 1663147) (lf 1663147)) (lf 3375461))) (node (node (node (lf 1253521) (lf 95666438078510) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 837769592691966006) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 140752723410980) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16980549845)) (node (node (lf 5570207763) (lf 15435874309) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 15436775526) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311374647448) (lf 1044959922616074328) (lf 119311374647448) (lf 119311374647448)) (lf 3178761)) (node (node (lf 10738679948) (lf 125353386082400) (lf 10738679948) (lf 10738679948)) (node (lf 94905178124557991190806554) (lf 1135024768069632086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8707908163813707907236) (lf 1153006177068728342) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227961)) (node (node (lf 56628540203047) (lf 9371981911925203976236) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 124804904730644) (lf 56630151028807) (lf 56630151028807)) (node (lf 16980484269) (lf 1153022671488221232) (lf 16980484269) (lf 16980484269)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 819750796135940142) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044291) (lf 124806918242324) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735119) (lf 1153030368069730352) (lf 8523735119) (lf 8523735119))) (node (node (lf 1006739467) (lf 12080685108) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 119858981978166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 1022424878693253158) (lf 6107619411) (lf 6107619411)) (lf 8523817079)) (node (node (lf 945853788618670227) (lf 983047) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93091568025198314593337364) (lf 14362083414) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087579) (lf 140754334498910) (lf 6376087579) (lf 6376087579)) (lf 3326217)) (node (node (lf 10805797015) (lf 1035953267681312868) (lf 10805797015) (lf 10805797015)) (node (lf 9224227824150620029098) (lf 1135026967092887642) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798918) (lf 1153018271696814102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 1135002771931119662) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1022420479572934678) (lf 1663051) (lf 1663051)) (node (lf 15906513073) (lf 1153043562746331192) (lf 15906513073) (lf 15906513073))) (node (node (lf 9887797121270128132100) (lf 1144013270325116980) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221927) (lf 8486529194683838267446) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154915848402) (lf 140754334122032) (lf 134154915848402) (lf 134154915848402)) (lf 66527500640313)) (node (node (lf 7896026202252887867526) (lf 112159112495180) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 17046683744) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690034767) (lf 1153035863212032012) (lf 53332690034767) (lf 53332690034767)) (lf 3326229)) (node (node (lf 12819030159) (lf 9371729710346070769708) (lf 12819030159) (lf 12819030159)) (node (lf 16980091067) (lf 1144034160576036954) (lf 16980091067) (lf 16980091067)) (node (lf 66527500738633) (lf 1153025968546758682) (lf 66527500738633) (lf 66527500738633)) (lf 3342663))) (node (node (node (lf 1613957) (lf 810742499852582956) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 125356405981236) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1022425977399590938) (lf 59928820162573) (lf 59928820162573)) (node (lf 974899) (lf 1153035866970128452) (lf 974899) (lf 974899))) (node (node (lf 11745239183) (lf 1135007170716205110) (lf 11745239183) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 963872581281824826) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 1044959920737026108) (lf 135804653084887) (lf 135804653084887)) (lf 14020088513050675347516)) (node (node (lf 14563942553) (lf 117661972357206) (lf 14563942553) (lf 14563942553)) (node (lf 9076626847213796245654) (lf 116561923539020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338137) (lf 1153024868229808142) (lf 6510338137) (lf 6510338137)) (lf 3326241)) (node (node (lf 1319065) (lf 117659287601196) (lf 1319065) (lf 1319065)) (node (lf 12819292335) (lf 1022418279878557708) (lf 12819292335) (lf 12819292335)) (node (lf 109412288176133264657432618) (lf 6789149506826970382372) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277145))) (node (node (node (lf 598033) (lf 837765197128482862) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 98964100202548) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 140752723378208) (lf 52232238784527) (lf 52232238784527)) (lf 1859763)) (node (node (lf 11879456911) (lf 1736839) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 14362001486) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 140750776721478) (lf 53332287348809) (lf 53332287348809)) (lf 9445881521099734106302)) (node (node (lf 14698373275) (lf 1135024762768031830) (lf 14698373275) (lf 14698373275)) (node (lf 101717040857240) (lf 1135024762163740750) (lf 101717040857240) (lf 101717040857240)) (node (lf 1859747) (lf 855775192826560532) (lf 1859747) (lf 1859747)) (lf 3211569)) (node (node (lf 125905692565667) (lf 1144008871808450604) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 1022420479036063758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389501005) (lf 7010591501604692099110) (lf 8389501005) (lf 8389501005)) (lf 3359079)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 127005875298467) (lf 11677581358) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200121478) (lf 124808529051668) (lf 126458200121478) (lf 126458200121478)) (node (lf 2089199) (lf 1153043562209460272) (lf 2089199) (lf 2089199))) (node (node (lf 10403029131) (lf 98964972617780) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 12214796342) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1022439172344627238) (lf 14698586323) (lf 14698586323)) (lf 8523800679)) (node (node (lf 1237015) (lf 17046683653) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 138552827412566) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126021967331868874) (lf 738667307118788620) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260685)) (node (node (lf 10805764239) (lf 1144039658604183652) (lf 10805764239) (lf 10805764239)) (node (lf 9224227823600260169882) (lf 138552693194848) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108608413863) (lf 1153025968278323222) (lf 128108608413863) (lf 128108608413863)) (lf 3309885))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 100067638165556) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 1022435872735952918) (lf 13758980291) (lf 13758980291)) (node (lf 17248690353) (lf 1153030368875036732) (lf 17248690353) (lf 17248690353))) (node (node (lf 112711552835723) (lf 12214902838) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 14228602938) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1022425979412856888) (lf 1761367) (lf 1761367)) (lf 113643491687329514818043960)) (node (node (lf 3825410071) (lf 117656670355534) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 139653278580836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701903) (lf 140747017977870) (lf 69825498701903) (lf 69825498701903)) (lf 3277079)) (node (node (lf 855771900466610318) (lf 954862088592195628) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16980091053) (lf 9372081016405773746266) (lf 16980091053) (lf 16980091053)) (node (lf 13282196222757367775272) (lf 1153022670414479392) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3178833))) (node (node (node (lf 319495) (lf 11543814188) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 139650057355316) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1022407286104293408) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 8191327255104513048646) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 12483354682) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 1144016568389992506) (lf 97318524526737) (lf 97318524526737)) (node (lf 118211661586583) (lf 1022439173955239998) (lf 118211661586583) (lf 118211661586583)) (lf 1153060609606975676)) (node (node (lf 50031738707979) (lf 125358553464839) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279136309) (lf 1135023668021133388) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690018337) (lf 1153030365788028942) (lf 53332690018337) (lf 53332690018337)) (lf 3309861)) (node (node (lf 11476967587) (lf 126455380754476) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1022431474018287628) (lf 1597507) (lf 1597507)) (node (lf 1941675) (lf 7010555471708161441828) (lf 1941675) (lf 1941675)) (lf 3342685))) (node (node (node (lf 1106053) (lf 116559910576174) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1026937275353432116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 1022420480512458788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389599349)) (node (node (lf 14026940557) (lf 14630838362) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 983118) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438467608) (lf 1022439175163199568) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17249067261)) (node (node (lf 14698111115) (lf 119855827910746) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 1135026961187029070) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 140750105313300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565)) (node (node (lf 6641602578041397330052) (lf 116559776251948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 1022431474152505358) (lf 125908377247941) (lf 125908377247941)) (node (lf 2072813) (lf 1153024869840420902) (lf 2072813) (lf 2072813)) (lf 3211625)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 11677728814) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 17181728788) (lf 5973286983) (lf 5973286983)) (node (lf 17114718383) (lf 7969849224932702535736) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 116560313245748) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 981884780365332534) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134467) (lf 1022418282294476848) (lf 14430134467) (lf 14430134467)) (lf 7986798647)) (node (node (lf 10256777044238889312262) (lf 112159112151116) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759972) (lf 126458467762266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956382669815962) (lf 6493992581253686394892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260687)) (node (node (lf 14966595727) (lf 1135033558995271782) (lf 14966595727) (lf 14966595727)) (node (lf 68723570860077) (lf 139652204839032) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394278) (lf 8191291199919214952470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 837768491972378676) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 140754333909014) (lf 14698504331) (lf 14698504331)) (node (lf 1153052362329948336) (lf 1153043563014766652) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 7527046280383705464964) (lf 963870384875814966) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 125356808634426) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106488855) (lf 1044959920468590648) (lf 48934106488855) (lf 48934106488855)) (lf 1007707)) (node (node (lf 5972893717) (lf 8926265422) (lf 5972893717) (lf 5972893717)) (node (lf 135802505339063) (lf 16912449656) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364418639) (lf 1153009475066789902) (lf 69825364418639) (lf 69825364418639)) (lf 3195163)) (node (node (lf 999903581619536014) (lf 100067101294636) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 69823216705591) (lf 1022395190134030348) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108541542568) (lf 1153029267484344352) (lf 128108541542568) (lf 128108541542568)) (lf 3359063))) (node (node (node (lf 1368199) (lf 981879285692973100) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 8412634130898297126964) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 1022420480244023328) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 1153040265822011472) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 102263507648570) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 119860458373196) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 1022435875822960708) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544902529118)) (node (node (lf 1270064576834265098) (lf 14228062215) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 11511025036863824265240) (lf 1135019264605683788) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510223393) (lf 1153043559927758862) (lf 6510223393) (lf 6510223393)) (lf 3260711)) (node (node (lf 8338730055520019054755) (lf 918828887218683948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 124804099375118) (lf 14161584323) (lf 14161584323)) (node (lf 1859787) (lf 1153022670682914852) (lf 1859787) (lf 1859787)) (lf 3440993))) (node (node (node (lf 1187973) (lf 95666572099630) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 1135006070466150452) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412365) (lf 1022431475628900388) (lf 53331750412365) (lf 53331750412365)) (lf 8389566517)) (node (node (lf 1204243) (lf 1106016) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 14631469146) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441764505) (lf 140754334384208) (lf 119311441764505) (lf 119311441764505)) (lf 3416479)) (node (node (lf 12684845197) (lf 1135026961925505114) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 139646433427534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108474179749) (lf 999917870841004052) (lf 128108474179749) (lf 128108474179749)) (lf 3473719)) (node (node (lf 8412526040113757855876) (lf 1135001672419639340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172895966150788) (lf 140752723230734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 1153035864956862502) (lf 15906676941) (lf 15906676941)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 138550143057966) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 1022407285433204758) (lf 7047028805) (lf 7047028805)) (node (lf 16040730801) (lf 1153030368606601272) (lf 16040730801) (lf 16040730801))) (node (node (lf 7453250302387237781643) (lf 1026919677798285319) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 963870383869182006) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311307530437) (lf 1022431476434206768) (lf 119311307530437) (lf 119311307530437)) (lf 17114783927)) (node (node (lf 118209782161559) (lf 981896878013235276) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098981675520925860) (lf 15301640288) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8389402701) (lf 1153018271025725452) (lf 8389402701) (lf 8389402701)) (lf 3195157)) (node (node (lf 14966546583) (lf 1144052852743716988) (lf 14966546583) (lf 14966546583)) (node (lf 12685107381) (lf 1144031961552781398) (lf 12685107381) (lf 12685107381)) (node (lf 1908841) (lf 1153049058022850582) (lf 1908841) (lf 1908841)) (lf 3162439))) (node (node (node (lf 303109) (lf 14228168711) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 14228553780) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 1022413882771505178) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 8191327250706466537534) (lf 958563) (lf 958563))) (node (node (lf 9961593089371192508422) (lf 1026920779659116598) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715651726) (lf 139650460008506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215052822) (lf 1022425979681292348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056411)) (node (node (lf 10805780631) (lf 8053702663) (lf 10805780631) (lf 10805780631)) (node (lf 135801968320663) (lf 112156629123148) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070935) (lf 1153012773601722382) (lf 14967070935) (lf 14967070935)) (lf 3211553)) (node (node (lf 158336117121048) (lf 102266124582956) (lf 158336117121048) (lf 158336117121048)) (node (lf 12819325111) (lf 1022405085738827788) (lf 12819325111) (lf 12819325111)) (node (lf 892971) (lf 1153035864554209312) (lf 892971) (lf 892971)) (lf 3490135))) (node (node (node (lf 335879) (lf 1135001673023848492) (lf 335879) (lf 335879)) (node (lf 6862972516324592599178) (lf 981883680853704756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027648652) (lf 1022431475360464928) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 1153043564893814872) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 13691297868) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 13691191372) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1022431477910601798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 115457101795695841518534718)) (node (node (lf 1794203) (lf 139652204896382) (lf 1794203) (lf 1794203)) (node (lf 101717107974313) (lf 14227865678) (lf 101717107974313) (lf 101717107974313)) (node (lf 843875) (lf 140747823333396) (lf 843875) (lf 843875)) (lf 3457325)) (node (node (lf 88255274378863047984037892) (lf 9298077842039919706156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1022407284896333838) (lf 1613893) (lf 1613893)) (node (lf 9224444023323630321834) (lf 1153035864822644772) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391845))) (node (node (node (lf 1384593) (lf 95665565057031) (lf 1384593) (lf 1384593)) (node (lf 103915460010125) (lf 112162400469046) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632368042000) (lf 1022413883576811558) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16980549813)) (node (node (lf 1812127763) (lf 15436128358) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1736824) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564376728) (lf 140752723837016) (lf 14564376728) (lf 14564376728)) (lf 3211529)) (node (node (lf 12617777306) (lf 126452763508832) (lf 12617777306) (lf 12617777306)) (node (lf 105016045559979) (lf 119860995293274) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003056068993060733092) (lf 1153009475603660822) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277113)) (node (node (lf 88858040197222780681601030) (lf 6715425586424339398702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 124805307432980) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906480301) (lf 1153024870511509552) (lf 15906480301) (lf 15906480301)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3473779) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 102266258800686) (lf 127005338443943) (lf 127005338443943)) (node (lf 117661100425350) (lf 124807186710548) (lf 117661100425350) (lf 117661100425350)) (node (lf 8523735087) (lf 1153035865627951152) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812045835) (lf 12080021511) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 12214599734) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 1022425978204897318) (lf 6107586627) (lf 6107586627)) (lf 8121147495)) (node (node (lf 1243006692703223812) (lf 1106040) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93091568007182266614972436) (lf 125358687682646) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586587) (lf 140753059471464) (lf 6107586587) (lf 6107586587)) (lf 3178765)) (node (node (lf 10805797007) (lf 125353252028516) (lf 10805797007) (lf 10805797007)) (node (lf 9224227824150620029082) (lf 125358553464928) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 1153022669743390742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440955))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 981880382721572910) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1022424877619511318) (lf 5302231115) (lf 5302231115)) (node (lf 17248886993) (lf 1153049060304551992) (lf 17248886993) (lf 17248886993))) (node (node (lf 9887797121270329483268) (lf 1144013270459334708) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 1035927977907241014) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098997070630109380) (lf 1022420481854636088) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13872496543863466164312)) (node (node (lf 1253401) (lf 1135019265209892940) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 126459138850916) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 1153040261258608652) (lf 69825498701915) (lf 69825498701915)) (lf 3162391)) (node (node (lf 14966513807) (lf 98967589650476) (lf 14966513807) (lf 14966513807)) (node (lf 12685058221) (lf 8486529214475047567450) (lf 12685058221) (lf 12685058221)) (node (lf 66527500738601) (lf 1153040262198132762) (lf 66527500738601) (lf 66527500738601)) (lf 3408207))) (node (node (node (lf 1105927) (lf 810742499986800684) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 126455917625396) (lf 3959791659) (lf 3959791659)) (node (lf 5167947789) (lf 1022431474957811738) (lf 5167947789) (lf 5167947789)) (node (lf 811091) (lf 1153043563551637572) (lf 811091) (lf 811091))) (node (node (lf 11745222795) (lf 12482723845) (lf 11745222795) (lf 11745222795)) (node (lf 1369121227842879504) (lf 981886979791339578) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610110881943) (lf 140754334220348) (lf 122610110881943) (lf 122610110881943)) (lf 141304224719037)) (node (node (lf 14564139161) (lf 119860995612762) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 1026937276964044876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338129) (lf 7969849201842958352398) (lf 6510338129) (lf 6510338129)) (lf 3178789)) (node (node (lf 1319057) (lf 119858310889516) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 1022421578413490188) (lf 17114325175) (lf 17114325175)) (node (lf 1958125) (lf 7010510435711887654948) (lf 1958125) (lf 1958125)) (lf 3342681))) (node (node (node (lf 598041) (lf 11678031918) (lf 598041) (lf 598041)) (node (lf 33538393350157) (lf 1135006070466002996) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 140754333990944) (lf 43435743043599) (lf 43435743043599)) (lf 1728691)) (node (node (lf 14026940559) (lf 14362402902) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 14630469710) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 140752723689542) (lf 66526963769431) (lf 66526963769431)) (lf 9445881521099733975230)) (node (node (lf 12550627475) (lf 1135024762902249558) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 1144031961552699470) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1876069) (lf 855780690384781332) (lf 1876069) (lf 1876069)) (lf 3309873)) (node (node (lf 125906229436579) (lf 963886880033259564) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512800755716) (lf 1022421578547707918) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8389500973) (lf 7231952430489609371686) (lf 8389500973) (lf 8389500973)) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 14228504622) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 124809065988116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958063) (lf 1153049059767681072) (lf 1958063) (lf 1958063))) (node (node (lf 11476770955) (lf 98965106835508) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 138550679928886) (lf 34637904994343) (lf 34637904994343)) (node (lf 14295916739) (lf 1044959919260631078) (lf 14295916739) (lf 14295916739)) (lf 8523800663)) (node (node (lf 10256632912558071889926) (lf 17046741118) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916265447589) (lf 139652339056726) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126021967331868826) (lf 140746883760140) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162383)) (node (node (lf 12819112087) (lf 1144039658738401380) (lf 12819112087) (lf 12819112087)) (node (lf 1548349) (lf 1035953272848695396) (lf 1548349) (lf 1548349)) (node (lf 131407143297191) (lf 1153029266813255702) (lf 131407143297191) (lf 131407143297191)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 8043600170231632674868) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 1022439171270885398) (lf 14698520779) (lf 14698520779)) (node (lf 1153052362330144976) (lf 7969930291925018607676) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 11611021453) (lf 12214919222) (lf 11611021453) (lf 11611021453)) (node (lf 105015105904783) (lf 117660227125306) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106587159) (lf 1022431476971077688) (lf 48934106587159) (lf 48934106587159)) (lf 13872496543862660726840)) (node (node (lf 5972893719) (lf 117656804573262) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091763) (lf 15436021862) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909938767) (lf 8191029986742780477454) (lf 52232909938767) (lf 52232909938767)) (lf 3293463)) (node (node (lf 999887088542466190) (lf 810742497369554988) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1135011022429913260) (lf 1135032458745249888) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15638257893) (lf 7674692299359418548256) (lf 15638257893) (lf 15638257893)) (lf 3244369))) (node (node (node (lf 581639) (lf 11543830572) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 918833285265195060) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 1022408385615937568) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 1153043563685855302) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 102263507501114) (lf 2214731791) (lf 2214731791)) (node (lf 11879702701) (lf 13690847308) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 140754334236734) (lf 135804653068487) (lf 135804653068487)) (lf 1153060609606910140)) (node (node (lf 1270046982567772170) (lf 125358553751652) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 66524279136297) (lf 981896875395989580) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332689952801) (lf 1153035863346249742) (lf 53332689952801) (lf 53332689952801)) (lf 3162407)) (node (node (lf 12013838499) (lf 11543707692) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1022439170599796748) (lf 4765294659) (lf 4765294659)) (node (lf 1958115) (lf 7231916400593078714404) (lf 1958115) (lf 1958115)) (lf 3162463))) (node (node (node (lf 1187975) (lf 963865986829303854) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1135023666410520628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644899552838074382) (lf 1022421580024102948) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121131109)) (node (node (lf 11879587985) (lf 786437) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 16912449614) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601495359512) (lf 1044959922079203408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17249059068)) (node (node (lf 14698373275) (lf 1035947770123173978) (lf 14698373275) (lf 14698373275)) (node (lf 34638710399003) (lf 1144034160575987790) (lf 34638710399003) (lf 34638710399003)) (node (lf 107598678076771388835266596) (lf 140750239547412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473717)) (node (node (lf 8412490009117514285188) (lf 981879283209945132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 954875284410613892) (lf 1022435872199081998) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1941709) (lf 7969849215037097885734) (lf 1941709) (lf 1941709)) (lf 3260777)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 125356003328046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 17181925396) (lf 7047028807) (lf 7047028807)) (node (lf 17248936169) (lf 8191210153817619808312) (lf 17248936169) (lf 17248936169))) (node (node (lf 13624270987) (lf 981883683739484212) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 1135023666544738358) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1022421580829409328) (lf 14430134419) (lf 14430134419)) (lf 7986667575)) (node (node (lf 10256777044238822162438) (lf 112159246368844) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1098981675520925874) (lf 14630715482) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510305357) (lf 6789140486433576091660) (lf 6510305357) (lf 6510305357)) (lf 3293455)) (node (node (lf 14966841505) (lf 1144040758115811430) (lf 14966841505) (lf 14966841505)) (node (lf 68723570810925) (lf 1144052858045317244) (lf 68723570810925) (lf 68723570810925)) (node (lf 8781695141208057757862) (lf 1153035863883120662) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227973))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 837768493180338228) (lf 11879653541) (lf 11879653541)) (node (lf 981896882577490058) (lf 1022405086678351898) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1153052362061512880) (lf 1153049060572987452) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1171471) (lf 981884783385329718) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 126456320278586) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232641372183) (lf 140749837197368) (lf 52232641372183) (lf 52232641372183)) (lf 1007675)) (node (node (lf 3825475609) (lf 9060483150) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 17046683768) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756520526) (lf 7010501416418004992014) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3244315)) (node (node (lf 1318945) (lf 7527091331768779194412) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 124803965157388) (lf 69823216705583) (lf 69823216705583)) (node (lf 909421) (lf 1153030366995988512) (lf 909421) (lf 909421)) (lf 3408215))) (node (node (node (lf 1630343) (lf 94566926254124) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 8486421107193269551156) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1022421579755667488) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 1153043564356943952) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 1026922978548154426) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 13690994764) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 1022439174357893188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14093884496544902529086)) (node (node (lf 1269907) (lf 14228185208) (lf 1269907) (lf 1269907)) (node (lf 11511308765289750364184) (lf 1144026463994642508) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332287299617) (lf 1153049057485979662) (lf 53332287299617) (lf 53332287299617)) (lf 3309863)) (node (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1022399588314824718) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 1153024869706203172) (lf 1859755) (lf 1859755)) (lf 3490145))) (node (node (node (lf 1253509) (lf 1026916381478387758) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 1144013269855109172) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1022435873675477028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7852564533)) (node (node (lf 1543675923) (lf 15301910628) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1736800) (lf 1482805) (lf 1482805)) (node (lf 14564376788) (lf 999917871176597592) (lf 14564376788) (lf 14564376788)) (lf 3514795)) (node (node (lf 12684894349) (lf 1144034161046044762) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550600218) (lf 981902380738756694) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074085041039229124) (lf 140751984590868) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178809)) (node (node (lf 1368103) (lf 1144008871808598060) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 140754333843470) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1153043561538371622) (lf 15906676909) (lf 15906676909)) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 139649654702126) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 1022408384944848918) (lf 5973352521) (lf 5973352521)) (node (lf 17248919785) (lf 8191291218610912624696) (lf 17248919785) (lf 17248919785))) (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 9298140897932261146678) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704738771141) (lf 1022435874480783408) (lf 134704738771141) (lf 134704738771141)) (lf 16577781975)) (node (node (lf 12282159251) (lf 112159112298572) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 15435874400) (lf 1499191) (lf 1499191)) (node (lf 191321466421324) (lf 1153022669072302092) (lf 191321466421324) (lf 191321466421324)) (lf 3227925)) (node (node (lf 12819062927) (lf 1144052852877934716) (lf 12819062927) (lf 12819062927)) (node (lf 139100906021045) (lf 8486529212276024311894) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 1153018271965249562) (lf 66527500755045) (lf 66527500755045)) (lf 3211591))) (node (node (node (lf 565253) (lf 125353386082309) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 117659824472116) (lf 15637815465) (lf 15637815465)) (node (lf 5436448837) (lf 1022418280818081818) (lf 5436448837) (lf 5436448837)) (node (lf 958515) (lf 1153040264614051902) (lf 958515) (lf 958515))) (node (node (lf 81605370723237347941498886) (lf 1035927978913873974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 981886979388588090) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110882003) (lf 1022431477239513148) (lf 122610110882003) (lf 122610110882003)) (lf 2056379)) (node (node (lf 12416393367) (lf 138547391594574) (lf 12416393367) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 112158239735884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587355) (lf 1153018271159943182) (lf 17114587355) (lf 17114587355)) (lf 3244321)) (node (node (lf 158336117121040) (lf 112161729380396) (lf 158336117121040) (lf 158336117121040)) (node (lf 140200551866551) (lf 1022407284762116108) (lf 140200551866551) (lf 140200551866551)) (node (lf 909411) (lf 8191327234213792120864) (lf 909411) (lf 909411)) (lf 3178841))) (node (node (node (lf 598023) (lf 810743599364210734) (lf 598023) (lf 598023)) (node (lf 1417261) (lf 98962489589812) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 1022435873407041568) (lf 44535523139599) (lf 44535523139599)) (lf 2056419)) (node (node (lf 5436219409) (lf 13691314252) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 138552156323916) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1022435875957178438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304358953151)) (node (node (lf 12550627475) (lf 981902375571374166) (lf 12550627475) (lf 12550627475)) (node (lf 101717107974297) (lf 14228062286) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876195) (lf 140748226035732) (lf 1876195) (lf 1876195)) (lf 3522861)) (node (node (lf 88255274414891845003001860) (lf 9371864818334892130348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505183301) (lf 1022408384407977998) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389501029) (lf 1153040262869221412) (lf 8389501029) (lf 8389501029)) (lf 3424613))) (node (node (node (lf 1384601) (lf 1144009971790233646) (lf 1384601) (lf 1384601)) (node (lf 130303739076749) (lf 12214452278) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 1022418281623388198) (lf 14027432081) (lf 14027432081)) (lf 16443547861)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 16913170556) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564360344) (lf 1044959923018727518) (lf 14564360344) (lf 14564360344)) (lf 3227913)) (node (node (lf 103364831690892) (lf 126452897726560) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559963) (lf 1026940576035799130) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003074083391570215076) (lf 7010501420816051503126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309881)) (node (node (lf 88859811084653856798556166) (lf 98967723868206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 124805575901204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735143) (lf 7969849220534656024624) (lf 8523735143) (lf 8523735143)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3506547) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 837765194645454894) (lf 127005875314855) (lf 127005875314855)) (node (lf 126457193447558) (lf 124807723646996) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449731119) (lf 8191327243009885143088) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812062219) (lf 12080701492) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 125356540198966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586579) (lf 1022431475763118118) (lf 6107586579) (lf 6107586579)) (lf 8121147479)) (node (node (lf 10182836929063844724740) (lf 16912523388) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 126458199326806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825607806998102042) (lf 140754334580840) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195149)) (node (node (lf 12819112091) (lf 1135032459349426276) (lf 12819112091) (lf 12819112091)) (node (lf 9224227824150619963546) (lf 126458065109088) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563297027211302) (lf 1153024868766679062) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473723))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 1135002771931267118) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 1022425977131155478) (lf 6107537483) (lf 6107537483)) (node (lf 17248886961) (lf 1153025970828460092) (lf 17248886961) (lf 17248886961))) (node (node (lf 11610988683) (lf 837769595174993974) (lf 11610988683) (lf 11610988683)) (node (lf 131404458762415) (lf 112162668904506) (lf 131404458762415) (lf 131404458762415)) (node (lf 134154714497220) (lf 1022421581366280248) (lf 134154714497220) (lf 134154714497220)) (lf 13872496543863466164280)) (node (node (lf 1677910037) (lf 1135019265344110668) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 15301804132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690001999) (lf 1153043559793541132) (lf 53332690001999) (lf 53332690001999)) (lf 3211543)) (node (node (lf 14966841495) (lf 7527082324569524437036) (lf 14966841495) (lf 14966841495)) (node (lf 139100905971885) (lf 9298194960918998990938) (lf 139100905971885) (lf 139100905971885)) (node (lf 13282128667113555558440) (lf 1153043560733065242) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457359))) (node (node (node (lf 122887) (lf 837764097616855084) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 12080578612) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 1044959918455324698) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 8191291226307494019142) (lf 811059) (lf 811059))) (node (node (lf 783705509597364358) (lf 12483338298) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1369121227842846736) (lf 9298140900131284402234) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441649815) (lf 1022424880303865918) (lf 119311441649815) (lf 119311441649815)) (lf 1153060609606975724)) (node (node (lf 1269787) (lf 14228185184) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1035944476218802252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338081) (lf 1153025967741452302) (lf 6510338081) (lf 6510338081)) (lf 3195173)) (node (node (lf 2617548835) (lf 11543511084) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 1022424876948422668) (lf 17114325167) (lf 17114325167)) (node (lf 1941731) (lf 1153012775078117412) (lf 1941731) (lf 1941731)) (lf 3391835))) (node (node (node (lf 598057) (lf 11678048302) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 981901279079645236) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 1022408385884373028) (lf 52232104501263) (lf 52232104501263)) (lf 9224480056518695862450)) (node (node (lf 10805715085) (lf 14630821978) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 786510) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 140754334302278) (lf 66526963769417) (lf 66526963769417)) (lf 9445881521099197104318)) (node (node (lf 14698111123) (lf 1144031962022789206) (lf 14698111123) (lf 14698111123)) (node (lf 101717040758936) (lf 1026940568519524430) (lf 101717040758936) (lf 101717040758936)) (node (lf 57731139018789) (lf 140749299908628) (lf 57731139018789) (lf 57731139018789)) (lf 3375413)) (node (node (lf 125906229469349) (lf 1026937274816561196) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289283) (lf 1022424877082640398) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315497005) (lf 8560118003799113007142) (lf 7315497005) (lf 7315497005)) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 6715398561535624495238) (lf 117659421818926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 124809468690452) (lf 4899528773) (lf 4899528773)) (node (lf 17114718439) (lf 1153024871048380472) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 116560313229364) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 139650191573046) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 140752723427366) (lf 14295916691) (lf 14295916691)) (lf 8523800631)) (node (node (lf 10256777027746147745798) (lf 17046683655) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025317) (lf 14630518874) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126021967331803290) (lf 1153003977374351372) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211535)) (node (node (lf 14966595735) (lf 126451891093511) (lf 14966595735) (lf 14966595735)) (node (lf 33539064504365) (lf 1135032464651026532) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805189808295) (lf 8191246163922941165590) (lf 135805189808295) (lf 135805189808295)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 819754094670823476) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 1044959918186889238) (lf 13758980235) (lf 13758980235)) (node (lf 1153052362330144944) (lf 1153035866433257532) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 13758505101) (lf 100064484245558) (lf 13758505101) (lf 13758505101)) (node (lf 105015105872015) (lf 119859250413626) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721031) (lf 1022435875017654328) (lf 52232775721031) (lf 52232775721031)) (lf 1024123)) (node (node (lf 2214797333) (lf 119855693643854) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 138553901154406) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 1153003977508569102) (lf 69825364451415) (lf 69825364451415)) (lf 3326231)) (node (node (lf 999903581619568790) (lf 8412526040109193527340) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1564735) (lf 1135033558256894048) (lf 1564735) (lf 1564735)) (node (lf 15638257833) (lf 7969840204539308245024) (lf 15638257833) (lf 15638257833)) (lf 3260753))) (node (node (node (lf 1171591) (lf 918828890909671468) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 8043699249423435006004) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 1022413883174158368) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1153049061244076102) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 116560715882554) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 14228750412) (lf 11879702697) (lf 11879702697)) (node (lf 122609976533143) (lf 1022425980218163268) (lf 122609976533143) (lf 122609976533143)) (lf 1139548161054703804)) (node (node (lf 1270064574753816586) (lf 126458065363046) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 66524279119913) (lf 981896877006602316) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288977) (lf 8191327224318187470862) (lf 6510288977) (lf 6510288977)) (lf 3211559)) (node (node (lf 12013854883) (lf 138550008840236) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1044959917515800588) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 1153018272636338212) (lf 1958091) (lf 1958091)) (lf 3318163))) (node (node (node (lf 1253511) (lf 981880385204600878) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 1026919677798645812) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 1022424878559035428) (lf 1712209) (lf 1712209)) (lf 8121131061)) (node (node (lf 14027071633) (lf 1089632) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 17046683726) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 140751447810128) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3195139)) (node (node (lf 10805797005) (lf 119855693889626) (lf 10805797005) (lf 10805797005)) (node (lf 33539064487963) (lf 138546787385422) (lf 33539064487963) (lf 33539064487963)) (node (lf 134705812644037) (lf 140750776483860) (lf 134705812644037) (lf 134705812644037)) (lf 3522869)) (node (node (lf 8412526037914533249156) (lf 8486484153190006341676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 1022439170734014478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941677) (lf 1153030367398641702) (lf 1941677) (lf 1941677)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 126455514972206) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 1022401787874983958) (lf 5436416069) (lf 5436416069)) (node (lf 16040927441) (lf 1153025970560024632) (lf 16040927441) (lf 16040927441))) (node (node (lf 11476885643) (lf 98964972765236) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1144030865799495734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (lf 17114783975)) (node (node (lf 12282175639) (lf 116561923858508) (lf 12282175639) (lf 12282175639)) (node (lf 1098979476296319140) (lf 138553095848026) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389402715) (lf 8191093036038052151308) (lf 8389402715) (lf 8389402715)) (lf 3326223)) (node (node (lf 10403111055) (lf 138547391594616) (lf 10403111055) (lf 10403111055)) (node (lf 1423171021246464044) (lf 9371927891819419615318) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076843046387410583718) (lf 1153040261929697302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260741))) (node (node (node (lf 106501) (lf 95666437472263) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 112162266251316) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1022407285701640218) (lf 1679437) (lf 1679437)) (node (lf 1153051262549885104) (lf 1153030369009254462) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 43433863553039) (lf 100064618610742) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 12483231802) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 140752723574840) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072827)) (node (node (lf 5972959257) (lf 125353251864654) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 139654889193596) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913288357932668993614) (lf 8191093037137563779086) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3277083)) (node (node (lf 158331889188880) (lf 8043600165833586163756) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216672815) (lf 1022399588180606988) (lf 69823216672815) (lf 69823216672815)) (node (lf 893027) (lf 7969930276531855818784) (lf 893027) (lf 893027)) (lf 3424599))) (node (node (node (lf 139271) (lf 1026915281966759980) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 918833288083767348) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697804) (lf 1022424878290599968) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 1153049061915164752) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 102262634921991) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 125358016593996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8191327264458147414166) (lf 1044959921273897028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093884496544902398014)) (node (node (lf 1269899) (lf 138552693194759) (lf 1269899) (lf 1269899)) (node (lf 11511308765289750265880) (lf 1135019264605880396) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12986944728738332016672) (lf 855766396733407252) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375405)) (node (node (lf 55528894341157) (lf 918828888426643500) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1022401787338113038) (lf 14161600707) (lf 14161600707)) (node (lf 2056363) (lf 1153025969217847332) (lf 2056363) (lf 2056363)) (lf 3514795))) (node (node (node (lf 1384581) (lf 1035923580867362862) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 102266795671606) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396576851988690042896) (lf 1044959919126413348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16980549861)) (node (node (lf 1812111379) (lf 15301927012) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 15302557796) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311374647448) (lf 1022439175700070488) (lf 119311374647448) (lf 119311374647448)) (lf 3383707)) (node (node (lf 103364831690892) (lf 125353251864672) (lf 103364831690892) (lf 103364831690892)) (node (lf 94905178115550791936065562) (lf 1026938377012543574) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003074085041039229092) (lf 140752387293204) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211577)) (node (node (lf 30239724199971) (lf 9298194935630231552044) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834058006599) (lf 124804636262420) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484301) (lf 7010591507102250238000) (lf 16980484301) (lf 16980484301)) (lf 3441003)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 918829986730311726) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1022413882503069718) (lf 7047094345) (lf 7047094345)) (node (lf 15906709713) (lf 1153035866164822072) (lf 15906709713) (lf 15906709713))) (node (node (lf 9887652990688889487364) (lf 98964099989511) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155303) (lf 1135007169977778230) (lf 105015240155303) (lf 105015240155303)) (node (lf 1098997070630109380) (lf 1022439173015715888) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16577781943)) (node (node (lf 14429642899) (lf 112159246516300) (lf 14429642899) (lf 14429642899)) (node (lf 34638441930791) (lf 983136) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 1153024868095590412) (lf 1826911) (lf 1826911)) (lf 3277077)) (node (node (lf 14966546575) (lf 95669054717996) (lf 14966546575) (lf 14966546575)) (node (lf 12685107373) (lf 9372081014206750490710) (lf 12685107373) (lf 12685107373)) (node (lf 66527500755017) (lf 1153022670011826202) (lf 66527500755017) (lf 66527500755017)) (lf 3260743))) (node (node (node (lf 1155205) (lf 783720902088310828) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 119858847760436) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1022420479841370138) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 1153043563148984382) (lf 974947) (lf 974947))) (node (node (lf 9961593105863934074886) (lf 100063611633671) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959233624260750) (lf 1135023666813173818) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 1022435875286089788) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 14563877015) (lf 138547525812302) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925158) (lf 963886882180743244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587351) (lf 7010591488410552565774) (lf 17114587351) (lf 17114587351)) (lf 3277089)) (node (node (lf 1297089471455625232) (lf 11543363628) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325103) (lf 1022408384273760268) (lf 12819325103) (lf 12819325103)) (node (lf 909355) (lf 1153040262600785952) (lf 909355) (lf 909355)) (lf 3211609))) (node (node (node (lf 204817) (lf 810743599498428462) (lf 204817) (lf 204817)) (node (lf 33538124898341) (lf 1026919677798498356) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232238784583) (lf 1022439171941974048) (lf 52232238784583) (lf 52232238784583)) (lf 2056371)) (node (node (lf 9731956877) (lf 1105998) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 139651667968076) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 1022439174492110918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304358756543)) (node (node (lf 14698111123) (lf 117656670437462) (lf 14698111123) (lf 14698111123)) (node (lf 833265998702641304) (lf 981902372551442510) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892579) (lf 792723697592205332) (lf 1892579) (lf 1892579)) (lf 3457327)) (node (node (lf 99517145063587) (lf 981879282807193644) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953832472922519257092) (lf 1022413881966198798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693645) (lf 1153049058962374692) (lf 7315693645) (lf 7315693645)) (lf 3457381))) (node (node (node (lf 756688309946728580) (lf 837768495663366196) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 6936768500368374268044) (lf 14228570166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027423888) (lf 1022420480646676518) (lf 14027423888) (lf 14027423888)) (lf 16443547829)) (node (node (lf 12013723795) (lf 983045) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 17047388286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 140752387334238) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 12617728140) (lf 138547391594592) (lf 12617728140) (lf 12617728140)) (node (lf 105015911276715) (lf 1035947775290556506) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 1153011674626949142) (lf 1892455) (lf 1892455)) (lf 3326265)) (node (node (lf 88859811120682653817520134) (lf 810743596881182766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 124805710135316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927759) (lf 1153025970023153712) (lf 7449927759) (lf 7449927759)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p28820 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e9e3fe87a69f4314bc3694f9f88b2236a7cec6b5048e0ec41b84f7f807e01047bf4f9b80823e66171839b06313e5e18087df8fbe1ff43b64f95807e0104166824905053e4e3ee88130eb13e462e886328ebf1d7c3c34f8f843232327b4cf6900d13e3614e82a507153e2e0348f6901493dfe1268f7e9bcf01cc03b82d69bcb182c3714dc38082010c6e18de70ace37927c4c6090b253e1e29f8f129f0b010c2534f838916129a7c0c2e9067d3dfe1cf82869efb1ff43ef470d808e206c38680ba9ef717f42c146fd90161bf40344f798f6206e43c687429ea301a47a881d89eef19c42ee8559062e0c540ea838d0ad61b0c3ee881310493dd609e807e9ee70a7c1084f718f7a1c9640d872499cf05046734801904620043254f6f9ede26ec1c889a49edf0e4c1ca8a308dff1bfc0344f6d83723d667ac87289ed71efc38dc81d0e353da67aa86fa97371cf40e04b838a2e2e0a5cbc5190a2e247a5c1c51916852dc607a810e96cb2dc429085230a4a2d925b8cb8316e214b45cd4b6d972e149c5b64f678a5214ac5af4eb9961e2e0e2978b0296972e0c5c5851516951c1e75c87069ecb2cdc1da8a1a9eaf3d5c59b4f63905e1dc640987709ec319d4401c8131006192a7afc3010ed3208c3b44f5d8e723d6e40d870c8f8306e43e08f5990161cf27abcab907662a32769c691096e3b4c2c14f55903a1c1a683c1210685339e076807e90870e4c1c888429923341c648858119cd3d4e077807e96c3145c5be49798a5e14c45b0497792ee25e403f4f518e8e1bea37fc6ff020a1fec38f4f4f8f82202c3d64f4d85aa01fa7a5c04f057d263609781b89317262c4c6807e9e93039403f4f47828a01fa7a2c5e51391399e35b8e66895312441eb84048943128432884a89e5f1aec287850d0b9e3cba7a1cf2b0a22176c24c8497049e092c0194f4187ae0f3c24f4f3f82b239d61cf8e749e7b0bc41778ee89e771ae434b860f0dc53ce635a83b30fa93b2635d8ec89e6f1adc76447b790261eda79ac48b0a151ea63eb87a89e6703c403f4ecf8f1e1e223b9c7730fd31ff43f448298d6a0ecc767478190521e0436ac6b10daa190c1b84f319d22207a797c6590dd13b562ad8ed49e5b1a2c2fe86d29e57174c33085109e530fec2c14f2787ce00ca792c23b06d13c8e216848b0a213c8635e8e630712399417782f11dd53c7e1d186bd0bd6399a398c81b0e613c7639f8ec39d8601a2731c6bd0bb2095c12c8e629e371cf43bcc80b0ef11fd63fa88230f491df63e7877c9e33120c25c4f178b1616ca78ac11700fd1fe63fc85c29e27182c3704f118c1a0ada787c6990dc1208635e850d0cca0e2a379c6f310413c361748edc9e17094c2ed4f099dd2176a77dc1591df53c1e329866509453c062fd8f009e0b13842514f03849a0e7c780c0b105091b6635886d89dff180c36c4e8b8d7a3a2a373c60b0dcd1f5634786d68deb1bd43ea4efd8cf2128a77dc6bd05d20eec1c24ef9891a123c0194ef78d7a0f0437444dd8d4204841a344d789ba196426b4ef58c0a1ac434783b70da93bce358868b0bfa1b522c3c55b0b0d3bc637586e29ddf08cc11685768fe7157c2b182108def1bdc3f985c29ddb170c40f882b0fe51f1e41187c69dd710cc21880329dd310bc21580328fcf1f9c4174ee78ac2158c0194ee58d1a14cc3694ee38d621b52770c55d0cee17c42bb4edf8aba17d47524edd8d4204841a04edb81620a0a76ccec710513b5e33284de8fcf204c3f3436386c6170a76ac3fb0b0d3b4e3f487fd0f713b4605882869d9f0b7c1b84ecd848e0b7c1bc4ecb89221a8429d812109bd1b4e35886d29d9319e43634ec79056207a3afc7fd0ebd3b161ab80690ef63b0e3fd86fe9d830bb43338101068116261e784068547014c2c482a30421112e021808f089602ca75fc041045a07240f7431b86620d7a188c3110ca60c6a75ec053045e0a7c1074ebb8e363ae640e873a82a71244286415182a600340a84eb781a606da75ac2e307053ace17083409cc31a7c7304eb1897a130c3334eaf8b163a62756c55f0b1a176a755c1c903d93a9e02a8ea69d5331642088c5a9d4f0f542024ea58d7a09342ed427d807e09f422780b29d33014c74c4ea380a608c403f4ea1844e0d4a74fc2490bf63a7621685da9d3701ec0368e99842600c42044e9782ea0c623a3c81d0e8d3a5611680530392084a3cdc81b0f3505ae2db85bb0c960dc440188130f09059e0b3816b00653a4e24886bb0a2610c42034e9190561e02747c6b105be1a3c1bc8e810da90dd635883b50c0a091c36c8e8106e939e62ac86750bc239e2746c2e3063115d62ae85749d170e141c386530b961b3a744c72910161c42743c6a10ccd3a1635d842d0a213a0e35b85f7085a1b3c32885109cfb15741f5857c9cef19cc2f283950d851e0e3588e7686e71ac473e86f7103e0dcc3c186f3105a39de36b86d90c7216d4361437386e618f473b4e81905a39fe41187829cfb1ac43c0882906e6190c36b4e7b85ba0dc273cc1d70ad939de1ba85bb0d8539d612683869ce70d2c3544e718d62181412186d51cdf170c416836390461fd21b0c36300fa0d82736c66b0bc61b0a735c2df06ed39a641588289ccf19e43674e658a2219941c44e638a22125c24c80329cc3157c308820d0b31397e34d86e89cbb149c21283fb08d1) (q (ReplayFast.packedGroup 6 0x181c74950378d02129281ac259070d40ce3ee86a8a0631c0440f4f1d9e3a06da817c07d09f940b62ec8284a05716f436950298d02128a813c4a3094219f41f750258d020c52811c14106cd408617183149fbf0e7c7ef501f83d217d42be501d80f213f280dc1631e4140662169004a02f17e480ac3ab0d9d404e0a184faa02316ec1bc4e8b87463a2a807c24d1d69403612c8ef8a01710b428550099e6a172476443d387a60fb2803c6970c1e1b82802c5fb0162115a7fec3f5096d3bbe2c885970b8a18447778ffd041d400e2cd900189c21a9276cced90d853ffe07282ba9ffb07242bb4ffb879e10127fcc48b1fef0fac2534f2785ca3c9c2534ff58f761fda7f9cdbb1b6a11846994ff18466083a7f7c3df0f3201a27f6c5f10cee1b1a7f5c66d0ad11f5e3eb880c9fd336fc6da84b31af53f9e400882c9eef17c47bb4fe58de6203a7f1c14509f53f86336859d0d4d3f7e12683889fbb0e6c1c44fcf85760af412882129f9b1bec3b282c69f1b07a41894f8b9b1612cc71e4f878456087440d4f7b89160fac24f4f778cee15d27b9c6131e1d3d0e2f9867d07d615d240ec47310393ca62728e5a9de317dc3634ed3846a07ca768c4e50d493b3612383789d8f1edc25b4e9384861fc2747c3cf081939ee2ce86a49cd700dc7c54e658d5e3dda72ec6bb1e850b2e1658fcc973315745cc45b98ab63b4a0b5c5b902d5339e3488f2896e30154749482b8d7a3992411c3b31d1d20762ff8e5c9037156c7e748138d723b1a408c6bd1f19202e35a8e7a901301245b848078ab63dea402c6b91f0d1ffe0298f728ffb08ec673431b827a0c6a3fdc5fb1da11fe635c8ef08fdb0ec476647d58d621f522b4c5590ad1160e2ad858283b700ec0ed41dd807607720ecc03b03b10f8601e83e087bf00f41ef43e3807a0f8a051c0370145027e01b809e814300dc05040a5806e0292088c0490221043e024810e822b012408a41138092044a086c0490219041e01c81068173011c05c40bd808e02f205dc0470175030602380c0817f011c05f41fd809607f20ffc04b03fd07ee02581fa821300e408443e5807a0f92100c04b0401041601c81048fc71ad473543ff809a0ffa1fec04d07f9100602684008daf1ac436b45858ab616123edc8230fb51c0641587008faf20ac3f147b390561eca00ac7fb00291e5e3fd87968ea71fec3a947498ff61d22385c7fb0e151ebe3fd87ec8e271fec389479f8ff61eba3cac7fb0f3d1e3e40587948ea3202c3a8472990161ca238ec80b0e391dbe3c7876e8ebb1e3c3ae47bb8fae1eea3f8c7fd0ff11f7640988108ed7204c3b547d190261f723c6c78d0fa11f2e3c687ca8f331e343cc47ef8f1a1fc23e2c78d0f891ec63c687b08f471e343d147cf8f9e1fba3c5c7cf0f151d963e787648eab1f3c3aa474b8f9e1d2a377c81d0ddd1e4e40e87928e67207439947cd90361f323a6c81b0e99192e404864a8fef201c3254703900a192a380c7ff0c95170e3fb85c280d31c0c03446fb8e0201a237cc6fb00d11bc637c8068802b1bc400a46ef8dde00523c4c7890f1e3f6e41a86da9dff1ac477f43718d6a0dc21bcc6b506f10dde35a83769cdb1abc73646db8d621b6a283c6b30a0d15ae2ac856a8adb15642b643d580aa0f526f2c6b91bc93e262af8f889e0717ec78144a980aa12a273ac6bd1ce93cfe35e8f3e8dcf1ae43734f138d723c4a787c6b91e1d0a8e11782a29ddf1574777458980aa1622772c6031dc9054e35d81529d6b1af475a4eab845a3aaa757c2331d5d09f6075827c841f014c107421180a60842109c053042508560298214881b0154206440780aa101a202c0550809102e02a840a8dcb1ae437246e38d721b8a370c6b90dc11ba635c86e89cbf1ae472f41ed808207b2287c6bb0a1d143635d850c87171af41c545138d76144a285c6bb0a15144635d85109e6b1aec79a46cb8d6e1b2a0e9c56303a50f662b083d8818f013c06345998abe1662091c051024502ce01f80b28aef15742bb457b8aba15ea2cbc55f0b2d16562af85948b27157c2c945918abe16420f5c04103d507ce02081f283df01040f741f1808207c21f7c04307dd0fb602183ec87e7010c1f943f180860fc21c1c6bd07050e1635e8384870f1af41c343898d7a0e2273bc6af1ced15e62ae85788afb15742be46cf8d6e1b3a366c6b70d991b2635b86c88d8f1adc3634f238d763c8a7dec0411f793e562f78f949e571aec79547f380a61fca3fac7f50b85346613282611a313f6604a85da9faf383470486a31bf11026204856107ae199a7eac66702063f4a24ac5d504b2095c3338493892612540194fd38baa174c04d8ee69fa30cfc0d383429f9f17f42c24fcd8492039407582b91d2a0a0a1eac3d5080d3f2e027805305713f262f081d704d53f1e17483bb09b93f1602a84d69733158c2ea81ef05052dbe212847308d52d8e5b7852b0a522d8a5b7cb6f0a662e627e1c48909493f060a2835e9f7f2cbc1fd8b0a9f7b01c401181ee9f77014402983469f6b156c30086931f693ee63388fb7848e3ece1da8fb29f6b07e42c24fb38c0a1e0635787809f6304c47624faf8ce21774361c6af0d853eb612682829f571db43adc7fd0eb53ea66ea8d6b05f6383a7d3c34906213e96398814c9cf7091c73d4fa38c1218ba763c3bd1bc91e063618ec70f01) (ReplayFast.packedGroup 6 0xc3c19a8d410ae242c46a8867f009634ec0268d4b1e2e15ba2b8c04d1a9615c48588d508ae334ac0258d3b061e0cd46a08101009634ec44882fb1a723afc2b8856fa27e3552187c101009a352c18784c71aa220ec6a48eaf0cfe15bc8a38d54907734ac0268d4b061e131c6a884cf1aa612ac080804b1a7620ec4ab88912282254c2b28ebf1a720bec8708d40a28301442a585491a66353409d80ef00fe3a8c1168d4105f634e24abc4ab0016002402c805d05ea19ec08389570e3e1c8c3cb87c507be146c2754f1784663c5a757c3cf07e1254e005805900ba13ac1f1894b8f2e1f0a187d1451aa201346a5804b1a763abc6aa830f024604f48a0430f820200bc8a3867f07e235244a9894b0d46159c6a0830f1a71451e0258d3b21c245028a2c13f09f104060268d4b020242c609f84c709f11de6091802f01fe163c2064101809634ec0808231046635043bc8d509d37012c69d833502760d9a080c1011a6604ec6a8804b1a7601346a58bf517e642c40778d4d228a3a6c2678d530a9223c274dc1231d36163c07f514586760ce45cd866722870f5c20250b1820234cc09d8051107601fa3bcc7791aa92e6e26584d30ccd04066a8804b1a7601346a58bf517e6040426584d30cce0ce40e784ef042608cc1188d550f8335043bcc6a3120513be0268d4b0956354414c804b1a76002402b80590b16355427786a31a82438417a8d2b037e1cec38d810689df015c02c805d0f8213ba080cd510532012c69d804d1a96015c02c805b2162162c2c78d5502020c7419a8d410d460d5c3bc8b9a82032fcc5fa804b1a7604048a0cd41227f1a8c4a94101827a438409182e70202199a858c04b1a7601346a58bf517e63a3c6a490b11d2a3abc69c857b1aaa159c4a550b186760ce433383d708193a6603e840d1d320f5c19d90b08b1b08c41094299809634ec0268d4b17ea2fcc2aa854b1a9a354c85584cf1d4e102c017803107ae162c2c6858f0cce0ce4091807d00f2083c23f85ed0c5e0a64311513d839207aa89dc6791de141fe241907e87070bbc12b83829fe316647f88590a27315f411c85748f9f17ec14346238c46186c2ed45ab8b561f3c3905137885a143a283c4830a0d4416882880ca26b1c4c39b50598912416231bced90da518d631b85c50c69339e2ad8ce68a1319942848e63071544ce2c186a507ea138426a4fa18d1a3e82898c6fd173544be2128468a13b092c127909ca25b3b3c41a8ee29cfb19f473e512b8fb61a923ebc6a50fae160a894cee30b7e0dc2893c5ad0c1218b2892c60b1e1d448e3f88702a24341d477141f3847207ca88fc3fb1dca14cc41887a708d116e61fd85b8a23b1ae434d911b85c2199a88cc24506e1445e2cd8f42a22b0724107500d8cca43cc8068388a22710b421883eea22307a42fa8280a21f0fac886c4a12217129c24484fa8fb71f6c407510985ce0c52883c48b2051441673486d2a20719cc1c886c2a203058c791503b8bea40ea822c6bd208943fe1e28122a1fb0a540fd50fb85f6076287cc12301ff040407f8666a1ef184415b50f5a1be1bc222dc0f5020d114e22d85c908a53de606d8f7908e943ce1778257071143c608383530efa1c82877c40f079a041486283dea1db16040fe50eb83c643a62fa8576a1cf113423f50e581b62e6a871c0070141438609e8231066a0d9286fc725021943760698037009203d437f50db8f8213aa86cc5e90b65435e33f857c8f471e8c39750d5879a0f7a161c6fb0eca0b0a869c07d09f5434603c84faa19f0434866c01303f5432e24590c982b6143279ac42d1e69431e3268659094527964f584e513c943163cc8722a187105437e4ed78d42048476b84dca1831a7c308820d0b2542fe2fc849d8cf61b3a1a2c449089e176a19ec3450cb60cf224dc49b093a199a85ec7e90e05421606f9084a17715cc1f850b981ea041285bc5b30d3a13ea85ac107001a027a859c4c71ff542c619c8666a15f419408250ad81ee0412855c4cf080942a6393871b0209429e00680a0a14b03d4851c1050e321c9440447458e9a1d1284cc083213142867aa870ea13f2c8c56f851b166d41ae083906b021d42761738032a13302ec84c870ea13703ec0a7810f0e521cd284ccf550141425e331865706851b5635a90950fe21e1c41886d4a12b18fc32390939dc642467408370a11f08d40f7508d8d020c5418c908b846e07b2844c04300fd421e7b78a49139e0e3c55c5085811202ca841cb2f170e145c5bf48178f76205a840c9cd07262ada83fc68709ca148425b46438c860dc283ec333065e3e2283dc0fb021941e604380ba99133374644858119f141de3458ef30fce201a83ac7dd105d41ce0e381d8a0e309d40f64455808600fc22a506f8ca60e22831c2e920c541b6083906b8e361c9a834c6050db50e7633d839d05c61b242e58388a0cf0ba41a04eb584a63ad2832c70b0e3d418e1dc82530715418634186d6a0bf12541c1505d841a0d1a82dc24d073e0e0a82cc6810ccd415e0eb86750ad5415632186daa0a70e4440550518d0a200a827c2490575413612485daa097034c052504983ae0c02823c1e906313ad61cd8eb4a0730e6c81c504585c6125475a50438852181c2364f8d8cfe3e32820c67f0ae940fe0448032a07b07a4188503b83d215da3b9c773064d40e617183849d27))) (q (q (ReplayFast.packedGroup 6 0x472628881890a15471e0a787310e3142a607a90a8a38b061c0ca850ea387049c85c51c18bd215da8dfc56716ed46f622680b2a37711048dcc083237139f62f98e7ca373032c05051b78a8a140c29a51b5838e07ea8d9c03d082e3b0a4a9c953014146c60438b4aa2f700dc06d812922f546be01791ae8513154c0dc427f84fe172c14451af898e10123d1c1110f460ffa8d6c2f5020d06fe2aa81bea3573a2408651a98286039a8d3c5730b65252e4a584eaa34b05141b351a3828a461a49dc93b036d46868ca8106a33f0214050518f825e463a7b6c1291eda043a8cec23f00fd45262458510a153049c8549148a33708c41af51998106032c05d5197820a465638d873b036d464e0a28ea2a3231cec0e0518f81ea458a199c43d07bd0cb6199832d0ccd46361df8c3ca3171a6c3725189891614328c3c23f06d1461602690c2a30707341795181802e007c03f4cf79eaa33da8bfc445014145f603c84fb091213f28bdc0491e3945e6077847e87a30f441f7458790021f942c35177809a0f347f75175847e16ca047c12f21590236046808f0bb544f62b983eea17f118c05d4b83852a02e25bdc22d22792d2e23080ba8dff00e437f4b418912137a073c03f01ce01fa3cec40f079a0ff41ef87930f390e9e1d390be85530aa45a58b7b0a362d02154cb8316950a7614e82a90bb545ce07b90eea2e312cc0874f8f81ee0bec083426f843a3e3a134c2690b7609ba1eac58b07a945be3be8352a2db1d540ff4f6b820a3dac275516b8432071c0ee5169824e4292002c7951d8600141fe516788fe45962f68458a2c706e475d8104a2c300f420c8ec2a2bf021c05c515d97fe1604604515b896630ba8acc0911dcd45562ea9154994b0144029909698d3055c7734c05980a31a465282fd1805455e0668beaa2ab0a1c81d8284a2a72fec0998c5ca02b17e43279014a2a310fc06b80a4a29f1604530514d85f204c4083514b824e452607a810ca28f195c331819103160d1a7c7c31f06a53a6e74d8cd7082e33b2789cf131f1e31da8a2c2fd20e5450609b812f181944fe020803f050d42d606990b1810a027a81dc55d0ac6423a7b9c0dd019e2faa7b1c193057d3d4617e8a6a980b3d4460282f717f93d4617c82fb18d53c5e18c83609e27089410f8c669d37107c20d8cd09d33071c7a84e8f81a6036c5e54cf78e3642d2659c039007a301a646cced0aaa33e261ec089018d2d1e5a38ca1043632325a3c229043e31ea5a2c72b021d2b1660484b317ed2b0e3f8878706ed2b0603d807906d126665a48b470b3a2d124c7c10f1ee213aa4b8c0cb1d85255e7ad80b892a71c1c0dc493ba1be1ce22b7c55d0ac615ba46bcc3d186e0bec5fc48bf8ace315a44fc129021d226e0268049184d224632b86610abe158420384da90f7341467d86a3196d1bc643d86f118b921ee2a9855119d120ee2ae8563047207ba3f7c55f0ac2130420642c3851e0b0a3e0c2d3047e18ba3bfc32318311bc62a78c5a8b5331dc60882fb196501a6034879907c9163e075847e8af71d34378456f846e07ba277cc5118960bec5fd435799be33dc2598c2c86770b3431743398dd63c4a187c3fb19c10a661d582078cee1b3a102c67f2075040629785251585017656085291589016602480591a5d016e2e285cb057501665f98bf5009634ec0268d4b0676163c3e080ff0b16081408084ef00b235442b88339040e126c2ba857b0bea44f202cc4ef0aca08140258d3b21c235045f98bf5009a352c19d858f0f8203fc2c58d550afe016402e805b0d4616a43f787af0efe1f0c187829902460c741ab44ef840a012c69d90e11a8201346a5833b0b16355475f8d390ade13bc6a8456f809634ec1028ebf1a722fcc5fa804d1a960cec2c787c101fe162c6aa81010ae20ce42b747c1809a352c0258d3b0676162c6aa858f040a04045fa8bf30ca619f48708ebf1a8234e42778d510adf126c43d8d4886770814080804b1a7601346a5805117ea2fcc2b7833b06720cd46a087c1098e2e6c6a8867d1d7e20ec69c84ef1aa91f066a0804b1a7601346a58e8f1a921f0433e8ebf1a7220ec6aa887b8ace13b444d483b846616ca3e0c04d1a962fd420447798bea15d22b7c04b1a7601346a58bf517e615bc109802d039e1de45cd8e9902451de60268d4b009634ec2b78213005a15c46a88e951a720814080867d21c2350427785b31aa915c609f84c7024515be0258d3b1d2a34e40268d4b00fa15bc6a884c7081a00bc091456f809634ec1188d410466355410284ef8d46227c276c2fb1a550816080804b1a7601346a5810b17ea2fcc34084ed099e131c5cd8d5105b20ce40e782e3040a084c10a823304623dcc6aa8d410d4622fc46b8999131e1a3c1d9832b1ec63bca102cbf317ea01346a581010d0213b45cd82e3009634ec19c84c71aa2133c6a9858b200e35542778231040a350435188bf11ae24ec4cc887b048e14c4301882312e2051c0a944ef809a352c0258d3b0b16355408084ed0d02131c6a884ef1a663a6c3e044ed82021a040258d3b009a352c5fa8bf3120613b409e813f1d3235046a8858b0d463552276c1010d02012c69d804d1a962fd45f9877906760ce4333848d08090a6602c805d027604fc6998d51053213c2187c04d1a96016402e84ab098e13b46a84101809634ec0268d4b0202) (ReplayFast.packedGroup 6 0x1834166904d1f960a0490490150bf21aec33b81e30cce0bb496252cd8bea092430682cd0c66163c14252cb82b64aea964c24924354b1e7188e350d46383a962c5d9086210cc89f8032a58719dc2bb45398d3214e419c52c182da4aea95fc5eb0dd61b1a95ec1d506014aee29d8152a1af48bc86b52b98c161ba295bc04106314ad62fe8e6ea56717ac367520987864822355c59b0d55170635885c0a5630e8c77d52a18d6a39fc95052af8c0a3b8a752cf2b1d4a1442894c3c31d653a7e35d860d1d3d42563c290948b83170432588031d9e425641791288b83170484a52ad836606bc04880c69e17183478551d582b24752955c0b102f94aa611782d6a54f14fc37252a582c6398a951c3c50d361b8a6f2c69b078a3792950c64710014a7e2d686309def1a6429f8ef6a53b0e943fd529b8a7a494292fc42d1d0a3cac752c4970932497c2ed4455808600fc039916708a91fee16682491e0107861d282e3049a3a943fd81e102b9397e1e28e5ea5330f1429f8e5ea4cb03d409392649dbb0f1476e5297836a05e2945c60f0b2141362fc90152099005600a810e8c271a64309928aa52b19dc2f8857ca52714fc374528b8a7e4a2a917c043008215f286bd22f21ad4a461e0927e89ab1a6426a528f87823cfa946c61325170f1c37452898ab617fc21487f0a50f07d47c452858b5a4302828c55b20a1341e3508d06a5071a8424a47ad8e3a1eb2940c13d1e4949fe0ac9038a4fb174c3334eeb85ca3baa7c6c3a51f19191e2e0864706e13f761718fdca4f7107c37e527982da488a93bc3bf070d49d621287f0a4e7181c3f852718b3643022ccc05300aa16623a9c1fb0ea61caa937c39f203549b60e48210a4d70e6c80d52698176499e7ae81b892a702140698952a4cb41b4086526381ee041a930cebb0371493e2ad924ea4bf09541288032a0bb0f0c82e525d8fd2339a00ac0150e553c560d881af01863c5292dc55b0bfe1fc292cc4910ccd495e1768032a4ab2dec17584dc8b2f1a7c2cb52538bee1272928c15b226d493e3488802a49b07d41a4833e83a70b940e9524b8c1e1a5c2c950e58dfa43920e9c24b03a549262e485d9050d491e0fa8592a1af0fb486b50478cfe411a75ac3bf1d693a762f68e9ca48b1a747c4524380fa01e416b524181d202ca91fc5e70fe148f611d82d6a4770784143523981620602807c399201d48de03d807906cd48d6286850f0cca17641c452338e021f62918c23b06cd48be0f28032a45b166c0ea8576a45701542018032a1ef083487b505d8d3e4172410c8210bb2143a914c159070d489e0ac9222a44b15f489c81eaa4470ba41dd838aa443094c1df838aa43f17bc319521d841a1a7c860833f0b360d24353521b8c1a0b342f7862f0502166c0ea856aa4333984254c4a91d4e14422b5c5dd0ce215aa775c66505ce3bac2895217892e10c42855215885a02c42fd8458a427010403b807506ce0c42908cf170625074e0f081d2a41f0f24906c15905c63f7a905c5eb0ff219343644ac38d6a2b0a3b9c1f90ee63ed62ce8fb4a413183412482cd0bde0adc75f8280a3ef207c2df91f6a11f101473047cf8bf61f3c84782849db33b647715207a2063cc4829511985ba0e3c88c520586961a2435345878ab6161a82fc6bd20bd39be3588e6e929710644a5516f844645ba8bbc40f22ed00160268004a2c704bc8b150f1826243c2887c67d221d125635e849488130154204512d8d1e44b27b6c0fb1ed9473634191cca407151c8c74101825206e202ec10100b9437609490dca23f180c88f50958b7a42527fcc67d1ff12e662e38b98a3ff0b7c8ff51fd8bd647f28f2c13123c93d4e0288f529f1f04c47c751b181a246c25a5c0d1169542fe06890bea2e304b48b85145843245123e0c5ef0f8147a60978104a133032c84c50ed843e43b287dc22321f53f863428fe0a34f08e48d3518d847247a224ec3a90939392e2178e4aa2ab037c8c65073843241ca14cc5f10531449e2e3915499cf17fc67350718bd2449a7c3c23520e13dee3458f8692af19f47bd481b8d16206a404c1271011201e3458806900b1a6440247ff845e1ffa3fcc60b0ff11fb635a87ec8ec3033c16389570ec1204e34d8812a22b08b488a4059808e016261ec0df1879407e33f901ea40317dc7334eab80823aaa896c3b3225a20a28ffc24507660dc2737c55b1cde3bca8eec2e723b905767748f3d02ba0e227b5c1331ed547f61d586eb0d9947ee1d586cca3f307140e1807ea3ef3a441b851f58b6a16ec84951f38d3e16627a3c23b1e8d47c611a81eaa3df17dc36747eb8f261faa820c1eb208207b28f6c1c703b547ae12a82b11fb147a62b981eea3cf03dc09981048f1f17bc318400b807a1e3c37e800b07bd000e0008003029d1c1e3838eb6a3cb0bec084470d8e72003438651e3851e457a8f0c5c50ba20a028efc04301d6113403f802507dd46f607280c69e6703ac8de4099847a3cca04bc099012e176a8eec2e50065476e072847e9ea704ec7a9494b92960f7a8ecc613078e1b8a752cfdf1d4a475e0b0815d1dcd46ae2f58f36857b41e407d91aa856b0af42e882b4a3ab0eec81c42078be2081a8e9c8350db147462b0855d07e1473e2f6823d0c52422422851cd8cd618da725c0ab049e026a411c2471045353e6a78e5108c2392a8e5c6090b21)) (q (ReplayFast.packedGroup 6 0x121c00a867f0c46145c57a462395e6208c18186890d7627942169215203247441f8849725c609043118f0093cb2b3c4abc51b15e9208e335882f0fba1a24102859b0d4e0d24181903c8cff121c00a85c1072228ea243c01506061a2416f86b5090e19fc41186ad0a2e2c6a411c5c10722145c520467f802a121c181868905be1ad433f86810d5a2c4424584a722261de60ad85108d5b19ac2ee8fa68cff005424385c107221a244188f7d06061b445218a3f0ab21774245909513fa0924376921a890f17041c8866b105e1f7418186890cfa17d49178487069240f4443867f0a3228dc73e83eb016240040f18459085e3be233fc3030d1217041c88487069240f4335882f0fba1ab48018a3f12ae19fa356c2051e8619fe51b851b1481121e33e866b105e1f7435486a709c2166c1028f43146e146451f84858916128a00ac01515f90c161e783ee802b2c8418280150606145456e867f090e2ca20f3c67d0ef1005600a882f0fba292433789e51641039e98583c8802b2bf45908015060a20b473f830307660b7c484848506920c442438b2903ce07a44e7824506f2051c3408489094605ec0bf84f301cd121e16f8689076620bc4168e7f06061ad42ac866d100614148088fa6890b0c1400a868109121a24782882f0fba1aa4356866d0b3614545948f4315b9005636886ed060a149425583b3063a0d849708a49105a39fc41787dd0ee21dac1d9868905be1ad41a5866f2232388c65a8803034212142438d9f02960052182cb21060a4c9457e8b1707661b44376831d06d60f249708303220e404c0bd81471046286a182d325162e1b44376882d1cfe20c41d986b5060a4b34122911916522bf45248ff9220e2b7457690d108fe33ba182cafd0d6a0b7c417866d0d12156440184810aca1f7418189e5060a4c8c216931c93cb1a2458589e514914b3657e92cd1ff22ca2966cb290da21bb418192cc9ec706547b153279c3e154c6d552cda59a273a19dc5ef0c1a0cea970c31d06c24b845245325a5962c5a991c66d1f4d4c86868847ea25f17f43f84cef865611cc677432b8c0648fa194c48b0cfa4c52182c3030d120b7c35a848b0d02129c1f783d1242e4b8c28f85bb1f4e3ce20edc473225d0056344832b0696481419483270d5204b4087821f0e5a1c9c38d8105060a00ec00a81daa62b1f7498a529f8c124a7a98fc5170a36275298ec5bb25c519fe33f83eb221e129c25081450cca0c527d3c6810ab220c44178f7d0fba200c2409029094e13841ed8fa6a6370fac90a5319840a400c81450018cfa3d0c1f5859b2002127a7d3c56d0d5207547d3498f825a263a195c04b00920caa98bc1c9231949d62f192749ce315642ef8e70a62719bc18052f98a0a200a896c3ef094d42561238e7108464b8a739c3930b8139c635a8605048e1fc2365c67b0d952e3633682df0696075c88c838f25f21e120fbc66f24090056344832706521aa40fb812d002927a62138e7093cb139473944ad87b6129a181c38d095a17044f4830313ca2922225d0d108950c0e1c683b305be1a2484a87dd0ee21dac849834b0cde4814181830106520c9c10f81db0e42470a0edc1c703b52dde21086fc93d30e342e084ad26250ade124860d059a0ada4f2c3a5139d1706344866b25fd12b61d485c1095a19bc4f445c1895a19bc1c68245225a180c1d48a38895b0e341d982df0d1242543ee85c1090212b433c89e506964c524f2c9e5075227a61d589a493cb0e3412291ff225a3b3c301883513ca3ce44f3cae70a4a2b924f2c38d23fe3b3c41a8f390a3e1a241d982df0b82120486441db8eaa1d2c0fe8fe103b512b61c683b305be1a2484a8771262e0d2c19381f50fba481435484ad09ca1dac18081d50b3617ac9618b770756279c4f28fe1248a27a25bbc24503ae44b45bb85fd248a2e3298bc3a914754c5678286a8895b0e3434483b305be170484a87dd0ee21dac1a5920506061aa419480f5084212b47b55313848a44b43018aeca623180c29886daa61f180c29986da9447181451152ff85be0ecc8fa86c325fe4c02986c5c90b9e18ba985c69d0c22164a984c07b00f20d9213bc27104ee176a511c603144516563048594a60f3fec2ca48238c0a208a982c0a9085e115a981c24d05ad435e2f4867f21ad4c068fa8ed8a5ff207c2df8e9110514bb64138f7d24353bc6778842d0ca24bb40d08510a5db4bb436352fd8e7206ea97dd2e710614b4e30492d2a48f183c34b9246a5f31dac18052f78bda115297ac3870ba23bda979c051009e06aa978c4fd09b54bbe1db92aea5db194428552e387660b7c28585110a3e051c97186d6a5d719343fc52e9848a44b23e0c23723c21f027e7c1f90f0a1dc419341bd80f6030c7e741bb8376017c0de52d38bd24b4a914c253074648a2973c6b5048a48fe212923ea5cb14cc57352e39d020de2970c34b1c2d495633b857d24aa48927c9cf931f914b7e0eb90570fbe0c1a849c3b50c0a091c84952dd82b63a0a96dc5d905754b6605a82bea5af3a443ec52d58cf60ea436452d38b5a18ba92fc60d0d7617b492f5273885249ca7accf5902253b1e763882ea5a3174414245758bd215d2967c5ef05050826104833ea58b17bc1424fb3872609142f28fb2a0630b748189102a4af1a6c95c51e3819e478a826c2eb24ad3f2e2fc86bb0492) (ReplayFast.packedGroup 6 0x48843318f3d1d391da60ac817a8ad3029c55d86bf1646427c28b8b1922022bfa165c1591fbd06f61cd8681204104967b490b4814f00540de82cb0cd6287409280a713a217941c98cef0d8504961d8801515fe19ac16f86891e16292c31192070f0a17740b585e30fba2cac240900115bd029e0de8015143a0ec4488890d15fe0b2c33586bf063a0dac1e486890d020e940538b2b0ad20d24188831503aa1994092856b1efa205478286a4824b2bfc4868911014e2cac2ce8125166115a6165801515fe243448880a7165617742ac8681037a28741d8866b0d7e0c741b583c905be1ad43448773166204943538815101e3df44008569090212b2092c60915fe0e9434082f50b361da43c79231024a04f40a28b230dda38f42728d6d0b82362a3c7c311062a445432d8f888ed317bc2d8c6ed0c5d168e250848d07dd029e1d2901f014e411c1f4909c865303d437f42cb837a005416f868915fe2cdc50e8679240a0ec487a92b321a2292c1c6880b171a3f3c3c28b310ed616b477081d5262506f600a836b063a06f435f85a306c2434478582cb075a1bb470742cb802a168c52581bd1e16434457f866b05be1ad434485ef05962c342d8867d0ed23c9c2418b1926362b7c736832910491da62ad85b716621b0c2d68825211215da2d8c01505962c342d181bd1e164344335868916563ebc41287dd21290b2e16685ef002a06f4488890d15fe1afc306831d09121da4595867d0dda18cc31792d30b620b2c03f84f309451da616682490bde00542d18a4b037a3c2c868866b0c1a0b7c7d788250ed61f7418081f703aa166c141878f0162163a2d1c0151222243457f81bd0cd61afc16f86b50d12444458687690b4627442f282450d86209440f8e910fc6051c90d84831632497c90a521b8e0241442ac8b31165616b47a1909e8b471afc37685a2a42b1afc84f5111802a06f459192cb0a2e2c622d1c249074a4a742d18adf16564bb473647698d7e0e4c4e8929d213d168e12482cd074a44420dec28b002a0b7c3448aff166e19e490290f516464acc4e890d114960e34122866f0b4606f45958b0d09ca1aa440a880f0fd21da418081d51dc2166c2d68b3119ce2bba905c4270fe143d61d4867ea12b1aa42728b228b273b845bd85929e4f19bc32588010ede203c79350898ed64af282bc3a9040d3c9e180922d0d4d3c2e1c88a4a8f830b4c3e04ef18bee3bc274ec6bd1e1539ce35d8e9c921f17a494f490b8d1a4c3a415c699254d20662f090568fb71bac90541638746058c1c486531ce620aa3acc04b21e90a1e3298f26837b00543ed81bd166d029e2fa83a5203e07a4143904707d2029c8ee41bd837a46ac84a41bda12a122433c828b002a1a2416f831d0c1a17ac959849d071a434490a922f0eb21a9c407891114962cac73f876922320c041d781d5258615f425186270b5a16c427981bd21111d662f38245002a17ac24e90d10cf24acc1c6920509121a2416f859b2436243c4858a4b16564b0c0ea8b7b262a0c0492287590ede2cc4135826d1032167c2d080d51f9a13a4354522f848a0054868828b0d120b7c90d85a3921e242c2d18a4aa43700545915215802a48144e84f978bc2415c0eb8f968ff717b431747db8fb600543fd8adea40b0eac889c5f91ccd168e2f081d706021db43b78f7d0eb6206482b8fc904da1aa42d285a301aa13a47e647fb802a2cdc00a868905be1ad4929911321a21fec84a8679091247ec4e88a4b165609142ac81d7262a0c043c2876725961f8c3808505163147ee2d68f42a12b005457f47dba12a00548fd87db166d3d7e2f6860d01620b34124828308a6469c3c747db802a1a2416f925321a21fec90287db15fe292c2448f5e8fb700548688a4b16561f6c4e847fb87561fea902c01516613d7e73e900103aa3d7c40747db8bc2167482b87db1fc147ee59b9113871a480457f4fcf85be3f3c31150d18696292a84ac01515bd41ae2fc91faa07b1a5c9454b8d802a2cac5c689d0a0230ebc3fc50038b92056c287429f853e4aa27fec697200e4a2c28f8ffc8d970ea43654ff98be248ba7d3c5ad0af13e7603c847e9ce717243674cef9e62188a411c08721351ab63098a108c470b7c7ce45c181ea41aa2dec24706e114060ad92aa890f2bd42928af2860717247334015890e00541d986891dc6180c181867f15c1121e243801507661a24771860315da39cc4df44878d12005497783b31de61b4437685010cd619b45978a1b090e2ca2280c6d10dda0ecc34480151dc616f49778f3906060b7c35a86230f0e1e147be88030902170428086ad162e28449648b108d5b147c86445c185be1a241d980151e72188c35a8ee30b7a1e1440187dd0c062b84240868926320ecc34480151dc6180c5768a3907221702311c51f1dc6180c2df8379028e140c572918915c1121e16692d2802b121c00a867b06064aca243c3b3105a39fc2438303002a188c33fc5eb1ccd188e4e091191475121e00a83a7002a17e418184870cd21b3a243c487002a17e4417830307660b7c10386cf0c9a1f743b8868914762bdc1a592051fc20c9c2cd928715f1121e00a85f90606399a00ac3030d120b7c1b580150b8239cc2438f6f138219ac41787dd0d6a1ab44e48623138a14644de83eb1e86400c25046238cd620bc3ee848b200226f428d89c6890f)))) (q (q (ReplayFast.packedGroup 6 0xc3e80a89d10aba2cac0eb8261269a292a076c55f0aba2cac9a98b35061e1b2407680f118c226546468b228d93157c2ae8b2b26a62cd4364899589c2157c59886850aba2cac3368283202a274433185630d4a20547be88191496228e1d4908d15fd1b26187855f0aba2cac9a98cf90d9218ac591854f19d91b26187855f0aba2cac9a98b35050640544e8890d1222171c32786c910f64cf411d8c7703ae292c1ae807e861f0a0c2e3864f0c4e1b1a141c55d0abe0a0c8ba935518220c74451855f16624d542b08121161a10341878aee92eb2cdc7858aba91b315742af9174914742a461745b18fc62ec21becbbb189e098c62542838b62198c3278317166e24342d8837d194a17542e388a3050602c456f93430a322c62451ca4b166e1574595935513a2206443ec7d1104a39da1bec5b10cc6193c1be8313180a292a1bec37d073e198c32b837d0b6209e45a8833f075e0b3484b85d30cc2157c8ec92ed1336228c4ca887d11b23f4409086af0ce6414c16e850b12ce1e14927897486fb16c4331864f06fa4d824adc22f0fe50df64ad85d52446329432b866306fa475c19f80732551256e65286610c9e418c8eb8043094e256a9b1c6630c9e4d8618b83aca6a3195c33193508b634d8481d883b0b9a171c2d85361a6aa198c2ae864f1656399459b42c9844e03641645351a6a20cfa9afc4a709ed4d7622683eea6b7154c66d4f4d8aba158c02082351e9a07b29acc55f0ac2131c20653578cc6193c81d933d0629476665286570cc60b3416982790fe6476419f53558aba2cac2af93539662167459a50978cae198c2af856306821ffc84b48bf917e312a9a8c18d06854d0628a8baaa3b3195c2ea86630b8e0a0c5a882cd05a60d0c8ec811d26812d462ea85c705060b3416987f28fc71f8c5d1851b16a14bfe2e985c725fd4d0e2b1856126854d3e2e3864f0d8d4d361d48cc2a6970b741c88300a693171c32781750d9d32de63c8cb705f6304a9a3c6570cc2198c32e864f031a061c7ea53458abe1584203534382ce3caa9a0c1a31fa5476632b86630abe158c10891d8a67f195c33182a505420cfa99ec55d0ac609cc99dc23503d94ce60eb8c789f570b7433a824503ae3f247d58300824b315c5e38c4101a604bc0925337801a47a28acc0fd22b14cd62e585d10c5d411633d92b720894cce09781b6a65b3c34996533181da48f27e3c5530aa2394a786c0751f8e0eec786823123aa0da2997c4891df94cb67e383bb1e1a08c435082e91f7604848ea8159158248841c591f904b2031c0d54e87a09a3a1a995cd4d08ce3922805ce551c9a11846a944918922402a991c06f09f613f434c8489264539ee3428e7a9f9f180c7e753298c1e1a5c2cc46438bca190a992ca8d0762286a8d7d1af0ae14c8e028805509bd4c7635082eb0ccd4c6e25784b31b31238647088e300fd49a60419268a63311042319098a62b04b484d531380aa01fa22ac5d90b96115296cc5f90d9d3ec60fa92d88adb20b473f882f0ed620c43ad8f7d0bc2091416e838f0cea075c40c882904d60c0493b83070ada106c1148fb09e833d04847524f8906493a987c13522610a5e3008296a6170e4c12292c3876a48a630286389cdf17f412285e71cdd41be1df9228874305642fc83a1049a41bc36751d9867e06641a14ef38d2e476240dcef30fce206a93ec5ad258518f631e86c29dab1a4476a45138d7649f428946db8d161b6a225c44b02f14c06740890aa5ff02a422c4eed8ab217747768faea12315b43e888251f5d1e062af855d0b651d7e1d492b28c731e0431c863d212118e677186390f010a5e1d8862303f21d7c14b52ef847207b292cc2ef04ae0e2a8fbc67b06320c5411b90229dab17fc76a4ecd8d1a18da3c4c08b0065192635d92588c83192432083b50f123b328fad1f5260247dc36151c5885a4712976c67b00820c5a971c1591fb92db65b28b6c951f15a454752e19e6216f2966c521257b149c5724a938a42149c5494ef78c163bda74cc04b1d314aae2ce8ce69db717ec76d52a79e623eba3ebc68707f617fc3eb4ed18d0e3b42952c6091fe149362ac924ca53f072c12d51338d0a44ca945ce010ace373a765c59b07ea40f25b8cb711d95201e2ce8806a50f0ed41db8a76a4372a4c00a8abc958f2b1c00a8a9c8faf16743eb49e593ca0d4a340c349206519ee90d867b0d02194457a85171d0a2bca93bc26d01aa09aa4f2c5a50ad7088c2b5467b8cf61a0457e868113c9495e28c8af2a49b17847494f1b826a070478d8352a45f1094738521b8d0219ec57e457b8af6080290ac39325fd190e12183628b7f1b6436b85bf0c85478612392729713145c5c451a18bde4784319506d81ea049c83650558d62180c21287f10f0e20c482a8370a22317843f850d1825e46822c2c8250fba209c3f486850cd2194c3268585249a1a9a7d2cfa50e31433e2f68e9ca16b180c29886d2a13f0e4c8e6509d8cf2129a84acfcd044e08a43534e8582b63a12844c15b1e45411e1e292569fbf0f148c54fcf8d061b4a2bbc67d0aed3a6610c8e989ed31ca43a890ce9e7b020c05c4f278086013c0718f4699df10b497b4569814e2aec0ac80a7157615a459b83a319de0e2432992b299df15a459b80a715760e8c2e58e6715fd058e9528162971b094c0ac92768fc7146456f478f8bda) (q (ReplayFast.packedGroup 6 0x1d8c62b812f03f61dec6638cf7051e06745f34cf783f63f323bdc21b00960a347e64763858a325c071874703fe320c3878f550ba619842e3864f0ec62f1c0b79349094e114479582a88ec7027418d830f01490c6e2ae856304ba098c8458c6e858b038c3a381ff19061c3c7aa82c517ce0c6c5e380830ef6315c04f825d0d0a1d8c637477b858a2f9c18d8bc70106038c3a381ff19061c3c02581fb19a23d5401c812f26ea31bc8dc82190dfa1cf438880bb08e606e218dc2c517ce08ec071874703fe320c387804b03f600e42ae85631f0e03a46378219063609e40b982d718820a2c043817518ae04bc37e871101710c6e2b1855d1f0e31bc162823b03fe320c07187470e3617342ea86630c9e32e418c82fd228a09743bd808b188203dc083812f024e315c612933106360afa3bdc5d30b8e114492042c581c61d1c0ff8c830e1e1c6c027877b18de0b1462b812f19ee00fc0448ee701e63d3465c900f85fa041a7a6c5d30b8e09e49bc4cf7807207fc64180e30e8e1c3c3bd8c6f043207ec02582c518ae04bc37e873d1d6e2f1a3bdc04f0476038c7aa855d0ac601042b781ed1f0e0bd412e8bc719ee42c40938c4122b23092162c0e30e8e07fc6418c6f058a2f1c3b1c7631972099c8a24763978e038c3a381ff19061c3c7aa817118820c3c8cf42c582ea4dec1628cb88e1f33442ae856301ba034406b80db192e2f9c5e38c5702ea3e1c9bd8cb918de0b1612e914483ff07ec66882310fe607fc06e80d1192e0a845f341ff83fe163419a8c25024e1dd418e80391d861cac8a541ff84621fcc14581ff0e5a1cac3b28713058a325c1508be7017e11849a28cce858b08c43f9828b0aba158c1108c6f03da09741624409863a452a071c72701c607fe9b7858c81c7038c612872701ea195c331865d0abe193c0ff8cd3112210248b88cce83ff038c61287270cc2193c0a2880909564d7a0fdc55d0abe07fa071c0e303f6325a267c0cb1e79038e0718cc7099e03643bd44cf9906086c0718cc71906012c01c855d0abe4e0c097877a83ff45d474d40e3827a038c64181ff051a48c464b41ff99061d8c0fd8c97043607fc66880dd058d07fe66c8c8303f6325c2e683af01c6195c3128cd703fe1ba426746c998ae062c5f344cf86c24b5c37641ff8e9e1c3c2b090ab034a333c5f390ed019e003c9b841fb827a48c4071cc830e9e195c2e6855d0ac60c749a88331099e1ba40768cd911b2335c10f81ff0b02333c07181fb038e31bc11b81ed202a1bb2071ccc70cae173437480ed027a17543318295051a0ed45f38c970476038c364819707151b26463931283ff331c2af820103fe0a341da81c7192e2ad4637903b201e1a12267c4cf025e063c62b44cf8662331c18e874f007215742b186c91e9a335c8318cb32716071c63780410ade08dc0f6830d201e32e42678be7019e032c9c344cf80a2157c2b0915918820db455a8581199e133c2064f4d9e9a0cc4663813d00a20c743a7938918de071c9c5d0fd034a2f9a9c4c23f008201fa9c3cbc71f0e325a364c21b043e1b2464b4f4d827a01449c38219043631bc7a68c96a70f0324025855d0abe4e0e37c906322ea335a9a8c31d0e4e4d429c0c4ab0abe158425a840d199d4dbe19a831d26a3452c6124cb38096087c37c4775809601246418335184907d69bf8775069207d49c09351196630949328c06996706340c58cc726de2f9a3bdc18d18ad1dd61a493570eea0c8c612877b20c61b263648cd68ef733649c18c5706924d5c3ba831f198e301c63782fb0cc6193c18b813119660874025855d0abe27f45218a45054a2f9c0668ec30ef60d64313859d19ad418e8318415270b4d64667538386924d5c9bf8775980e04c410e8c6f038e0bec0fd874d0eea0d4a9c0c2f5207631bc17d8c06a6ff0c8c18f8c25031a331a9bec17519714dee2e985c726f3114484253779eb63cf29bac68504ba027a9b9c26720e54dbe2af856305160a549b753718abe158c05c8b8305164dbe10a8c82a6db2c440eb89c4a6d7033406c8bdea6d323d440c884aa6cf08cc3c053658b9a17540278053057d4d861928c209e97157c2b1822f0425323664680531e951dfe3bf8c509e9717342ea83bf1e9632363318c8ca6ab068c08153538abe158c1198212a69b033405c933b9eb61ce40db5339983a30bc2c08c268eff1dfc626515da2ba3042976cc5f181e2f3486e8c2c87e74054331855d0ac615841d49253211a0fca96bc5c70939493e9278cdaa447488c62c524f99da16046435223989a160463051d989464742831c41b0842334a2c6c55f0ac616327e8c407199d3c2e667856718e103b60768994994b1b3c3764c8da3ae48825c9c4451cd52a5e54b80a717252d466828cd90ace31e24cdc8bf18c126565478b349147206496b91188d9308f43c046858aba158c99d430f978e110466842838ba615742e3856108ae0fba076c283202a15742b1855f16564d4c076830f25de27443648b230d0a228c52581d718e6153c63a48a38506157480a86630ac6228a342c28301da40542ae8b350abe2cac9a9830f16621a1433689d109c21a943c0881500fa3df427e881921ea292a364c283202a15742b1855f16564d4c076830f25de274431286c92672292a364c2830b8e4b52187cca1050640542ae856315fe0c3c63b90f503e1) (ReplayFast.packedGroup 6 0x145c59c8931260a00cc079831b169525b633085d3028e1444237855d0b8e158c327896d16ce2dac80a83f30d9e277c52d81f103ae312c0ba828292db26ac20880d10a2a25b423b49af8aba15841f749ab8aba15844d5843707dd26ae20880d108ea25b63d58f5b236124ee2af8588910b0c8c45947f38aba15849ae478981da195c330855f0b12137c5b287639ece3ae23a3cceb08c2337a1abc3570e8e12bc2588c268e8f337425a8c2a8e1f014407e81d88d9319842ae85610c9e128c1f8458d88c6119c66d4359a142027a18dd135029d0c3e39292fc8013002460342c58cae1984161c05100aa136a150c0fb021d0a16038878083eb276c98f89d6834725b44be851713250496027903e81c704a407d893a8117157c2b0840c801300240718ca9044e088c64b935718dd00260928cd101c632a40988009184a03d40d18bc703ea041c38f808b0e9203743878c971906425c7a541f581c632a42ae856305ea0bec17c8c6f197209ec0f841a38012309407a812519a2038c65481310b9a171c06b808b020e0bd417d8c6f26ae20ec318408b81ea012466880e3195204c401c855f0ac21c6438f87251d863a6c2088ccf081a12ac088831d06464d4c6414009824a33440718ca9026200e402881a303ea1c7c142800917ce011c37c8f55011631bc17d8f8f020e310407982a103b3158c2b0803f0f11022e0928cd1050a00e40d180e3195204c40048be7008e1be47aa81f50e3e01442b185610082076417a810701e603dc0198c4101160a865e3830f237107660719357192e011c6548131007215742b18ebf03e2320c12e82c280130494668828503ea1c7c0d1805101c632a409880390aba158c1508c97001231bc0209159188203dc08382f505f23afc41d81f11972320c66b825d04f632cc5e38f55063500260fa871f0542325c0928cd1050a068c02880e3195204c401c82fb1f1e041c62080090026456437c803f0e8e2f1c13181d88543038c654935718de3e3c0cb8c40850b034406d86c883eb0494668874903ea0374068870f192e2f9c641826f845e0a843f941f58072049466881a301c632a40988ec30096320c00480e3195215740fa8ebf18de0bec44241f58cc6157c32782f5062e43c418e8e9483471074208938519a504960718ca90262198c2af864f058a049462080f703ea0bd418b810726ae1c6464b8f5b03462f9c878831d1d2a478c64141a3824a310407b80e3195204c40fa82f5020e1c843be86630c9e0c5c162855f21e20c7474a8c8304de0c8c66381a3184907d60928c4101ee038c6548131050a041c38d873b03ea315c3b18c9701b206da0fac125188203dc0718ca902620a1408387190e6217342af856306b207d46418f4b045e425c108933f17ce063c0908e5f010e053c5b28cd486b316346378125188203dc0718ca902620a14083871f0e16325c1ac8bc704c60c6a1accc970b1a31bc0928c4101ee038c6548131050a041c390877d0e3e1d2416289ab06b209849be435981c632a4098855d0abe26bc4d8907306b2320c66b8ea1063a4d4a4d5c58d0baa171c0ba828086b3038c65481310b3a0d622c6c125188203dc0718ca902620a1408387210efa15749ab8ebf192e320c9bf8ea08637021406a809e850b049462080e319520b1409880390aba157c2b1856105f60be46378cb926ae20ec0f8827b192e335c12e8bc701aa42c42c68708824b038c654812518ae0a1417c817119710a1607186610cc6193c66c8bc7050a31bc18b831b1972449c13384a713550a160928c5719b2038c2ea855d0b8e158c9ab8fd103e205c41424fd181c6198c32783150637049418d4cd9824a05bc62b412581c632a4098812501b2034c0668c97178e2f9c9ab803f02e6013c0cf9159180a335461293810b8104960718ca9026204940db42c58456089c66b8629192d04960718ca90e7a04946378cd905ea0b1266cc0e319524d5c64b8227026200e42af85611076335c2c6d1851fa10b160718ca90e761c6c098810883ff203c35241258e761c6c8f240e399b20b1464b81ff18ae0364097858d024a00e4330855d0abe193c3128cd70452038c61290631d861f0c8458cd3094a15445c38b850b3a13c2845c0e3184a04f4330864f094e13f2071c0e319ef1c6c8e1477584524612285c083013d07fe1628c9703fe038c7aa85d30cc2171c327817102de32e45e38459094e1b3c13280d5013e020c5f3819f0a160aa218dc17118ad0b163b1812483ff0c6c0ff8c5701c63d5462082c5178e03dc092871b19ee041a18dc0e31eaa31041628bc706361dd464b4cf780be467c3bdc43722f10c6e06a831b21611dd60ff8c5705ea050479247638c563362162cc410ec60b122c6c04b0eea163464147638ec6325c3bd937d01ee038c38d810705ea0bf42b78c6e8ef7050409280eb007e038c3a38127184a3a8c7a98c83046e31bc0ba8cb904c245123b1c125007e03dc071871b04761d8c08381271ea630923b1c5630aba3e1c63782fd26f90b1662b81ff9882038c0fdc71b011d049607187470072198433185630ac207ec0ff8c8300961c3c1628c9704361d8c62b812f0ef6331c67b828f17ce013c8458125007e02249aa8032824b422c3b181ff19060b1464b821b009607ec01c8bc706360492845c2c5192e07fc64180390096038c3a3870f0436))) (q (q (ReplayFast.packedGroup 6 0x18940ec40a383b202f40048bd90146189c46c858d0012076405e8bd901461e046288c4f044e316c06e8bfb026200e42b0855d07de013c02185d30b8e158c1198239189a312c277804b06fa317422b8089006603cc083871f0e423b0c8b78ea906464d6460c437d89c21b22051c6e10c5647443f9856f18961984327837d0146128a38ac2a518791b866308c5b083e2fec3708bbb01ae24e438a8131026631447938c5c8e2b15bc625826f189a012c63082250076010c37c871b0e2a42b461a471584de313402785630ac202448ac8033183203cc3ac8325033a3152370cbfb0b9a171c37081310266314462e8f270c611b8602785610ac6010c044803301e62fec62d8c610ade312c330855d0c9e1c5406e8c4f04de31340e38c3d05160a943a3893f020e1c643a690ed0dc2316249fc2f5250213ba3a3cc55189609bc62680f317f619843318c1902060c940b990df18a61c64807471598c215bc625822518b6107c38a804f0ac2158c0218089006603cc37f8bfa8e2b19842ae864f009a012462c8c190dc33abc9ac84a28adf31842e685c70ade1b849ab86308dc331842b7855d0ac608dc0f685d3200a26ba2b7c04f0086198407291d10dc208dc2b7807f028a40a2370c55f0b12316420a87f3177600dc2ae856318a21b8412e868503e23aac62782f5189a03545fd813102121c6c65946e198a208ac2af858918b21054026855d0ac20fbc21b87f317762fec9ab8131189e035473541d9817a076463140a397f615742b083ef086e2eec02186e10e3e1c2c3a480a5014603540078c4f21f63c9c62846e197f6013c8e18c1922b205e22c6c7f30c5216345dd8c4f01aa15742b083ef086e23645fd8c5102620294384871d02120bd441d84ee8b1b15742b1825d25de0df20f7c5630ac2013c04480330cc2198c0c58185020507660ec80088347157c027805317d22fc45ee8581034507665f9804f0b9a010c32b82830326062c79586e10f12340205ec009017a076400491d100121c54330864f0946157c2c4858d0e8e010c2e9855d0b8e15841f7845702de07ba3d6cced08c233820f7c6610cc6174c0c781030b8e115c0a1855d0ac61584982900502ea00cc846856300e215740f786570cc606547dd835f180a221a38ac0090cc2193c25187150286157c2c486570f5a147c26f84fa8f5b198432784a30e2a1fcc2af85890086195c2e687ad127e05fc0c3818902b230b460786e91996232c85483b301d924fe038855d0ac624fc0f783a503d924fe330864f0946050c02980710cae198c49f88d91e2625b40ca834706cd25b60238c2d0636337c6078cfd01961054194493f80a624fc0ca8c2d181e32c46458323215124fe331864f062e03bc0b880710baa0e2c465893f173218ac80984ab1862304c65b895b824e170249fd36500a601c4327936305ae4afc0768867076a32541478c808fff17841c98fb88f5b198432780b50086195c331865d05063f523d5c0830ec11c563f9818300a202d40218fd3023e404a23bc52b1d710c6e5e48467179907662af858918b211842338c5b18be15742b083ef086e1fcc5dd91b90e121c745fd81792386066c60c40bd8012157c05e81d90b1231620ecc0090aba15840ec87f307de10dc49d909917910a0e0aa8c6883b300242af8589001207642e9855d0ac20fbc2ea86630ac6193c802828318124bbc0b78175269231c474b8cbb07121eb20ecc1d91276338414189af086e05bc621841f01a211dc3d58f5b20f107662af858919b502f600481d9063624fc05e8ced082a0fd42e680b50baa157c605871519921ffc49c895b249e321c15f82951441256e7a5831d066a42a461449398b9a171c31847ff9992302c01c8ced082a02d40238cad045604c43ff8c9b1ee60a447e647ff995a302c67686630aba157c327935718e60c5c17d8a6114be167453147159816198c2af85630c9e1c543ff924f127232b49ab8c73062e0bec53049398abe24e402187fc8e2b33b402380b519363dcc1148329031a30a205ec55d0ac20fbc21b90990fe6011c5e7841512b62f040678229017a060c3f98bb7176a0ca60938328817b033c3f98043177202f45db90790e221c744b640bd9772021c11480cf082a03bc02380b500a23d4c09d8fd301e62ed437f813117863a8c11b8bbf177a0a3c0e380bd21da1d5438a495b8fe6010c4d58bb9010e256c02f80bb0e221c744b68bb700a21ff45e181311769256e3f989a90516256c5df8295178a06345dc8087176e26c40ca8bcc9363140c25a909a93571fcc32b85cd0ba619848e481830312061c5e686e90f1126a63f980b500862ee404380c10e221c744b68bb700a23f4c0798105176924fe2ae856107de10dc84c893f0fe618945e8496da3862ed249fcbcb0ba61754331855d0ac6193c802816f269205d49778389063232f460587ad18e50c6e2ae856118b61fcc1f78bbb086e42620ecc5d307ea11bc20880090baa198c2ae856306360764141816f269205d41c48c3f17f226bc80291d1211a07c461b87ad85fa28cc53283931351076661a81d908de0a0a0ecc0430b8e193c0b986cf0f5a24fc0aa81d88f5b1c3c60c8bfb01a2158c2b0896d02ce2b9428c851723861eb423a496d8aba157c0388053127216cc911431b8ba611bc02186610b8e158c2b08147010e14444d5896d0a36) (ReplayFast.packedGroup 6 0x2840408007001a1bfc38a9203034601449ac8ee701fa310a0d1c55f0b12068a38ac1ef0012157c38b85890e2a310a38bcbe90fde2fba38ac55f0b12067c66f44758012171c4d785d301d2115c314843700ba010c5e7851d2372311c5f8804f033e456467e9203185d0fce026805d025e00e42e3800903de26bc2e980e908ae03c421b8043082a0e2419486f90dfe1c6c006810901420bd45db903b00a22ef47a391e517850e262e3800903de26bc2e980e908ae03c4021822b044a087c1c48bc323262efa1c4c0090b8e26bc2e980e908ae18a421b805d2372412c12e86851e2609bc5ed435392760022146c00903de171c4d785d301d2115c314805d036a010c2af854706a6013c2c4826f1e4e4d5c789828d033e456467e8cdf082a4bb2146c00903de171c4d785d301d2115c314835304de3c9c9ab8f130abe1624370828d0c56017409780090b8e26bc2e980e908ae18a46828bd118923394069838886a70fcc1a984748a3b034c0479065233d11d6074929700b90fce02e85470b8e00244d785d301d2115c3158d0086a70a3400481ef0b8e26bc2e980e908ae18a4078805d00861fbc0cd835317662fc45f48bd5082a4374115821f17c2464c5ee4353851a00242e389af0ba603a422b8629086e0174066835323721c2438e91c30c5630c21a9c89b179e2f245db841521520ca418e821f1e962efa146c5c7001226bc2e980e908ae18ac60940e9801201743f9828d01d2154c60540e9851a01742a9805d00121fcc074856f025e0a341a981730ac615747c381ef18e62fac6228547008e33ac67887ef0c4e4d6c67682250713105449c40e980ba04bc146835302e603a400487f303de010c3308663009e02241378ee701e6040c09f935900fe1b849ad8217047a0e2437f8411082a33b21c4c05d025e00240f7804f0086022477380f3020a1c843be8f270ac615747c387f301b61c5463982fb19590a361a9817300121fcc4d7843700ba010c3308663051a036c2b78c0b188a013c044808f1dce1c8c08187cb0a3a140c0d28cea851b0d4c0b980090fe626bc21b805d0712302c5fc828d17a60fcc38b8f5b0f621ce40dc806508ea24ec2308c0887e700242af91b10b123022146c5630aba3e1c00481ef07122ff43f98c0b06a605cc146805d00861984331804f011209bc7938ee717fe300c081804b043204d49ac8c09082243921c4c00900ba010c1c4804f01123b9c079916287130d4c0b980e90ac615747c380090fe607bc02e804307123d1c51083f30b82305c2b1855d1f0e00240f780e900863d1c1a9817311ae1fcc62286630c9e0c5c2af813f26b201fc11e822f1872310c6238461229d170607b916287e7017409781ef17c22f5c5f58bdb17aa088c9ac8be9009a104449c438980ba04bc028805513b6463c00489af086e01746138bd508220e221a9c0e90ac615747c380090fe607bc02e80430cc6193c18c83f306a63c9c7a3856f00a201542e089db1442309c5ea8c1b1846118417e888c9443463c02e49db80ba15bc8c78c288b830154028805d025e193c33183190abe4d6c4ed8c73197a30a417e85c1113a0fec44649db8aa601721a9c05d13b6154c1a949fb88223b0a1a9c05d07e604bc2b1855d1f0e00240f78c0502121c843be89db0e2a1c7c14687f3195a31cc2a3822306a633ac678831d0fde189c7a586e119b633b44efc4151d851c5600487f300ba018406d856f195a09bc1a98c87063e1c5466449db87e6017409785630aba3e1c602810913571c6c39d81ba9353498408443f3801207bc2b1855d1f0e0a3407487f300ba010c605855301b60fcc028813f26b23d1c03f8c091806085c0268411261d0fce02e80090fe6302c06d85530ac615747c38bfd17ee0fcc84b8c0518063d2c1118bff06463c6a1f9c05d025200240f787f31816154c07489af086e010c7938f4700aa302420883f2931f15742b18b471f0e3c4a4b6ce89229524fe67c822518e924e607b86fe842717342ea855f0ac608c410882131d460cbc0788ffe8f1319d496f4759883a11d47a784ea838315440e0474781b2034c5e046e1809a012c64246c99ede2c822c6c135195d15be06d915687e72f4c6048c0b071311847bc428d807200ec5fe41ef8d9200220eccb1f170e16745c240bd99f2456c67040a398fa4d84653405d80120764051828d00ba02f436441a3985e10546134091811202440bf40bd8286013c02180e100fe085c4d793430cae17342e985c70abe06440c5819303de1ba422b858911361e243158cdf185a33f46078bcd193e105406a832880bb0a3405180bd0012068c2b7893b00b9068e330864f0286476202ecbd300ba01c4028805303462f545ee83f321520c74191835f17c1017602186570b9a19842ea86630cba193c1418bd7071205d49a38fd51fa62f941c5811f031e04745f786e90a0603b402e8eb908ee0ecc5498b5e87132f5c5f489af008619842ea866317c60e240bf87f301522fac7738103031a063c5f28bef06da140c22f8abc8adf174c33091c886fb03ec4c7428d801202f40ec80a306fa1b243138bdf11b22f842ae85cd0baa198c2af864f20262f4c2d991a7095608cc5ed831705720bec146818d22d22f52146cbdd17c2195c3318be5067e0a3418f89fa86fb00242ae856107de028c02185d30b8e0df40f7845686fb)) (q (ReplayFast.packedGroup 6 0x2244045805d019600242af90971e96028c18d828d185630bc610933905490c6e628855f18ba318491182a58d462a92146d0971e9618a4448808b0abe18ac43d8aa515363224259835703262fa2051d0971e961dfc051862b18620c8c64740a3a12e3d2c5f08191014503b602b805d01aa032c06b800918b62fac64d826f190e33a461486570cc2198c0c88cc9068e064c1928ceb09b212c4540405780ae017406b80d51936032c5f5800918b603241378c87009e050c61480070aba157c2b0840701da3d1c03f8cad212e08d411e832318e633b49278567154503b666d8c290cae173433085d50cc6193c00b80c71ec64a340c28ceb09be03b428984b508ee24aa02bc0c900ad084e2e985c708b107be2228b3e82972244045405d80ba4d145e4411f84ba0a2c16b405d976e195c33083f5176a03d408f851f09be12d428f8007079a0fd40048bbb0cae173433086630c9e017418d8bb303220614374851308ee03b208fc00917762f3408f81931765047e5da8007079a2edc03183db0ba619842e3864f01a2033c5e58bc10c522f3c2538459023e159c5de8685267a4054154815b02fd047e00383e30f321c8c8e14009819200247478057800e0f6c2e991668013002406d80c9000e0f6c02b856f1e9a02241378cbd190e047c2b1855d1f0e31cc00383db0ba6171c605914504ba1144059411f81b6015c0038563001215747c38c730ade013c01f80891dce03cc1ed8f4d00be1d2438f8cbd201e302a02bc0cd00ae00243158bf281fb014c7a58f47212d017602f806300b9015e02b804f007e02240aa8ee680af013c01f80891dce002413786290ac615747c380570192195c331855f01fa031c14582a5102207bc9a2814b034a047408f928d18ce31c463680ed0b022ad41d98a88829703cc00385d30cc2157c60b8c1b183a309c99c81c7079a43b455a851102961d3a08fc00703de159c04480c9018e0024027803f1dce09bc32b86610cc615742af864f034a047c289928d011603b41098c0f17fe0d4c60442138112195c06480c7251a03b4331864f0cc2144c0038567009e00fc77380f304de15742af821305fa0a346608c7f19760d4e4bc858117490a360038567009e00fc0448ee701e6017c03180c904f202cc21b828d0f321c8c082428d87ca001a109c05f00c2157408387190e3e1cc43a4916b03ba30e4645800f12f2053a0f7c0090c5218ac682414b800e00f42ae855f038e159c377814b1749017602e810e83470f341fe40fd8112013c01f8ee70cc2198c085810281d31d4c086405d8e561e541fe400981b21d1c9b580090216013c01f80891dce03cc330866300ba327c0cf810280bb151c0dd87390e4a227c25584b501163262004cc01183e1c3c61d80091356023a004cc1f034a151c64f40078012017400380e90e8e1fcc07e40e980ba03a409781b70e760024074805d0e36023c0d189af086e084c8e181ef0fe60a34387855318510a360d1805d0aa631120f7c1a300ba2ee45db854703362f320d1c05d01d204bc01c8007001226bc21b81ef0fe61d1c146835303461cec39e821317821dd45e441a380ba00240f787f3000e1d1c0d1428d80ba00240f787f3000e1d1c074812f07120a348c8805d0012001c3a380e9025e26bc21b871b042604245e182f505f620ec5de428d80ba00240f787f3000e1d1c074812f135e10dc146438980ba00240f787f3000e1d1c074812f135e10dc46c828d979e4644109cf550e364cdc05041ef8b9a171c003863111b203f402e80e9025e00e4004855d0abe469c2d982170466162437081ef0e3a1bf41098411195a4794639421381d231c48f28caa83df1cf407e805d0347263407440fd800e017406d80d9193503a6004855f0b1200244d7843700ba001c60080d9181203a460584110aa611ec3d88743037503a60748c110c4a304a074c00903de1fcc5da805d000e300406c89af086e010c07e8c03028a084c0748bff01ca2f4c8dc828f26ee1c1207ec415000e002460082290fe62ed401b805d009a03644d78437026a461489887090a8e46e48cf8c0f17a6067c5fc40e9882a001c00481ef180208a43f98bb500ba013406c89af086e06d4021814501d22f4c0278f49046e2ff41318e6b02f204a48ac8bf681d300240f7814500863a8c5ff8581176a001c60089af086e17342ea855f016a46e414782b90e1221dc3a8807f21da08dc0e38bfc800f00240f789af0086174c2e380e908ae03c4314800718220d4c60480fd0456087c601919317fd03f602e8007001203f4601813501d22ed406980370b8e26bc2e984570c523044146804d082a44c207ec05d01d200240f78007176a034c01b85c7135e174c22b8629182203c421b80431e4e3d1c5e98051008a01548dc8bf718121c2409490c2800f0a3400481ef0b8e26bc2e980e908ae18a402e86630abe193c00380d3019a2f3c5d9858904de3c9c5e48bbf26ae0c5c5e18581177a0bec538400780ba04bc00481ef0b8e26bc2e980e908ae18a40788043000e1c2438e810923860bd481d80fd0b5230bc0288f4681fb002400387090e3a0d4c02e812f02120bd481d89af0072171c2e980e908ae18ac6728c79044a4612003c00901d2157c23a83f3000e16245e4400788ea0fcc1c4805d025e00240f785c7135e174c07484570c5210dc021851d2372) (ReplayFast.packedGroup 6 0x91496185a888ab0ed431c428d872618e20afc8d30a2e2342064c07500e601dc4708883048221943398e77103e39a477a80c8824b254422a8922819339dc40f8e690192248c146891c819339dc40f8e690da211540af8ee51f9e032428f84910249057e1ca85e5048221a43028fb3239a23342ea815e8dc3223c27b88988d0b09049578ee30c0621a2318c5ef1efd177e1da90528b9b01040218fa68b530904432456f8bda17bc427451d8cf63e6a289c68f24290ca6024832881fb03f44b044778bd215e221ac3591105090612082a487e739dc361839310fd0a3623d891284830a34120891d00ea010c28989250a2e128448c92cb09f50906289824084df0d2c16d8300848315bc2d4824111de0a34039847f0a3a3e542ce859b00ea010403b83f30a36216c4c8893d03ae4304239836504de37421f9c51b11410906477824107e616a4341856f086a11ec49784770a3624f221ac66d008620bc3ee85cc848315bc2ef85a90cda0fcc3418559051a1ac400b801d09fe109c28a863109c2049421a89330c063f3c28c8831105e25fc30685eb0fe21f7435b82410d4a176c2ce855f12f518c602184a08bab3c3445745a9851a2c7c28989970a36248a2b7c4f711e911ee2958fce851b0fcc36885130dda144c48388ef051a166c0208e7d0a2e23d4020804316a2183423d88e688ab144c4cb8b1f00e600fc021851712de10b48b38452851b0fcc28980770c1a3e541468b1f132e145c4b7847b0f023412146c513008239f42b7828d0b5224cc42a860307ca1154327867b1ce6225c0928395239916a60208e7d0a26010c2b7866b0d0616a42e6c6a509c212822d4c80d1cd2145c1f284550c9e39cc0928fcf125d15be341804312fe261c42d893d0cda14ac7e78831105e3df43ee88190d4a3b4445084e112c619ec7e1451d8cf60f92289c075008619e488643e580ea010c1f28f8489ef0104021867d094b17a42be447b88aa39ca23bc48b0086427223ac5591ec10fce15283f312190f9624483e487ff139434386a887e701d4021861307cb13ec250438980863e0a1acc09524250d5e33284a686a7193432c84a68637011c39542a580ea01dc03988e0851b17742f288568507145c473426f918222841a5899683df020c06583591e7905de2ac86f70eae3f220afc15f125614a4499415f8a5614cc4af4125824a25a4295892e8297101c26f41258a4a14c449940fd931614cc49b40ed90320e3c7c940c992ce24ac295895e818f1a8433d82e10c91028e33b8ff8812b19ec17092b68127014c02785d90b9e0afa045c0c70056024c04a8ead080d015e0b282f12441011e01b804712e1004e004800707b61984331855d0ac6193c0098057183205bc0ba8bf7094e040c61180a317aa033c0458c1f185e3e1c60d8e9702ed022e02b80d1019e30a43148c1e80af004c01f8009000e0f6c330864f00ae05bc0b984a70116313c0678bd9009e0a0a045c00918a62fec009800707b6198c2ae85630c9e3e1c0768c4b063204945ec405780ae004c004800707b61984331855d0ac6040c051808b17b203440678c5b189e3e1c314899b0192004c01f80fd00122fec00383db0cc2157432784a7129a42a47a3877e81171984331810300ae004c01f805f0192001c1ed85d30aba158c327814302ea4d2425385110296033c04584f70956057c7c3862901fa3a5c00383db0c9e1984253855f21060aa421b92ff1dce01548ae8055000e03d4877889319760bf4638415f9876300407d90a28297198400383db0c9e129c0a180a317a613dc02ec4ab22d1015e331801300ae03b40a5815f02ea19842e985110c9e158c2ae8f871d2e4d2400383db094a022c314805d19f2303463a8cbf02ef159c7a8408b8cc2174c288800707b6171c22882a880bb158c009855d1f0e198400383db0c9e1294448808b0c5201745fe8ac5237e304202ec00707b6157402e8ce1197631c47858f5080bb03d402e415f8012017c62e8bfb01ea041438c889101161c948b88c588297158c2ae8f870cc2001c1ed864f094a0024331816f02e62fec6258bd918a60c64092c2fd01a229ac62d8629133503b6009803f0cc2198c02780a30506040a02bc661000e0f6c32784a5002600243318057189e31745fd80cf01ea2f649a280a311223164081815f00bb12cc02e40578026174c330866302de4d2428881030146015c0768bed09660492076c4ab019e327404584b31931015e03180ed024a033c4488056824b052c5f440ed8cc2001c1ed864f094a018c32b83f509b6015c0678bd301ea01745f640a3807e158c2b0812480bb017c031800721de3dac28a8b7480af198400383db0c9e129464e8c0101ea3dac5bc851716e9004e00383db0cc2193c02e80d500ae224404580131932307c64e84b3093e001c1ed85d30b8e11640f7401381da015c448808b00ba032c004800707b615742af86290146004c18e8f4b054a30645ec8c5d18c231349118c59064a12cc62a8b9d117e067499e817680270174065801304de2f548548bd28027028c076862900ae2244045805d0196002402f806300c2001c14682a518ba31349118c59079a12cc1ff87a30f42004c8b642a5828218ac918914717e50a36076862900ae2244045805d0196002432b86630abe30645ea933903220d1c0c983571531028e076862900ae))))) (q (q (q (ReplayFast.packedGroup 6 0xc522bec5f124a915e634987728ae319ec732456f8cf63a5a2a4c6af24e90cae358832a8a3b19d47cb45138d6649ca27bc03d22ed124685f854d24cd123e06d89fa88ef10fc1084469824e03d425a82a51689010e2a4804288ab1bcc73f82dd220616ec1b8443b802e0fac2478ef91dd202ac22c44358d3a1662213c9450a2e2562206c06f00aa014432686510cf24bc21f9c0f5024e43ba1f2c64d0ca2136a1f1cd8f08c2364a1eec54f1b710c5e33d8316838304dc0e04399802e3b0478442f785c20bda1c4c6030a56120c21484b70a9e11a21bcc5af1f450d6620c800a8667005c8ce4327896a3db217bc6a120b10a963898795017600441fe4297879a103c1f14283879a0cca135c6a10242136a120c3fb20fd0846069919e82ef04fc25f84fa82bf1f743b88689069607dc193859b248d02561c7824505ba075c33a85e1104e209440f8f7d0eb61dac7488e7904d649dc9a5830706ee106c1138131127101de16d834b01f901d620c83de80e704b40874043826612c42758f711011010600b80511ee900be2638571005e103201fc3212295007600b867b062a44243328286802f005c33d829680370ec490340199a7e0a3c6f140179106005c486807700ea0da40398019003623d427b88e08037240400d859b00ee15942d9801d118e010c313861d007e212c43e9368807f00fc0208fac8087006c2cd881302be22ac7d78fe503ed007634b82828037006c15288c68037010c47a801b003a23ea00dc24110ca006c03b857f042205dc455834b01290a96120886505ee1a6c45583b105490bde02188f50507177412088650506481a152c24110ca414c1c88043254e23d2141c60b075e1ba4477853d0505010e020804308ed05de34d83bd1f01006600c8906803b1a5c30582410036007403b8f890b22083c94c8404812b07e46e1401980320d644418095003201d4020807705ea0a940bb8dd505f60da4707417785ea025403a807702ed0a9617a8095003201d403b8d6b02ef0da40afc2f702ed028e6fd8d1b04ce373a04ac6eb012900661d482a5003601dc120815f0422028c04a801906f21b1c2e2929886f3025403b807506d2194c76e4019812a1a6c03b807506d200641bc86c70ca60d0c87f833e86f3025434d85c5078a1b8a152c6c5052f0f94152415f812a1bac04a80a3078a3cea051c0950482006c00e80a30c1e1a5c7f883390a7e1012051c3a300ee0e3404a80a30b6617ac375860b0c5e0b04120886511f6231c4558247052d03f633a90488193075c6ee4095802e2432035c5eb0c1618ba00bc017120e02540358075007e010403b80c9071a098413283591a16220c1b482f91a2903262f585a900ea01cc03b89010d0603244418125118e0e8c73388e0812b01ac07e838d012a028c1ac815f04ba090403a804100ee379c47a836903ae372417c8d5e85ef010417b82f91ac105de0208dd305fa35a20afc0fd071a10d207ec01701fa241a092c2dd212503f607e85a900d6090c30286b10bd6028c12e8241007e01040218de7110623d42f081d702ee344c6e6842308763e7a07ec09501930ea41ac406b802e01ac48385eb0192175442540c98b52091c1da806b06b200fc441890105ba1a0c957882d1cfe0de40a3817e80d7005c0358906812b005c483406b8756212a01ac391076a124200bc0c90bc609040208043024a005c2b780350aca13dc2f485790b9a1b844a8886b10a215f42cd894f072a39dc34186051db20ebc1db8585116100d62d481251096049400b856f006a03242f1806b0dc20e5473b881f1cd202543418984812b3bd445c86050da201d403980770c6e3c3407e406b80d60e54441406b8486181406486b11f5e3bb441384251efa01ac21d8e79111501ae7d788270eb6032412185e304da075c44140358192178c01a8095108e01ac46a409590863eda035c5590c0a178c358824307e63ecc413887f1efa1d6c3f8839503ae39e421d826c806b03242f18241006a20dc42e883f10ea218c0af83951cee075c122851305ba209c4128f7d0eb61dac3ee8e79103209ac93b934b060e0f741158131212a3b1200bc24110ca04940648437002e14742f1860500d6215c46a824307261152035c125019210dc00b851d00d6212c33885590cf6178c7d98399071a025445383890d1e0edc4f488d0873319c47d982430c0a19ec3588eed084e0e24468406b848221ac42889490ffe233a00bc06b0032005c00e84f721ad049602081250cf616d41cc8e8c8b6b04942da88c70086407c06485e3048223d47dc88648b6b0e341ac41258192178c09285a90b6a481c44145d5a27e093446345b58c62231a2b7c6710ce61b820afc2410d0621e2092c0c9048204941da8864824b17bc12081251efe218a092c3b7118e093445592790a32239a064c0c90c72236c0928cef0ba904960928cef0b6a0edc1da856f02bd16d612086ee8adf093445588ef0a2e49e447341258ade01d40398077024a16d42ee86e111c2090403a807300ee13dc43a893712ee14ac36c882d1cfe177c7bf88d4824b049444b851719de2252092c03f008219cc0928685105a1bcc361838d24924bda092c683024918e6064867b0c720e941ac46ef90e2145c437463990a20e242eac8530a2e2152248c2472451032606482a50cf601047cc84910712057a248c5e50726) (q (ReplayFast.packedGroup 6 0x296456e416982d20bbc0194b4f95fa2d2e28b8af2968f049c0988d84958b2b147064ac3958605ea5a2c129026a3612562cde10b02380a057c0af038a05f2561c17901620eb2007ce051be6387c6ca8d4d019e04ac007498187262ad24b9c9c7072a2902493c91f124e14544b9491f923e260428c896a839f073c17981d105712af62a99130954b01bc27d4aa3a516383254cc12b1531026e217809a88a3171c2e9845094531bdc46a8a2891df0e0c44688ee8dfb198c33086fc95372b3c57a851b15f92a66191800e95270b9418b4a798916485c79a912c94e32b042c2923694cb172481645c58b8a4b420ffc66f100207fa1ccc2eb0731298e1228ac294c327344d980a71375297e33e90e894b70e544de4a598a2a2c5a519ca59149e145c52843bd877a419a501c13f14060d82514c0330dde0f62510c5170a362d3a503cfbf15d9280e09084fa94034ccc75d808e93f705e413c817a93d3051411b836893c317c491243378a2a29ea005c4450015073e0e7833705e51b6632786d893bf0c8407143578ca60d5a4edc08701751bf608186e8807b04a47ac81b68017002c4ed803d0dfa1c24222917f00223fba4b4c9691641276e38490e2935f012c78e49ab807a3c724d4c12911e346548e148ed91e223b489840698076159c20d806893370584019428981b60a224cbc053045e01fa06bc0d7019635320f7c29503dd25e606d89788a17348c2858d4c9323454404f80831a9111de6ce8d1b08ee38024c6d1810165262e029807e930f0c9485449859c1612c46c1497f92fe395c20a8e4892ff107c2088e4e846b08d411d831083bf077c18b497b81b6154c8c74979819a35320e4c1c9204925de7fd8e0292e3154c702456b8ad626524b7c51b0a2e2b4a4b4cad50a322c3a4a6c0eb1299259e0958d5892c7148c575496184aa3f6415c4319a34a072611b8318827b014c0e44123827a048a4afc0f5022125462a88d74929f105419443d79ff610141eb84a6824701041ad812283931dc401981c9063102ee99d80ba929b460479949498ac6171c3319041062d24f602689de927704bc4d44939819e457a49bc12f232a0422499c0d901c524be02e84fa9257131c492c13f09f5248e01e8fee923b1494295921b16d12466291852b16311b7e36f86ec9227153c72d490d84ea4902483c34501652406862829691f708ac93d48f5845e083a477d03500651e8e17487a291cf39848478ffb00624892007c28f001d11a6208845f08d1238609886fe91b734f42308e0291af402c231845f1a951b8669584611add028e0518d190dc123561f380328b7317fc2dc48d38d2e1fe231ec393048a179431e83708fdb2ae43f68a8c91a319ec2af869f2235233e0a080ef06652336124855d0bea176a146c2450519231e73b88f1012b209c7be80951031230628a91b8917317949854017809e005a0e5c1cb03d50df620e837c87a303ac87342a383920a8c02985731d5609dc37b83d091631abc81848af9b320c8471148ab8b924522453c541035d2286028805306791f7e07e87df1cf1226e44d8acb15420ec4514489b9136281c1db8a7891370ed41d98a028ec72d943b148998a4a14c44f047638ec62db45d148978bce214a44ac4551059224e21884330065224629e90ca911f056c8a4449f8cce127c1ed8006911b0bc40b2838491170d2c34486a891070b7423a487f8b5a15d243ec5290a5e2e82186c30d03d521ee06980e290f317ac30586eb0c5921d601b80d51d8521c62a88137129521be34185250da511561c8845490d71224253456ba50e28041d98a0481d303ec0a740b9845615aa007c21b1ed21c4405c800d001e03a2434c3210225219607d84b1021d218e0659267099d1ea61da9068862708d4189438990b61eec3d483fb07112176260854090b7149441990611dfe2baa36dc5fd0db5215e0898e892331215604680b290a71acc905442b88560f62428cddf1bb216046e3484f9a1e34942598d20909708dc1af47e799ce1f9c77246c5876e1b12423caa7072228da421c0fb029920fe19192649077451417e87490e3e116a41bc2150062101a409c0fb1eb61c948af805f0219005e00b8f489023005c64647ff802e475a3fec01726851fce00b91f88fe3005c98947d7802e3a1a3c7c0170f1d058e00b81628f97005c82647b1802e3a923d1c01725051e8600b925e8f13005c937477f802e49aa0f0c01703c11df600b922a8eeb005c78a4773802e3baa0aec01702b91dc600b91dc8ea7005c7a3474f802e406a0b3c01702cd026600b80988a13005c2844747802e40323a1c01720bd124e00b8492850f005c1434495802e125238bc0170ff91c5600b8e628e1f005c72e4705802e3c8237bc0171dd11bbe00b8ef88dd3005c77346e3802e3a8a019c017006501fe00b807e8d8b07e436246e19a3e098c6ea46d98cc212b400346c782b20f0497a46c59daa1f9c48546938ab219d416d88008d0b04ac086448f809a123a021c41d0085190e17190448c831abc32146398d5e3bb2318c03b1d31187633687d68c1f1acc8f045ef8bc21e22076c24501d9177e1c78faa8bab158c98e45cd8c0a19022dac53b16e1116e093845a8b5f03dc8a641a3881e068a2d4c219236901ae375806a8b3319ec81045918cf644222c2c67b22390c4e33d8312863319ec18c43158cf6) (ReplayFast.packedGroup 6 0x30de0eb85e104d92a662a08a98986b0f2471f405782da015a618c07100de0da445047f59d963b422dec55b0fea2072168c3b505a216f2612cf2d1dca2ba259bcc25166d222e337888a985b075c5954c2b94762bec1a58a7e90a7214c5044c29868e1b8c1a0485395be0edc53d46018ab618044294c27947e2a0c1a58b14984b286c1db8a8c984717fc236c3fb0f4e1fa42368fb11da930862f189bc983f0ecc53e4bd18ab62f4236ac247076a1b5260ec2e1062d306e33586a498330ecc5414c17852a410a609ce7d2002078c16d4a959722005454a443b8d064aba0ffc2dd03fd0b6e2fd843a82bf0b6c0af48118be6305a3c7c811077e433c049878e80af204402b83bf1d3a49646094c1787d619f49124c13886610c404980328caf38c46c384b11c65127e32b849e981f3ebc7a286c2981b1aec24588d09007094c98146958d2a0b7c4014c0b8c1a0b3490f4bcd876a2f344054a998ec638ca316c0cf1531173e5588b23076a284a2e4c5c90b9e18b244dc89b1c4d0af606582bc98132d940658d328a13142428845a38b463bf2330c2370679127e32786630cc2127a5bcc23703d52cfe59f851b16932de42728b90967f2d2459f4c0796162ab41c88a3c86ff43cc1bf8259020600ca04dc255013525667fd8ea722c9245e48b895898070b8418a49178a36245a600c0f7238e498a5a4c4e516912fde5fb8b0d0a4e2bba5ffc3210d091dce3b983148ce3177433890908cab195432f834097fb1c1c8254a658e3a041246ac5fb14ca3c0422c824f04962352181c30322912f2633d911a8177033405d4a578bca2f22441c683220a1a9a43ec66d0d4d1b0652b859d14a905f6360817d0f53193c33086630cba195c24f8af48e832f9415446c182fa193c2e386cf0d821984331865d0cae127c5a746c18ffa05f231eccfb0aa2318a0bec6c102fa19fc57a42298ab21ad416e92331cf105f63b486c102fa08a21eec6b5110508a61148aaf15564804163c515154d08a6103867f10fa17dc36786cd0cd219ec57f8af10a5218f43d4828b0a8236f41ee862b0c4a381c72c80d904520b1c3b28741266635ca3d4c5290d1a2bcc2418af70ab21ad451d8a0d05ba3f9c3d4487d959e215628a8af282fb05f433f8afe82fb4b740be45018c7a2bc20bec17d0cf64aca0bec17d0bd6399c555417d8a0217ac73389c102fa0e3c51d417d8bd61b3435b887d10aa056c0be4501840e4b6488983a70a022bc4555865117fa3b945704bfd90622b3c5fe920902b614442118af71ce228325fecafb014e29fa31ec4e515f5151673f86f30c790f762a283dc97f311f403f46c18d82056c0bd48558c32215243ec87d0aa2154c7164bf78a5614a45714bf3849600ca5f4cfc71b7e153c6dd43dd97e60f746de4ac995922fa22a2c5430a8e15146db4bf38aa2154c7284bef8a322b524edc0cd13b5215631080eb10a92fb60ac817c8d831da43604beb947e0e544e24be99b82154472d487d9b5e153c6d646c18d822fa443e4ac98a86151c6df487d96162cdc43e86ed166613945644be98d82145c58c86ed0a2e2c5458084e50a522b262a08e5a8d831bb43608ac91c621bb46d8813705ea06ec39d871b021235aa564c96915622c841c99239138d22c65908ab107222902360cb1f0dda1d8c2a08cff1c662c843608b03161e120c3358b031562290434388b0953f2a7c5644bdb8c322f6a565c5c90b9e18ca172ca85014e2ac20efc2e503bd2a8656580a715412ec64ca8aaf1506005458a4a9f953e2ec222bc4570c32176a5e5c007088a10f45e54be7970214545a44be5800e0f6c058821297c704841e1833c97c320c47be84ad895a39e25efd1191d0241825eec1451e492f6e31085da920f03ac4834a599b22366c2c08d8092df25bc52c490f860a243c2c44bab8bda4c141434ac797522b1c5d54bd994fa0d2c51c42038242080c19e4a9f802a2a7a5ebc6a122510b4676791d2859f0b3c168807e85ab0ed450542d385a60b5403f4bd5a23227125e9cf2d15b12f46358868b1fce3cb2061c60d0186413a3d5c2910f552f3674087a8979317744e4463f8c06179c122911920aa3b3c31f8fda978f46e485084ce978b0c846b44bc3834205e25e0c4f323012efe5df8dbb0a8e39525dfc5450aa63702372c6990dc90a9e14d82a70bb52ef62a681b897772024152872a97731ce439d87251eaa429c087489f81f6227a5dbd34f0ffa0aa25d2c0cd0371124606d849082d304bc5d2416582ca05a25dac6b32511219609b886490d304a4434495f824e257a1dec69b07792ece2f5927c93cb08648f6430d846e0c321aac9e506a91dd61e18774850f19941434ba581a649a20f0c5fb03c105762ec815c83df07bc6ff4ba3982a256c6194b9d96462b9c2988b0e973314fc78744c58d324a4a213c427128d06c60d584c503612e162a38ae693cf37fc6c183211bf120de2c58836839f073c1e449199232279a44cc89913d9279e4f38aee81d3021c0744b7581b6458a3d8d2db0f612dc633e8ff696d314bc58742818a06053a0e8d18305e6074414048939126452246bc8d72656402a06ec0d101ba34f2007cb69001d2db606980a091c30ca44708d8496bf2d7c6f74b6b825e04a46ac4b699b2a37cc1918e1e96cf4c7c4e741cb8396176a5b2c0cd01a634225afc3231b212d468548d6694b3))) (q (q (ReplayFast.packedGroup 6 0xdac335866f0c762e2c54f8a730f4b048417b86ed174519a64ad8c148c7719b4337863b0cd214fc28f836b0d6e2bd424487a514ba29d45378a2f0c06175490289ad102229443d4d2fb1f9d1e9635b82f70e830dac172446b819a036c235446d8e822b443468adb159e19e490289bd15aa4acc294838d07520e8c51b8aa70cde2f7c16e8bcd075e2824306846d15b21e061eb8e6088db17f45e88f2d090620c4569815b159a452421185d908d91d0653d8acf0da22b6c0538f1f154d164e244843c8b0f18242d6859282d70fec2ad86b5090610a4400858722461e9460b816a867b0cf437ec2b50ad51bc62f286c28dd319e453c46d98d1a3e8429784831d8d1b561278bf28ceb04b48524667955e0e4c4e246638bca308232ed2651aed193e1c88a3e8c9319ec908463f98322aba31ec38f0c7d18ae1da8a10800f001c55f41cb800e072a2edc00717b5174e0038bc8854f001c15345c7800e241a22bc00708ad16360038a708733001c1cc4585800e2582151c00705450bde00382f684ef001c13b40c7800e031a2b3c0070fad158e00386488ac3001c74f4097800e025a2afc0071ce5157600391ea811b001c046429d800e0a72196c007065914260038b9a89df001c82c40ff800e03fa252c0070b09126e003849a868b001c1a2449f800e3b02228c0070bb510f6003866683cb19ec0f284a4884f28441db8a8287070e0c47743898d4244ca09ec13d03a50b468608ab4839f0aec1e181ce841f23d410742c58a523ca2154c6050da90a3630282d0850f142441042298cea08a2142c34912cd084e04e8c0884070f0c10140c3859a030a0f8c12117ad016e02d87b083b304dc86d40bd85ce0a1a009c5e5051900263488388800f004c03781d90026002400383db0ba619742e3864f093e07c4367934902e2116479580bd128e14544a241f18026197424f8009000e0f6c62f8427042605bc79540138012004c0a181d98db213f2009c009000e0f6c2e9865d0aba171c2b1849f0ffa004c14281d9202a4d3c24e93490c5607c422c843d15ea33e463b8ca1179e2f9c20c84e901aa088400541d980261ff432e849f0012001c1ed855d0abe15841549083086e084c0b78407058a076448f8914858b001c67c8c11188e33840999172850b197424f800707b6114421e801319f2197424f8ced0a9e2bd2009c65d093e002400383db0ba6171c009934f2692189422c8bcb159d004e3fe865d093e002400383db0cc615742b182a90e82084c97788d902ea15bc6028a6914da145c5334009800e0f6c2ae855f0ac60024038805300aa0a14009922318c225f44c188bf03da40544c9851b17ca2482009c0090aba157c627801281e7159c4c1401380120a1402a8051002601b4029800707b6174c6178ce10f5a04a423f9167086e263c27b4009800e0f6c2ae85c70ac603cc1628be50db2002481784fd0f0241040a28c61129222fc2778a6a80130b1400383db25fe2f940798213086e171c2b1864f0db2002481784fd0b3641040a2813f12921bf43ff81730d9e30148438c588013002400386d9205e13f43c0813f182230bc90183f319fa1fbc67042c5858a1b6421ec55d0abe18f2162c6d901e64074817878118c20b1423f8cec858b001c21e8553168503ce00383db0de210dc2af865d093e15742c681d9058a171c2b18561080e252c80a849d25fe07c43748c5501e61ea4004855119ba24fc27b47a98f52001a4a5c55f0cba127c2ae858d03b224543fe9083123f16745b08b8e922b2e445c487fd17011bc62af865d093e15742c6863d83b2266428a863d0ffa2df42ce8b7e8c7b1ff45f3458d858a197424f8c6118ae2bd2162c65d093e001c1ed855f0ac20b1421b84510c4a18a446c9367080e18f42c6891f170e2d6c67283cd09ee0fec004894b18b90b1632e849f0de218945db40bd80aa0144142865d093e0b144a1899901791eb60278055000e0f6c228828519da2fc421e87ad122926662ae855f1331249e0788752923f316c63d822718f9246e48f8927172e146c48d4c5f922e251a62cc55d14d6001c635856719852fee7c3818092d325bc4b447a997f643bc62c46f18de21ea262dc21d0436324a62bc55119f131464658887072224222c6cc510b1a317262ad14122a5314609c813718a10c3613d830c98a713d40be4c4f91ee24142ce88fc862f0b847598317067918ce3058632890b404c24243178d3e49b418b4abf8cf6196c17090f8952b2a5455f4a93a53e2a4c12d4c4d8dde128a625c5e92449312697592be94fb38c42a78e2e8c6718d486c8632933719e453e932e86871a841a148ef933623ba622c68322421aa2621d335259d310610f893c92cf2d1c4b34bd9984e2e742918bd8987330e451b4c3b966629241a58a8c8c5b30ec5ce42159b1235147098ded0c5a37f2107c215041d30fe2e58f9093f335946fb82fb1b9526e64dc82fb1a6a35f43168dc49373355c694862d1ac508561bc82149347268c4dc81f913f108968e0830480d3089403447ab844e1eaa61dc9950a562f625cecb1f1876290226dc66509b51d0e24484da82cb05943a14a7d8db23ac251acaa915d6029c53e491992322e72517cb1f14ea28bc00a8a3486fb15541be4c3b86962a1253bcab7069629da61ccadb069629ea5eccbd915d517ce27a8dbe839707cc11c85f30395) (ReplayFast.packedGroup 6 0x8f469e819d1bfe0c3c434423d847a23bc6b340a3805e360c0958e030692028c69e83791b3a061c0c489e71c1612d423381130e561c4c8cc833486f3028c69e8d83086e380c01780fb010e07f40ca8dff17fe1c9c7aa873323721b2441b8d1a83fb34f4043802f1b0604ac48340a3805e360c09584371c060d240c98191030a382c4f38d9d096a03ec08987270e5e1ccc3c680a31c0a053468d83d11c0245cc6b3414d9b3a02140a640a3a36e012e70188db08be064c705402f9bf2028c6d4802f06f2381406d823f03fa08dc6e7803b00f601f43718de10096085c4b888f122610de66fc823f005e07f40518da9046e373c01d807b00fa1b8c6f0804b042e0f447008aa30b1e10dc22787fb06f2183461e8d3d019a107c203840b079612ac1f088710f26382437c84c70252360a20fce0d1c062b141e685a70fd60f820fece0d083e106c0f7ce0507a23802017cdf9014605e401780a31b52346c06980cb833223d46c1402f814636a468d80d3046e373c01d807b00fa1b8c6f081c7009608fc70682171bfe00bc69e80cb1b06069470581ef1c121d440fe88f1825e359a3a8c41b082a38042ddd0b31c0507f606989af1bc107be09b84210a9644c2065c0a3019636a2074c4b11b3a067c70540cb8252346c06988f11acd00be0698de100963834041829517061c443a890fd03fa0c74192857f158a360c0178e09026e2dda051c07b00fa1b8c6f08237019606140b7818702e234f468d80a303dd032e14080c11b0601ec03e86e31bc2367407481751ace346c09380850196382c48a85031a7a053c0c887351bfe1ca432a40cb8182360c0c981951a7a37fc06585ba81d336740608d83046e373c03d807d0dc637846fd8d6705fa499422d83250e3237fc39881950322382c69e850301d1241e4d88e0a850303046c180f51acd05366ce82811c1503060c6818b1a7a359c09d80511bfe241c0c1818f1b3a382c07b8087038a24546fd836d029a1cd439b871d0e2616bc6fc80c108c6381446786e30dce4cd415a83870ad5030604390790182017c14a92631bc20bd48cd49159b3a021c07b81c502ea346c98c85031c0a053c39b870b237210dc23f4907831e0484705918b08872fdc58192e51645109e2138b18887346e42679199010610e42218e93013d218e10b84050796248a41bc1751bf51b3685791ba866b05bc68d42398472383213ed1c31acd06ce0d781ad187a0ab41598344801b38242a881371ace09f469e80cd231e458c0d98d83001a38140cd84911c1509f60cf81971c16360c2588674836738240ac81b31ace05cc6fd81570aa224ec17a82fd1b9e09f436688b0836738242a881371a36034c0dc87390e763d6c7aa89150366382c4908d3d010646648dc917f08ce10dc7008e03060a4b4c2c441b39a36382409b855101a606e439d8f550e721c940cd819f0342360c69e8dff0366020c6fc917f10d23804112c4ab096625da0d9cd1b1c1204dc2a880d303721cec38d890705ea19ec0d9819b1b06116c6b341b39bfe245470481370aa2034c0dc873b1eaa1ce47ad81b51c16248469e81b30106218c8cc91b9170645fc1458467086e37847008e03066a445441b82249243065c6c184b11772247e21b91da922b382409b855101a606e439d8f551c0a10748dd81d91a7a067c0cb8984920f37fc70481370aa2346c06981b90e761c6c39c8f5b1ace47a48c7800d1b06065c69e8b8321c2378247ac9a91acd23be67b873a91b3036c0668e05002e34f2466c41d0822105c7048e031c0213047fd48bf819a069469e42fb8a8e382a11ec547174908e621b823d047e37e411c8dcf046637840e38d6705f643ec12e90851a3611048ed8e0485f708f411f8df90472373c3a4871f1ace0bec7c7845b1b3a065c6c142839a92353420b82828a17035c28580d71321136608d86a109e613621f1c3e31a591f3e17c92648f631f3c1cf87b08fff035c73547fd9a4e34442a58d248f9f0e7c0ae80b1049a1f3c76f8f030c3640123f7ca410fde146c51b47efa11228ea3d8c15921e51e965a78af48e8311044a946c986da210a32ac0fb064a043231dc291269916ee192896d170516de6c98e1d064637c22cfcd3b064634ba1fcc3f90b3e41da1eac0511f890cee1c7812482d71a440b542038a7e2c8c101853f0a762bd457390f514821d0458786790912147c1b58fcf106220b473f9205138e09145f091191636173c3d68ad50bce4a145da8b1c84072bd457387ef0d061e94244863b0a7614fc28f836b0c061b247e7882f105a1f7473f86f30dda22c43d885b704920b3419d860d0b36220c3528349173a13841018be302420f0c87b826b0b660f5432a88cc8b6f1ad451389ff144a440c16e83910b7616dc97c83768f633f3c41686f3105e1f743418bcd14e639b47d78a51200229ba364c48906d61b243d886030d063f3c418882f105a1f7437987fd0ffe27cc5d782450ab60cac8008b528fff3f3c41686f3105e1f743418e6d0de240044eb47b18d3a0dac36486031f9e20c441686f30ffa19f43d847fd8d6a303c5d089f3175a10a4122855922211fbe29f8b228faf17fc2ad84290d6a17941228a630a0a448a3d8c5ad1f122dec8e047ad89122dc23d2c53f09560dac17a87ad0f4a2a823d6c015150a14fc255812105ee1bb4334cc3305ea19a231dc53f0956)) (q (ReplayFast.packedGroup 6 0x36a206ec0c11b06359c07a802f16ea36a2060c0c11acd032e25781d88183012c69e81a51c1600bc6d480c101960374704854b037503760178da9000604fc46c40cb818200bc9998da881831cec0258d3d032e367401781fb1b51021617a872508120d7a025c0851b3a00bc6d480cd019600bc6d480851b3a030406e8d830336382c6b3804b0e763d54070871b0e723d6c09f8dff03024cdc0178da9019a000c85f8b831c0a3784075898a81c303340b98d1b0a8e020c8bf81691c02119c2dd40dd805e36a409480cd036e1ce4392810b0182000c6b380f521a2452c17a831d1f82279a060c0851b3a011e0178046810b00bc6d480cd0479012e0178da9019a4cca021d3331acd00f6094907a805f03046c1802f1c16064c0c48d9d032a37fc01e80431bc2012c7048143061d012e1928d3d052a12ac09684b30caa380c396872b0eaa1c4c8af8061040215fc205404380a6000c3f9403d805e382c0608d830312367407d8043007a3822021c0c11b0600bc70581891b3a03ec0ca8dff032634f40da8003194613840a1804308de03bc03f898b1bc20ad414a832510e621b44098861022a155c26184bd0e32228426e932d0ba61cb43e9834905b2232c42f87550ed60db48e185a905fd010e0018085005e382c0c98e0501ba03046c18d3d1c06012c2088bbb1acd00be001802f1c12050c0218d3d009e038403f40438182360c0018043096a380c042c0550fe5010e00187f3008603046c18d9d00aa380c23380850e56028e4048d66810b1c4c3ca91992362068c0f78d1a8087359c0c28d3d0086381423180dd030e37fc0178e09028603046c18003024e03d42348e0300aa1fc48d48d1b23321c4438e872917fe04346fc831d235a4c22021c1871bfe061469e802f1c12050c28f80c11b06000c07787f1131601fc7018de1056a12d414a832510da3b5c430402f8182360c258802f1b3a03ec01ec073010a1c9a017c02f1bf205040c38dff030a34f40608d830962138428f80031ace010c70280ef00fe262c1ea8de1056a0a54436402f830e37fc0608d8306422d42001c003018200ba001c03d1b3a000c023c00d1b51000e00180a31256360a017cd83007a36740178349030e05c44f38d670f9e37ea01ec03d008e360c051c07d125e359a023c03d1256000a01ec03d086e00bc10b8e090272011c6c180c11b52043c68d81b30146154439e83591c020f44702841d11d9043e0608da90e0e0842051c0c11b5206cc0e04047805e38240238da901461c9439c85510375028e0178e09008e36a407d83490d0a0c8c6f082331fae154458f404781f604e40428727021e2ffc2588046810b1c6c8f38d66808f09f46ff403d805e01ec01e8da9026a011c68d80a31c1602148ed8e050a9a1d02042cda9010a34f424882388147028c0238d1b007a36a410b91db034a38146c188cd22f5028e01e8da9008e346c0698037005e04d410b80591e3a34f46d4807b1d6e276c39d8f5508fe07f41084047805e00f46d481350006085c2c78e0501b60a2439f804700b246cc4878e00808f42146058c3c807b00bc06082811b0600f469e8193032237fc5ff87270e361ccc0238d1b02ea37ec2d78d66808f0a040a3814c807b00bc0608d8302560a041a4821700f6021c01e8d1b0146382c0ca8dff13ce2ffc15e87270e563d54023847f237207f62388e04814701ec98c8238807b03046c1812b069205d46fd8d6705f2499460089e70a0609f2001c02f1c0600f46ce80031b5203046c180fb064e1c9c39980a31a3607f40c981951a7a37fc04381750d9237ea0fece03007a36740018da9005e03046c180fb064e028c68d87270e66382c28181fd032237fc0ba815106da37ea051c02f1c06000c6d4803d1b3a03046c1812b0146382c19ac0851361028e0178e03000636a401e8d9d0182360c07d83270e561c4c05181931a7a46c48bc8e04864f03046c1812b17fe043c6ff84b504fb06547054003807a00bc09a8d9d0146380c03d80031a7a0cd411cc47f1c09000e0018d1b01a600f46ce8085005e04d470182391b0626c44ef8e0b035237fa11cc0031a36034c01b803d005e04d46ce8e03009a085c0d28e0b0a8e3c744a984150471000e0518003064e34f413e9084864f00bc09a803d1b3a380c06683351c0a0f44700840f064d0cd61448f5d23610c9e0178135009a085c4d54003805e04d401e8d9d0146380c026821709fe163c70289710822036c14491310e721cc4001427da0d625a201ec02f0692380c13e8d83025600f46c1816f030a061c0c48d1b1a7a279c7058467096a215a13ec19b1c16380c0cb8d3d08ce03045c28da88147380c05180c11b5209f46ce8197033634f47058467170909f60608da9036608f65008d668367051c0608da901b6034c45f8e051a36382c22485470a06143c58740a3886e380c0178ca31b0604ac0518da9007a367411e8e0b0a8e254c1938d1b01b606cc702423d805e0d2421b8d83025636a401e8d9d047a34f407d81a91bfe279c4ef8bff10f6018c06d87271a3638143c9844d21aa380211ecd83042e033411e889f1eda1c9c4b88f5509ee084470083d11a3508f66c180fb009a085c13e87191ace3d6c47083f720f100f66d48d83005e0d2403e800d047a382c0cf81a11a7a279c066803d061f12ac27d423d9b5200bc0958547096a) (ReplayFast.packedGroup 6 0x180c603890b10621e9c91781db1652281c376907081ab02ac56e40c181562ae2052c42d0bf602c480c80a50e1d02ae05588470a3622c2055cc51210e0e3421685fb01624064052815b0e1d029630d85c48147026c51f87ef1491026e52485171161022e123816a810b0e3433f4027885e009c36a80ab08ad01d6900820707dd01a661383611b55012e5938a4306962a1a023c6a10586159a021c0691c3100fe97086c2807b1bac76440398152026a017c67d00660fa46254017802e350c0178d4100a234bc03780710072342401e81711a5634cc109812701ea3adc86880850e7100f60288d2f1a6200e468480551a96014c69d803d1a56049c19a8d53032a261c6a3403d9a6200e4684802f1a820144697806f00e234cc109812910f606dc18e873b06be1c6c17a845b1a5500e600b8d43005e350402a8d4b00a634ec0288d2f00de01b4011807100b205cc18681751a5634c469c8d330072049c10c803f131a10dc1f98d49129a35344bc803c807f0e9413c835f00060c74499401780aa352c0298d3b00a234bc01280171a66011c695803f05ea116c38f8797009601d41c9883b1a7221340f480b107de010c6a44075802e34cc0238d2b00a234bc01f82f508b61c843c5816f00aa352c037806d00e20e5c12e898d086e0fcc6a4894d11963f744018c3e809700fc3658908808701d4141403f808e34ac0298d3b00a234bc025883b1a723ef4038802303d609d4001821b0aca049c07a80551a96041401f871f1a921ebc8c680431aaa018c2c085a6809734ac0178d41004609745bc8d3905fa221a023cd09005e350402a8d4b00a634ec0288d2f00de008c695804b1a72011c045918d1aaa1604425859711f9022e0288d2f00a634ec695804b1a72008c012807117ea0bd422d871f0e16022c0f683ef04ba10dc05280d701aa111c001861b04ed022e69580511a5e0bd422d871f0f5e014c69d804b1a7201546a585650ae6355410f8581082a169a023c0511a5e014c69d8d09009634e400b8d3300aa352c01180711a92103c1e6804705ea19ec22d808b0e3e0974132879703da000c2b283e1087e15d43148d4c808f014469780531a76012c69c80471f79022e6a480511a5e342422d871f0e16142c03ac0551a960144697812701ea1dec877404b84ce20ea023cd4900a234bc09380f500aa352c2b2803f9202041200bc38d036a060401f80171a723ef4038802303d6014c69d82750006086c06c8d2b00a234bc02a8d4b008635242078328808701546a580511a5e15cc4a78d54802f0144697812900aa352c0298d3b00de01c401d8219008635240238d2b1076005c12e871f129a123c6a6404780a634ec0288d2f1a12099c41d8d2a8087014c69d821900a234bc09480551a96016420780431a122d941338b92808734ac0298d3b00a234bc02a8d4b00de01b4038883b04ba263421b83f2807f01546a580531a760144697806f00da01c4695803f16ca03644bc8003008e34e441d825d129a010c4c6404780aa352c0288d2f00de007c0388275121a2534021c43707e6352201fc2f500a234bc695845b0e3e1e5c385871b007204a40da838d005e350402a8d4b00a634ec01180591882355401f8d390616010c37c821b0006011c6a4804b0aca0a5a025c0531a76086c001802300e207b47c3825d1a1218a428540478ae62fea021c0551a9601bc012807117ea103c2098d491aa242ec2b990b7093500fe17a80511a5e34ac22d871f0e9200e409480551a96014c69d806f00e2016410c81c726e607742478ec31a1215946a6840f23be352201ec411157900be02980511a5e167c01e803f005e34aa01fc02300e20bd42768d3903d600fc13d8d4305f234aa01fc07105ea008c2768d3903d600f402980510b3e34ec10e8d2f025601546a580591a1200dc695895f05f21cac6a182730006035443a893d081e35548c68d48807b014469780551a9612cc6a884ab154900be836895e802f0bf422d400d896622ca001c02f1b52000c00b800d1b39005e0258d3d007e38140178da9007a346c00b8f55123e084201fc03d002e3d540018e090182360c0178da9007e367423b822506f900fe0018e09083a00bc6d48555007a346c06980c11b06012c69e819f1c1612c40ec403d800638240178da9007a38142aa80dc807b012c69e803d0956000c70480c11b0612cc7018ffb1c02005c3c991db080a10dc1e58074807b00f439787c5000638240178da90182360c094803f1b3a0df470283d11c0210642a884ea807f000c023403d8182028c6c140178e4e00fc6ff80c11b0600f41928de1002e1cec0018e09005e36a4094804b1a7a328c61e82ab0562010c70280db037d010e1a291da807b000c704802f1b5203046c18129009634f401e80e9022500fe0018e090182360c0258d3d005e36a40ce81a91b3a21947054017805e36a468d80d30e76010a001c08b005e36a44b8808b005e36a40608d830252012c69e8003002e05146b38df901c237fc01f87270e3642e2070c04b1a7a00bc6d481a905f5022e0608d83009634f40018ca301ba381400b81451ace37e4070803f229637fc1918de1055e022c40481a91c0612d4705408b81ca476c2f6808a81c303046c18d6701ea37e40178da90e4e1c9438d8739229a37ec07080d31a3605cc0478d9c81c303046c1802f0202)))) (q (q (q (ReplayFast.packedGroup 6 0x3480486e90c4a3b8200bc5170a3623ac4718f3511b9003e488800f002e1bac0878908802f0034036929b08fd003e488812912120034036860b08fe4ca4038906b1fda31242d980450ff5003646f800d00322422006c00f001a011c02a804f002e009405988d700de01c4049853d1bca0d9c010831f0219024e059804f002e0154012829511ae1504433815b012645244714047809e015446b853b021d009671c84611c6d003e006800f00aa013c28f88d7126a24a4012892d224a2504865852512610096294852112822244498400f91be003c01280b7001a006499488051bca259402388c2816f267400c89408167013c00b805500a637bc2308df2804b003c488800d004a237c02a804f0a7a235a012c00d100a237c0068071265218cc4728025086e013c037806d00aa014446b81951bca0f1c27d8ff306ce0b5c5a2825d01622ff44274047809e005c037805500a60144038831d06ce00845af83fb11f901161e382d6804b1afc48d400f801e237c00cc00d0bd64b548d58fed1f7a00941f8804f002e0154029804500a2006406884610dc236446f78e411bb2049c07a841704321bfa00cc047004a0fc47de8e430032376a023c04f002e01bc02a807101ae182421a836509f200840748e5280330154724804f002e014c03885b31cae02dc079400f801a013c00b83af00a6014403888df1dfe20c4417882d0fd21f740078019120a011c4c480b908c236546f983231186035c2d980b3132502e602a805300a22d7c40388c301ae264a023c6830de63df430186b1001a013c00b83af00aa014c0288071008e02e42cd85b31836035c304843501d2118420e8ce31bde2d7c10e88bb1072177408840e980aa014c0288e491b2a37cc259888481731bcc30186b1009e005c02a805300a225fc2ca88f9130615647d785dd01720e340888e491b2a37cc232832306c622f4149887725920ee40744111809e005c02a8053008a0144068846108ba36446f78b5f06c604ac149857a808f19ac3f486b1001a013c00b805500a6011402880710afe0fe47bd85b314b204ac059883d008e02dc72480d108ba23ec37d87090e221d2c09a8111181d04d6006804f002e015472480d100a637bc31a855b004609744f288511f0e10e4690411180aa014c011807114ae07b44e4925b04be214205bc4610b0237ca023c04720ed02ce2ce8807008f118472b4019875e3bfc41787dd0c06241402a80530d06006433588830b361654627401980aa014c4c4887d1fc2166c2ca8992801f2424006907111fa24142f483af1dfe20bc3ee88310fd20034027801700da01c4335800f0166011c145801905ae166c001828f103502ce30188830b360062023c00d1ef60d241d7868b0bd241c42b2804f002e014400c859b0fce41dc60d881b08c2138409c8cf31b2a011c19180b31bb6469c72180b70f220a5a05bc7250e9a433408840b3a2d61d142d4401980da015402980710c6a32442e482a705ad003e1d78eff105e1f74418800d009e005c037805500e2003c2cd820506d20064010ce1f08c2386a00cc3af1dfe20bc3ee882d0d46008444383af08aa22b41dd88ca801f003460583f90cd61a2c2ad87e90c06013c00b80510d4e1f9c83b8c1b10360d247bd813908c213846798d9506460064023800e8033014c028886d01660d0c430400f84ba0034027801700a6011402880b70526003c31885491bb61ffc13a8d22801b006435f800d0dd904a647985170a3623ac46e908911c50036006853d0032043e479851711d5043645b8517116903a64c088588033006448440b380aa014432d84da8043222c4434019801a238c375867f071a0e8c00c80e9016601d401186b70a3e0084087899a81670e8c03a86b70042008c61882f313350066375867f074601c4037807506d2008c90281eb0bd61adc0298021003e013c028810d0aee2ecc30a8627016630c415a833d05e6096c4cd845109f6108c10a812913f226e400c8e110a9e21ca059c06d003e02cc0ca8bc2825322744528889110239bc422410f91960b6417983c312220a34433410d804a0fbc33c806f2216168a080c6030f5103a68448540808f0154029801f004a01440fb88e5115a0f941a18665008d03964528881051a217a070c3a31195003646f80e501c2015402880e902020034293932309ae2574448929b122d0036027805500a20f8c07280e9020201bc02980712646411c26b8d4f06ce153c72385b7001904064b5889115e903a6074852311e503a60728055009e03a49918d4e81d3038407280e900aa014427084d711c903a6479932900aa013c28b899307f64c8c723854f1a9d039637680e181c21bac48840e181c219e490288df00ea23cc42688870a5617ac36789050746232c00a8bdf115a0ebc6184075a40a008c01283a920ae01d41ab908c81c3237c57a805500a201bc27e84d7009e14ac6a7895509ca250a06ec64d0ca630a206bc05500a618248f940d58dd646aa060c1591d1502b62ce8fe1069215c2051c67b0ee210f201fd207014600fa055d0d32349029645880c101562bf41c69087015624240ad80a52292176406a92c5015a11fa06ac0ab071a421c484815b014a3e7416940c1815603044488afc8183421c05580c101ae3d9406a40d78dda302a06ac0ab210e030480c80d514364b2c4ba8aed0a56) (ReplayFast.packedGroup 6 0x476c6a180110e722e92008c2af1c660a646d880651c62152c0908d43019a001471584d30956032c7ad87cd20f202fc29b8da105161b440cc81651135001614c8db100ca38c409b82af1c66152c25580cb082613ac3de87bf0f363d540d183fd1c5200440378e2f0082001458f40419b6210dc2268b6d1a3d00160378e2f09560194718841301960a646d88137055e38cc2a584eb0f7a1e6c1fe83cb034638a420087c30082001406c80d3019a37ec68f82ab1a85010610b85a1043a010471a8003227a08846ea406f8956032c0328e3108260a646d88137055e38cc2a584eb0f861e7c06d847880cb0a646d88223053236c41578e3300de38bc2a680db00ca131c71584ab03720a646d882af1c66065c13e8da10e761c6c0478d6a8373032c14c8db11a860a9439f8ba480df0a646d881b901be0a646d882af1c66151c2638e2b095604fc0374065898e38ac09f84ab053236c41578e3300c601942088e2f0a8e01ba0dcc299044636c2037c0cb053236c41578e3303721ce439f8f5b0f9a14d42818da10332065c7138d43054a02fc20a82911c6a01bc6fd41d9832e0a640bd40cb853205ec06582af0332056c3738a9881970a646d882af1c66151c57a8121055e38cc24482b1053a032c80384d51122162481b836117b2383a065c121023212ac14c8db1053a38c406582811c5d032e6b582991b620abc71980df019607648b18e2b08420a5c07b84071c6a36842c5806f0332065c0ac86fd1c4d0a760908d6b053236c41578e33098e0ad47158d4308be065c7178da10b82037e66280d901a603346fd8d1f1a86037c61e8449089e0a72158c2991b620abc2a38e328533060c6d082991c620abc719818b1a86021c6d08d6b01ee479c28191c68533060c15882af031a1b940a98298856b0abc7198467235e38aa158c13b09f50abe0c7819b02f5088e0978d6a843b383c111821d1ba9032e2a584130195037e06f847e85574214153c2cd18790a6648c8e32843b383c662821d044e08ac6f58dfb053238d2151c1931a850a6698b859105450a5e20984191c560f3c7144289879a103c1ef4287899213ba141c0eb003d0a0620e80db03b10106078804084fb036c5de414b8912052a13dc46b1e3909e67e185890e8509de308820d1cc207ac15f8403018a039213ac8d11cc207ac8a141bf911a06fa12fc0b1056e3afc12f426582b21e3a12fc2cd04924b3a11ec38d02fd08e61d1867f045b0e8c5c68a0d04662bfc1d18af503fa17ac579860515f6270443782430d9e20c433b8af70ab21784116423387460f043ed422d8a262b820b0c25902c20e1a112c67b0ebd087e241852f17a1086e125923a843311b45aa42158a2a2bd2108c5250a622cea0fec1fd240a2bd2103c22d0cc107f68fe920504222bfc9028afb040e147c10a901702b607f210ac2070a562b92103c207240a2b82103c683040e181436988330dea47f490283ab042a056c9658e830a02067410081b508e6155a10ad20515e5081e9028af3040e48141d59017074e19343288fcb1419084e30283b510de2ada108c5f9093a13fc90291fd15fe121c5708afb0d0642d4417820725622aac35983ab14760b7414c8af7241211d450685050b99081e1d091fd240a081653f8aab014e2bea100c46d15bd07f6328850c83f714f479741ef82b616d20f6c67b05c6014497141eb824241720e9c1d300a907a661f81a9266907862948ed120ea3cb20eec3bb1e7d028e1c78bcc801b00340514027801a009a0e3c00d1825070600687b0805f003401741bf801a0e0a0ddc00d0ee506ce006892683530034467419d801a314a0bec00d18990596006816482e300341bf416b801a0a1a0b4c00d02f9059e0068bf882c7003446a415d801a0b3a0a6c00d175504e600682d2826b0034449405b801a016a095c00d073104a60068a288223003416d401d801a0072087c00d0665043600687f281e700342b340e9801a058a072c00d0f95038600687a281af00343d040bd801a1e2205cc00d0efd02de00681e0816700343ba4099801a0572049c00d0ea501fe00691ce80eb00343a74071801a059a037c00d013101b6006874680ab00342494053801a02f2028c00d0929013e0068716808f003438a4045801a1c3a019c00d0e09009600686f6804700343774021801a00ca00fc00d00fd0066006839b0c85005e6ba895b1b2d003e72d931b1c990036006801911c617ac0708e66801b0034012800e801b035c47e8019004223cc007868b002e013c028804525e606b41d7851f0db620b473f800f00324ac400b92f30786013c02881ad0a3e0ebc368806f00a601c42f58369001a103468386cf202e0b64465838d01ca44640928840801b1adc00786d1001a01b400f802308fe1504741842d1de20eac12d85da808b30c40ca83af036a003c006846f00da0154028847f238a23ac292885b0dea1eec2ab84e109ae2414472824111bd009645680151209008600686cb0c42127200bc017003304a4484401791c6005c28f800f028e01d49028887109a00640ac88ca8033015416e838f048a0dd41bb88671d9e20d47968f3911fa3984456401791c623cc00b8909001e051c011804f00e201d49028887109a07ac00c88eb0a2a149446e920110220e341d1817311ee232c0eb83751a2e2f1c69b4019804601d4038920503d6)) (q (ReplayFast.packedGroup 6 0x256c6c5403f816e07ac730825104aa0bb43be403589fe2bec55587a50d0614942f581fd1382091424e8a3b071e028c506803508f62b8201ac2dd0cde1acc417882d1cfe0ddc282905108ea2be49428af6805f2c7c57a8035007e00f45878ab10bd619e435b91ab03fa43d473386eb138e29041c68b2305ca19bc16e86832126284c30683c300ae080c24486a10baa019421e8ae705da42d40ae8be1029a00bc58d40579606087c58e9285211e2b9c58d848d17c242d201ecab1091600f45738b2305ca4b2c3bc81fd21ea42245818219084617644e38a410a663b9431e8831015a173a01fc03f01d22c3a01fc4ff047100d657a8b1f007e1bb401a815915ea2c7c01f86ed006a2c840318a1300ae1e3c4b4405782da22ac02b406396461a0c335860501162a1477a882d0de6018c587816d22022b54736838d0065018e591866b0d0618140458a8516463bd4335851915aa13fc41787dd10621fa434186af15ce10a4068848920022c6c7da924d00c62c72068cae712322c8c77a882d0c0a2c0c2a086c519fe2c7432080638c12018c4e3408b87764cb41748b0320b6056477d9227138e0e342ec85e522922da431b403596462c84172808b161e122c965877915ce2c0c21185d91dca14cc41880ad1d0a00d42f18ad4815b2c0c573815b0c1a0f0c90c8c23163900d62458ab11646284c2e78247006a29046068b1d0ef2108c95a408b96422fbc27f8ab105ca2c8c3418b210cd6022c8fd8f43163a166c2fe891915ce1b4c3f38831105e2c0c3f487dd040612241c4408b85ca2c845918ab10116284c1e1868316362ac4590866b01a2271c1c986f1000a20941d687dd05c248740568b1c81171a0c33586af0c0a22e41da8247138e4abc417882d0fba071c5738b1b085215642ee8362807f2c7c590866b15ea1ae43058891161e05c4558808b1606201430986992532284c542824707621a2416f896915ce10a430380d9148222c401f84550c7217944078b1b038e271a06cc5ed09de065c0298b1b02ae023411e863881172b9c58f868715ea2244587848302e22ac435c8b210cd610a428c8ad502ca022c50983c701b2290445882dd033247ec7a18b1d0c4a1f5c7af89c683332c6c06888c7138d03660cb929d1636271c2ac8393048a1bc431c88250bfe036458e808f1509022e590851915aa14b4214848315621abc30382470116065c58d85590bba18e4289912306de1f2428341978bda0fac7a18b7103ca1894982802281172ac412386071642146456a852d0852290445882dd011618e458e91fb163505c64488b0f16421abc0ac83c1251e4a4492c89c714822b9c28c8e7708522b5441382651022284c9268b1a82cb46ac590866b11222c3c359880516061a1c2418de5150a2b9c16f8165163647ec7a18b1d0b36156c85e8ce682cb19ac3598687090615642ee88010e061f9430792ab14263bcc58e41638cf6014c21e414d84aa16142ae82ba826f0bac104400b8836002a093c5b10fc64d045ac4107952a2e5207fc56b1869028693b80a104d903d6270826a81bf0eb4843800481b31ad434a40d1a53a097a02dc37b00b5033e058816281970b9c0a640bf8cde09ba05bc3c304ed023e170827480cf19b473d40658912136201ec5eb0079001e32f800680c702dc0e040618d6a07fa02dc38102e1013e35d805a809328b41ca89b6808322bc71f4011978a3562002c04900820044002808f0cae0a8c0088e31000a361c04784b31c5612ac024806300c235ac09380d1019e38bc6fd840b009e18a42bf90b91c6a4b1c2d540498022019453e80051b0e35ac07a81270092465c6d8404980ca019c71580111c6200146c38d6b01ea049c0248cc501de11fc2f68437011e12ac2718ffb080a102c7538e2907961824431892307be114400f879902821c8c7078107044e08ac17a8fa91bf638d413881ca80cf004471880051b0e12cc0474065811e004471880051b0e35ac07a8127009212ac2598e2b020a1c7c033916100c9019e0028d871ad603d409381050e461f140088e3100ce13c405f8db12152085c18e834d2046383a05fc0051b0e463c6b54011800a361c05f8e33002238bc6b580cb1b62050c49740cb81ea036c2a69162817f004471780051b0e35ac07a8127019602fc0c2816f1a861b3468f40cb802238bc6b58da1019636c406d8a00819700447178da1000a361c6b580f5024e041485487191eb61cc40c981951a86389c04380cb0762210a065c0d122bd02fe0088e2f000a361c6b5897b1b610046008817b028600146c3892f1ad5004600884ab011d004605f81891ad636c400880051352361a05fce33202635ac0028d871b62151c06f918e811f35ac00291691b0d01be3c9828880cb3fec714400580ca35ac14c8db1000a38c409b82b1019607646a18ba50e1a458a032c299008300446d84005800a2492008c0db01be38ba002c2af1c660a646d880651c62152c57a84a1055e38cc14c8db100ca38c42a584ab0196001421b80111c5e11340c04011826e036c3ac4005800a38ac1e784cb09a60a646d880651c6204dc1578e330a9612ac0658cc5060a0fb433e850901fe010471780db083a1d6427587bd002201bc0449085001a03cc01085f505de0a9c0e8406f8882347a020c0051c560f3c1f683050cfa0a646d880651c6204dc1578e330a96) (ReplayFast.packedGroup 6 0x402a80850c562aba042c055006e20bc3ee81fd0d0619bc04283b5133e283412280a1141e14542418ed108da0f742cd8f431429028633c81fd133e20bc3ee8831010200dc341866f05ea1a842448be1142a161c8008a171412156c2fe8896810b00dc41787dd1062020402681fd0d0619bc17a89bb140a2aac30280d10cf20214350848917c22acc2c39001156a2a9c2f38600810b0134555867f071a07f44dd88c9006e20bc3ee88310eb63df4341866f155a03e427286d90a2a3b4455986a9082a02fa02ac037105a39fc41787dd10621d6c7be804d03fa1a0c000866f0142021402a88c9137628145568aab01f2181406884e50db21454768867f15661aa420a838d017f075c2f085a51cf20d4493b83cd1245015673f81fd00a902865ea8aae810b00dc4168e7f03fa1a0c0508055a23201544e080850249028601b882f0fba01340fe86830cde26ec555867909122f845599001058d020602682e5006e028404084e1009a0b9401b80011762081433c84e502da3f0c1ed84890cfe0e340fe8a610d0619bc418882f1efa1f7473c80d90be2400405f833681030134172803700022ec4292820503fa298434186b10cde0bd404080e3069629dc07a8831105e20b43ee86a50b36040460f8429029215642ad804b151214548fd8c38829309149738363187217847a1804a8203180c51a40f5809a00dc05082e481c700dc02682e50d0619bc354880d1cd2028623d8a3481031a0c337906117be20bc53b9032809b000411c403d8d0617f47968831105e1fa43ee85830d4a0fd407a403b8d42164a01bc1fd00020bd433786b7163226544e892b115760b74122838f006e2c3401d8437007a2cac57f81d70bc219e4244909d07b60f9c73c87df01e61f643f0835101023a443ae876f01420ddc18387090292299201ec9950d6e19dc57f84890baa204201dcadf1646000428a8b18806f2bbc0008b1909062c8c290868709ca12ac0fe89d1132a4ac455d838f05ba1acc2b4866f0a82145456f80370fee192c3dd876f1e32090457f90a9166247ec6168306806f15642ad8cf516562cc48fd84f4800300f40fe92cb02b603a40008abb132a274457786b5048a00dc56f85e70076181c2ff8a1d24322cc201dc425161a265435b803b0a2210cc21880e515fe19e421e869f0b7a2cc201dc48b15fd00de8448afe80034b2c01e8bf701d2056c0fe866f0d621a0c0b88001155a2b8c4e182dd0c063f3c12280a31062283c90c8b070ab62f4491f84811d0a2b42000c1710d0600f435892cb17ee03a40ad81fd0cde1adc27281971d0a14442868201084610cc21880e5006e0e340008645007619e421e869f184a20c441787dd0d520d3c1a8804d155226fc57482450bce44ba026d2cb17ee309441986f510621e9c74282010c06207447c804c80772b844e08101155500de959867f033a19340e281c3032a063c614400182b6065c288842325963a14100803d09ca05c418e868317ee03a40fe866f0332180c7e78473106220bc419875b0f4e1edc3ee86f516de12e43548557069e0d44235804d01c600ec01b8001118a21241ba876104d1065e01e84e502e21a0c9658bf701d2056c33786510902199432c848b25660e340cc8fcf032e1a04417419995520b740928bd11416486457441978d0619bc7e7882f105a1edc25c810b06820ebc55582dd254105c6341803d25962fdc074866f146a180c7e78831105e20cc3d387dd0dea05b427286a911160d3c1a888a9009a122c102404da5962fdc0ad8e850a220804211847303b601341fb827b0aad05b655680a7150100f657a8f1f0079032628a8b0080fb14e427a860b0dd617ac17a81fd13823fb457b807d0191059633c86b70be227841f4814d004103e65568ed10a2a166c7a1820081db19bc895881880d701ac11c8aae80d705b412e8b0f16224db407680f9184e1a6c0359011114501ae5888b150b361674589806b0ff221e47c480f1053d03e6588838f05ba177c28e82c10b3601aa076c5e10ab22c5433788e9071e091416e86b506d62ec458c81650d06046440c80ed0a3a17bc3ec87e11efa089c1a887010eba205407c92770d4a139c37f41198b36167408c416d83fa27120b4ce230a06367a0b2c683071e0b748498a108073055c0628038828300fc4734119a1822c4a070d003093902fe3ee876b03ee48b405f40d99566029c54340d18486091c4dd40b783fa27341218245143241bc55b40ad85c647da044c08905660ab42e3408b86ce411c376407d83e63b4c3174079976a20c4796406580f201944fa4079923a2262032c9f10a46278a003c0070629016e50586031dc61a0c50c40559cfe115488c8a1b03fa267a028c05b2522014404592e300aa05a40f4806480b71884948867b1949014677b805125c5015617180f1015a200a028c05100ca19ec2e58ca480a319ec07085d10b9601449188367047e18bc24e86ec80a30b8c33d807d00f202dc97185d904b2095c12980e100a2015434e811901a20e043248803266a469c2cc814100b60f648de84cd03590346171867b00a2096412b805501c2094c12681bf0b32046434e85d900f219ec0a08f17247a4cd48d383d9099a4ab205bc67b0c423292045d27f07760b8c04540ad84760c4a045c319062901960ac839d05c6409403a87a480c70d6c1ae801e80af))) (q (q (ReplayFast.packedGroup 6 0x2bf2023c04724b205ac1c5843108660bc40104081800201d4052407d80022d8c5cf40798cba3662030c001164101560008b16807b19ec242817a80770004599403780023d5a01ac00101bd00960008b0a8017000454d400995a2274c4d089d9136a1b144ee4001801207f400089c121ea2692004c00100aa002c00481fd0d6e1b4401e8001004a00d433c867f071a0ea40308a3d1462291c2928489048a029c515803b0d42175409082d905da0a344fe860d007e0f0c5228a3904f201e427985e102ba05945214035806e00d4579406b95e608545674061806e000451f405b971a109a026c4e50d0e1ee440a87f5096d012e07b8fa502090026004803d807a43d457a40098002012c0048a3a806b00dc1168aff006a0812025c0090096494c28a8ace8097494c01b885515a500260008037001243d451f40098012002e87a80d50015002625586d10012494c0264009800228e400483af00960304518404b800228e400481fd134a1b44255824507660ed451589fd0096013628a8200809700040fe89a514721a342908679095617dc85a882f105a1edc02585e1148647ec52382411489012e0008a390c0610a435981fd00f20d8c522855911ce290a004c603085200040fe89a50d1a1acc33c84ab00124c4428a8a45106220b42368e7f23de0e341d191fb1462290c3238245222100de965805b091600dc368804d00963a14100404d80020182025c04d00b617ac733838d0002012c01b86d108e610940fe815b21ea28f452389a5223e029c2f38a4514560aa490c89fc80c3089451c405b800201561128a3a809b000407482251461012e0ad8af506060ea401ec001148100de01b800b0752056c1818afe806f2244000853d01c228ea005ca4b0003000457d80d50002002c28f8037165a009455b82dd03fa27341c78afb166a07f44e68679051a286402a8a8b007e1e0201bc001166a002c28f81fd139a23fc481855b016e009455b8afb1e5a20c42b68b27006e2cd40fe89cd15d6150419587ad15b500de05b81fd139a4224575832b15b500960748238801700dc0fe8001139a2c7c05b800b03862c544b1803d166a009433c8f1f0cfe2adc1c682dd051a28640268b2d00962a2c02ac3b323fe3a043ea404d83fa00044e688ff1206156c2fe8f2d106215b4593910f112e2b6a025c03f1cc213ec7a0403d8002035457d40378002009401b80d5166900de0008037165a00f45848691004a19e40fe8b1f00162c544b180b7139a23fc48185fd1e3e19fc7d08ab7071a20b42b682dd01464ba473f8b2714322a2c28a83770be22b6c0a383eb227202ca01ec001006e2cb4012867903fa2c7c0058b1512c6273417a848901aa3c7c59a867f156e1a2c2fe8f2d071a2f349748be114322a2c59386a1078604842be84df079e052a01bc0250cf200040fe800b162a1acc05b89cd11fe240c06a8f1f166a2adc01b8adb23f62c9c57585590bc215b421486031dca170c584848900b500de0008b1f0016145458a402580022bea005c15b23122bea000c0010dd6002c11991ab1555002e00082f50cde0b74012825d048a0e3c00586eb005e379402680550d0e139401b803d0d2e234c2c39007075e14f41b8806b0f0a120c3db87dd07ba3ff402586aa80ab46ac578404da3562b8201ed1ab15f100de01784e500021bac2f582dd0d6a19bc01b8f37000201f4579403789061a1c2ad8ff50481009600081fd01aa2702005c0010d3214fc19c400183fa00dc34180010cde0bd4026808100aa00bc00589bb155e14945558679007a009455985f102822ad4796882f0fba1a9435480f90b360d247708b7b17c5009601280ec807b13842728aad0d42048401f8278804b166c2ce82d0801700dc0178055010207f434180010cde0b7400589c50a4a270401289c90ab200f44e184e50906087c0309271139500f6244803f1396167401e402583fa002c0178037000227144e0867f071a0b7404080550786013417a8565004a120424189c30afa1454042400b806e00bc040804d001600d4005800115e5002e017808100aa0f0c0fe8037000219bc17a86b70cf2002c03585f102822c4c30680a107d20fac56980bf16021a84090848901e609e40a684f302b902fe2fe855b0a523cb441892e715c902862be8f771602166c0f0400b8cf20e3c16e8037005e020402a804d05ea002c0128481090614542538085810a19e435b83eb07ce2c1401c80f2810b19e435b846d15ae1a84090803b007e0fa417680e504f2095406284f30c1a05740e74025805e00dc292805501021a0c3378bd10a2a02143b3880d004a028456c803f08d902861f583e7164a00fc84740258cfe19e401b808100aa0f0c34180010cde00940ba817310d60d5c4538201243a045c8878b24804b020402a83c30cde00940ea9295164a2b5c860913b0c4a114a042c6b11cd240ac38040258cf21adc180834906a621ac09b849f040200942fb845880170e3c12282dd0d061ac4337855903ae1784042870104521f643ab8767103230dc93b80fd0b4a0d440054085871e091416e848100b61e14282837680b71f442564055809a07f401b868300aa271c558833b1425015602a804d006e1a0c000805b010a2abc1098a0480b74abc02d408580aa00dc23d82d480ab01340fe882d1cfe01544e38ab10b9e446202ac04d006e) (ReplayFast.packedGroup 6 0x2b6c33583ff0a2e0162024cad5159e039428b8aa70c060054009890b105e1f7429984ab00922b6c33583ff00b30d24601838d074a0dcc4ea8147020101260728517154e180c009853303a2242c41686f3105e1f744d38a4f148e036c768859b01ca0744368808101e6071c1b98faf028e294c8a48a5f04e64c3200aca7b154e005456d404381ea04f40a68efb02b204ac1b0813b21e603cc02c8d4100ea058470b807b029201840a68075026a0564879812b1bd20a3c00191f11ba6490c14981611c2e32d477d8437015e026403f80631c4a491405082671a3a010c02481f901a1010e0b48195034e4c9c6d58b4507a2033402140a19382268c4d98e7d1dea07e44e4883115d202844f785dd0a2501ee75e91150006374c130820f0bda01ea0b0c149052a0a440578de92552000a0aaca3714b6039207ac161031605540c2813d01e6053477d819303220d8409d923502d2109c07a416182aa053461e8bec82ab2e340a6413d829a05640a690f3027a0f043638161070a194c0e184fb02fa054e0228198827b1da40a640319a1a45a46874029806200a208dc0db0d85044633d84a6816f145c58a40ad873602b204dc3910135011629e8110800b02942f6842d008a02dc00241119122056c89b800a81f305e44fd924081eb046c07a811101f1046e07a81af038603e40fd9047257213ec32c8e3b023640a41b0813b1c29046e57a8b4b02d903e60798e3e81eb03d40a98111123103d60d780f503f603e496681c309f62bd486392b881f303d40fd8b0315c6148c58040f58ec6462489b8aff01ea03e44ab8ad081f314a457a40bd9bea38fc14a8d5280db4834947806c810b1a8424484f30236128409e902680db01b406d8155017a02140ee8f3f02fe04ec16583af0c0a31142708f0680db09349138155017a02141cf813b016619bc023815902e203e4165806d188a194c782417f808e04aa05ec03b017a070456d85191629021604280bd24ae07045674155849a2cd49138a8e819f02c4067815502fd024e117809282cb302c2b09178828711f45e0413d879e1d0a09dc1b9185606748448b9d0a3630e2040c38d0101036e33980da825700bc0ac80df0a2e146c5088a0d1e462822070c39b036d012602480e0804f17ec013409b814a026a015c6530255009e0158026823f14fc82341118d324ae2080d149091619ec88383a5094e121422540ef8b3616e2073ce7d03c604445b840d98a42120c3438347067e042c1a484b9102e0ffa06ac50115e902ae840803a81473e2c71b409f862e081c60e40938106133c08f809e808f011c132814880cb145402a40638ec6150471140578ad22cd2023c159077e011a028c51b0a2a065a00fcb1f1442035428a80d8800301940009013003e03cc30c84c4803f019480980ef0286007c81782370dc606cc0d4800103d23c4402881751886015c1b0932d0069015e41584ab05ea49fc03183090ad633346b6828700ad0146001882b003e08dc0e381a301260144031856b1bae0984530409386c24cb40a64065838a028c03280930c69028e00080f30c1613147f1407b82ca04ec0514065847e071409e40019fc6000403d810c80030194055800102860f141dd80f3038e05d40318bdd06d200d411b8c4280cb039c0a18361204648c40ca818d0cf608dc81792cb037a2d0432d869923ee15bc07983a50736000c080892f1b3235fc0328d0e820335dc6b08d0d00cb098c03240e78156050c34e8101246e0d8437181ed2496039a080d07d015712ac0a184fd039e468c0e4833105ea2e8c17b40018286074c33d80ab039203cc080818d00021b74118902f21a6492c5a081bd8b1221aa055c1c503a6018c05581d3037a050c0ea8191079248c481182310c1a0ae2055c1951fbe201405541bd832a17440de8fdf173202aa0dec1d3037a07a414d9330837b175c33d824f0492092c907832d037a008c27a41d59d6a4834971933103d1074e0ea8bdd03a507561b083c501e5074e1c6814306c20da477d8237034605320e4c23f03b204f20a0c24503a904ee0e48140800f04ec00341c982ca14644f641bd8cf60cb419781d2836f0b8c33d86bd037a072417b8489234a128a0a2c0b10436051401140db8cd6291a04dc09b147d02ee06d81b70e763d5404180bb08e646e20ecd17d0b1a03ca0ebc66d0b3a07820eac3b3260220a20e8c455105a0e442df8f310f05072e2d681ca839f08fc811406192e6018209ac51717d501c603882ed0269072e30485e90cfa15d42bb9115248a4c1a0e3c0f3000906fe42380e483732e740ce8517184d068e13f91a10f820a0a0a2c09702fd04f60a2801e805b03dc7d29262805300a4016813c8117056c02340018002022a083c001020d029600080a48137000404d419d800230ea0ccc0010f49065e0008ac682e3000459b416d80022d220b5c001167d05960008b66829b0004843414b800225ba0a4c00112d1050600081f4824f0004093413780022b0a092c0011465041600087ec8203000436f40fd80024c9207cc001144503d60008b6281e7000437640ed80022ca2074c001139d03960008adc81c7000454640e180022a7206fc001143503660008b5681ab00045d440d180022e9a062c001165d03060008ab8817f000457640b780020eb2059c0011491028e00089f2814300044fb40858002)) (q (ReplayFast.packedGroup 6 0x4c5403987271eaa19d44608d0c804f45a46ba40118956063c00080fb005e45a401880111ad21a14142872710463d5446040259af245a46ad401d8026021c36480fb0e6a1cdc39487130542045402f915f076e015a00ac18f032a005400992cb0386071406e848509ea0c7407980d51b2e42a46ba40158026065404580f3002a00d409d836102ca15ac70b401580264b2c0ca808b031e06240c980f3005e005401e84f515e2009425480a2802b004c17a84ff005e040427a8015002603cc00e8da31b1638f46b68087025a3002012c013002b00dc2b580d70029008e01980a4803b004c0798d468027004c017401b8072014a009c013003a0114012801b0a2e2c0200dc025004601b40a980e70c1601140138613253200a428b8b11147e284454185dd003500a628b8aae804b008c058806d02a6039c00e802501da009c30980c101660b7400e803b01be016409d80e301fa15e4062815f0f0a041401f880a804f054c1d28029046a033a011c153003a011435c802300aa03a405f80250d6610a434c802701da184c06f924d0f0e00ac33d80e105ee13bc060886b01c6041406583d10c4600fe0a3823c8057011402a84290d6603a4926876d004a00ec02480b300ee047c071402982a6122434c86b909de40a4065814300a5008e00e8045004619ac28b8b0115ca1ab40228027162227142f282430c0e00a49488a3f0056046c9b68639104e19c4211875b07b630dc04e9164805301144e285e511d2054c35c8aaf0cce1b0c40f80951d2228fc31182f71505009e3d681528047011405b401d808a007405b803a803b008c00e8027001200a42cd84e50d0e054c02280551622306c8fd881516264974572402982a601147a18b10804f008c022851b00a90076011804500aa0054011804500aa177433684e50d0e12ac0138b13003a166c60d880f0de61b0c014802a803b008c02284e5004e2c4c00e903c80534a440a986970bda182c02286b9071a199c058929d028a00a44ac84a52549009e022861d15c90076011802702a6011402a85dd0cda139434383f5003a306c40a880f101a3df437987b31fd61b0c25b83db00561204088401d8046009c022859d003a492c5894027808a4af200ec1530046011402a85dd0cda139434384ab003a1aa440786f30d8600ac33d83d6803b054c2f68023008a01542ee866d0c161ae41a480270f6a1bcc361838d00564a4400e8667012e0244725402b80aa00fc327806d155d009e1a483f5004601142ce8b130d2e054c272868709561ae425b84bb0902042c4ac80a90162009c0b1813a804f01142ce8b130d2e17b430586b9078a046410583bd0682096c01540238a2e120c29084e50956054c031869b017e008c076867d004e031428a85b9222e0022013c5ad10fe3fec8e5402380c602fc214860b254612ac1e2869b0906148435984e50d0e054c02286b90ab219b430e80c5009a01843e3880100ca141c16c8009028e0364106820b01be493407480b1004e25640118129023a040a031c4e500c6031403380ed0c3a02fa033c063018a120c29084e502a614540048f4301de02fa031c4ab02a61a5c03180ed0cfa16b443f83e9080a3bba031c69701c6120c35986870ab219b403088010d260b7c05992910181018627286870f6a203c83f86a507ea166c8e540598c164a640124049871a04f2023c13b06c236ac2a88e20807f2fac02a40158a3600260048013808a0522004cadf0026011c0728015077600fc41686f30292012403a92c1071a0e7c7d7800b001239dc51b40098da227240e580088093052405c8012807f004c00a83bb075e011c095843b1dea2a4200ac01302b2011c368803f00b2214c28f932d1042005201fc049007e004c02392af025500fe009868f0d1a00fc53d404981ca004c0ac9039105a1bcc02480131cea40e407281550de226f202cc0e50026056473a903902aa011c09586050da2214c51b8663265a19cc7668ad0809319cc51b403fa65a2b4200acad10a5e2b4a009caa700260ed400a80e515b62b54504866b009200fc1a4805915a2145c29483ff15a6203435d8e69011e2f4a02cc049002a031c0a440498da22a9c00980f3006a0ed450483af1816030c23f403f81ca2a9c1da8a09002a0b840f88ad10a2e14a456986bb011e2b642fe81d715ae3e34331909f1379004e0728aa7002a00fc0e8831d00b201845288a4714aa4184418882f1efa1fa43ee801309d2012452985dd0d82201c7f083551fd601bc3bb404980c22a9c00a804915a21a84072803f03a22b3c33e81bf148e1a0c07280db23ea049416c8562802701245688acf00c203945538015007e074402c8a550bfa004c4d38a4720c220bc3ee868301b6294403386a514a6166c33e90eb03ce0fa435080e50a2e293c038856280c301245688015018e01ac00a80e5154e00fc0e8804915a21b44030405981ca2a9c00a803f03a2012456886d1159e0164030c2f701e604845d1405981ca2a9c00a803f03a201245688a4720c220b42a289a70de62b3c3688085027203cc04d92d31f5e294a01fc04915a200fc10892cb169900fe0248ad1002a1494295803f03de2b4a01fc015154e039401f8b3d1672287c063843b112a2932024c04900b214a459d4059959e039455381d10092293400a84ab01ca2a9c34686d7105a151456a882f0fba) (ReplayFast.packedGroup 6 0x1301e60014000800b0006001c004806b088a43241e98e44800f001492881990007004c0058001013a0014079802f000e00344ac8003177e395480989128007004c0798437005e11f40088e5b1592070c0868217002a000c0c58d99001e19d46bb40039c7e354c5e38291017a265c00140159c9a396c209818d030e06446cc800f1b4e354c096831b0541004600980f3202624946bb8dc11b32034c4d4400d8026001c00290cb00160004079802f0012049c064801f08820b149908e54800f004c005800501e600bc0038013095600346bb91691b3212248658d0301c240a41438011003601440044011802603fa006c3610045001e25581211b3245a46bb400180260014079802f001a12ac0008d270a4e14a43b18b732196139427a8d248003004c008800d095600bc00a800717ee0002003d1d50159000600980f3002205bc0028da7002a05d40e3800d095600bc00380011cb6153c2728e5501560f4405884a102d5001e0098d7705ea388c6018311062a16bc00381cd0e32366403c8f5b107e01046fa819107923af46a9828b1272000a00ac013002a0046009800501e600bc5648013001a12ac07980050042006400e80171fc6388c09d831d002242a46bb4021802600bc69387fd0ec6432c27a401d802619ec17a801709560014079802f003200746bb812f02121c7c3cb8bbf07a203ac23f8e4507ae10dc1448e4c803b004c00280f3005e13d45644019802612ac2214017802612ac00280f3005e370429385290ec62dcc86584e50be5003600980f3003a003400b8d111af6006417a895b1ab90066009802f000a03cc5df80eb08fe02c401a81590031005e009800d000a03cc01781c3002e00846938d0f0a8634944978d0c8043004c00ac16f0029005e009800d000a03cc17a80171b32256c6bb401780260bd400680f3005e00940ba816f0a8600840008016804b0bd4687895b1a190036002800d031a062c0c1802705ea00a4005c005004a4944865800a8053004c0798d271b4e38fc6a98175010e35dc0e3836d005a04c40998e230002396a013c013001a060c00280f3004e349c00ac1750029009e009800d03060014017802724a24aec004851b00f9009e0098183031a00140798763024218b41b08d1d02d2385c0ba8b1900b618fa006c013003a0014079802f1b8231946888bbf15920f44075847f027e24ac27d84bf099236cc21b9251015210ac6da81210f3a00342918068804b004c48c4021802600140dd8918803b0074008c013036a0014079802f177e2b2400883d10b1e02a40108d031b3224ac492817708560484264800d1406008e09d8e228043004c002925112310076009802f01e6001400e802102b2004c0da800501e600bc5df81810b1e02c401a82f512b6151c6bb402182e6004200ec10b036a00660098005035a06bc079802f177e05e48ed80b122aa30f409b8669011100462a38d26800b004c002801101e600bc00c801d0a820084261802309e624bc60a85531ae2009433d84ef10d60f440bc815700a60522012c013125e042c0798b6b004a35a44f483611e4a2b048c3932d266a11fc76d8034804b12ac09d831d265a044c01a872d04ba04e43b282c90005008e00e81988043004c00e85410956006400280f3005e45a44a8401d80260064002801101e600bc27f815b0a76007427a8501002605ec1c68da51aea03ec8f4916921521c6418e8731008e05441d280a7152e27ac0a08b5c803b056c2459089111e10cc21880f9204e4c8456540198026001400880f31aba00640ad853b02f60074080848b2112223c8548431063a409c7f1813b1b55007608584f51b7e19d42548fe88033004c002805d0a8100560e38023002a004c07980350162052200acb8d00da010a002c01301e6001400a819b1ab10056009800501e6356400980f30022357400980f3002206940d3802712a200ba002c013002203cc0178005003200540d281a71a66009c2a88d50802b004c07980050032004400a40198336067c697400580260044079802f000a05640ad81a1033635ec6c58b6b019a006468780830c76000c75b80bb269a1ce439d8d95052a3d6c7aa80f10126360200cc01301e600bc0a5893701620bd401a4005802602d400880f3005e00740d58025004e2fa41e884a1000a1504579812109a2145c0238019020d0016009802f01e62fa41e884a1016a06ac0458005022e0812002c01301161aec01780f317d203ac05a80210c52185c30f847f021e013c046800501622a4c2af402180264b2c045802f01e62fa405a81ab00521de424c84970b1e03ac054813702ce008409181de805310cc21680f92619009e0d581b1124900960088178803b004c00880f3034e00566bd8179002635e407b8b6b005e154c2a88d951b2e0f44075847f1b1a10dc8778d9110ba130425440118026063c0c9819501e600542a084ab003a00446c591691ad9007669791691a55004600980f3038606240c784ab004a065404380111ab200746cb80011b0a2d1c01381c702ea343c3d58003009604e40ae836b006a027c2b5402785f20db4016401d802603dc04380f3005e04cc8f387190e3e012c398870b06da053c46081c702ea343a008c01301e606240c784ab004a021c01780fb003a071c0ba8011004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28820 : (runProg 6 (evenMask 217) (s28820,get4 s28820 0) p28820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h74 h78 h79 h96 h100 h103 h110 h112 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28820 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R (R Z5209 u32 32) u96 96),Z942,Z942⟩,⟨Z1790,(R Z6122 u74 74),Z1790,Z1790⟩,⟨(R u53 Z2819 53),(R Z7666 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z175,Z4260,Z175,Z175⟩,⟨Z1124,(R (R Z5434 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,(R (R Z5617 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u46 Z2296 46),(R Z6706 u64 64),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3357⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4668 u112 112),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1487,(R (R Z5765 u42 42) u124 124),Z1487,Z1487⟩,⟨Z2623,(R Z7226 u64 64),Z2623,Z2623⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z5263 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6190,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2899 120),(R Z7726 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z250 u14 14),Z4306,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1161,(R Z5493 u112 112),Z1161,Z1161⟩,⟨(R (R Z2184 u74 74) u110 110),Z6486,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u79 Z538 79),Z4496,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1347,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1347,Z1347⟩,⟨Z2402,(R Z6868 u64 64),Z2402,Z2402⟩,Z3418⟩,⟨⟨(R u79 Z747 79),Z5061,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1535,(R Z5821 u112 112),Z1535,Z1535⟩,⟨Z2675,(R Z7361 u64 64),Z2675,Z2675⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4124,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1023,Z1023⟩,⟨(R u46 Z1939 46),Z6262,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2921 57),(R Z7802 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z307 u15 15),Z4362,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1182,Z5551,Z1182,Z1182⟩,⟨Z2220,Z6558,Z2220,Z2220⟩,(R u46 Z3178 46)⟩,⟨⟨(R u68 Z589 68),(R Z4552 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1390,(R Z5664 u42 42),Z1390,Z1390⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6991 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3473⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z5117 u32 32) u42 42) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u79 Z1595 79),Z5982,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2732 53),(R Z7487 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4196,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1087,(R Z5368 u103 103),Z1087,Z1087⟩,⟨Z1984,Z6342,Z1984,Z1984⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4430 u32 32) u42 42) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,Z3258⟩,⟨⟨(R u78 Z633 78),Z4598,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5719 u103 103),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7094 u64 64) u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3545⟩,⟨⟨Z895,(R (R Z5141 u103 103) u112 112),Z895,Z895⟩,⟨Z1735,Z6058,Z1735,Z1735⟩,⟨(R u53 Z2760 53),(R Z7577 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z954,(R (R Z5235 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1815 u100 100),(R Z6142 u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7681 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4268,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,(R (R Z5438 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2112 121),Z6430,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4464 u32 32) u96 96),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1315,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1315,Z1315⟩,⟨Z2334,(R Z6730 u64 64),Z2334,Z2334⟩,Z3375⟩,⟨⟨(R u79 Z735 79),Z4688,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1498,(R (R (R Z5771 u42 42) u112 112) u124 124),Z1498,Z1498⟩,⟨Z2646,Z7260,Z2646,Z2646⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R Z5297 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6210,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2904 120),(R Z7747 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4317 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1165,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1165,Z1165⟩,⟨(R (R Z2188 u74 74) u110 110),Z6502,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z4516 u42 42) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1364,(R (R Z5641 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2407,(R Z6892 u74 74),Z2407,Z2407⟩,Z3425⟩,⟨⟨(R u79 Z751 79),(R Z5077 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u78 Z1545 78),(R Z5835 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2690,(R Z7433 u64 64),Z2690,Z2690⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4137 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z6290 u64 64),Z1954,Z1954⟩,⟨(R u57 Z2928 57),(R Z7822 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R (R Z4371 u32 32) u96 96),Z334,Z334⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5570 u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2225,Z6578,Z2225,Z2225⟩,Z3206⟩,⟨⟨Z618,(R Z4566 u42 42),Z618,Z618⟩,⟨Z1394,(R (R Z5669 u42 42) u124 124),Z1394,Z1394⟩,⟨Z2459,(R Z7015 u64 64),Z2459,Z2459⟩,Z3493⟩,⟨⟨(R u65 Z840 65),(R (R Z5121 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1601 u96 96),Z6002,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u117 Z2740 117),Z7501,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4210 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1097,(R (R Z5375 u42 42) u112 112),Z1097,Z1097⟩,⟨Z1998,Z6358,Z1998,Z1998⟩,Z2946⟩,⟨⟨(R u68 Z372 68),(R (R Z4439 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,Z6654,Z2261,Z2261⟩,Z3263⟩,⟨⟨(R u79 Z639 79),(R Z4622 u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5729 u103 103) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2581,(R (R Z7127 u64 64) u74 74),Z2581,Z2581⟩,Z3564⟩,⟨⟨Z908,(R Z5152 u42 42),Z908,Z908⟩,⟨Z1746,Z6074,Z1746,Z1746⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7587 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R (R Z5239 u32 32) u96 96),Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z6162 u74 74),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2845 117),Z7699,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4275 u42 42),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R Z5451 u124 124),Z1137,Z1137⟩,⟨(R u121 Z2121 121),(R Z6448 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z517,(R (R Z4468 u32 32) u96 96),Z517,Z517⟩,⟨(R Z1335 u74 74),(R (R Z5626 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2346 u110 110),(R Z6792 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3385⟩,⟨⟨(R u79 Z739 79),Z4702,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1507,(R (R Z5786 u42 42) u124 124),Z1507,Z1507⟩,⟨Z2660,(R Z7277 u64 64),Z2660,Z2660⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),(R Z6230 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2908 120),(R Z7762 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4330 u42 42),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1174,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1174,Z1174⟩,⟨Z2196,Z6522,Z2196,Z2196⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z560 4),(R Z4524 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1373,(R (R Z5646 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2415,(R Z6931 u64 64),Z2415,Z2415⟩,Z3441⟩,⟨⟨(R u79 Z755 79),Z5083,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1564,(R Z5852 u112 112),Z1564,Z1564⟩,⟨(R u120 Z2705 120),(R Z7452 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4150 u42 42),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5356 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1971 u110 110),Z6306,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2933 121),Z7834,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4390,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1218 120),(R (R Z5589 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2234,Z6606,Z2234,Z2234⟩,Z3211⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4578 u42 42) u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1410,Z5686,Z1410,Z1410⟩,⟨(R u46 Z2467 46),(R Z7030 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3501⟩,⟨⟨(R u65 Z854 65),(R (R Z5126 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z6026 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2745 117),Z7516,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4226 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R Z5398 u112 112),Z1103,Z1103⟩,⟨Z2031,Z6374,Z2031,Z2031⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5608 u32 32) u42 42) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u42 42),(R Z6670 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3323⟩,⟨⟨(R u78 Z681 78),(R Z4639 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1469,(R (R Z5737 u103 103) u112 112),Z1469,Z1469⟩,⟨Z2601,(R (R Z7162 u64 64) u74 74),Z2601,Z2601⟩,Z3575⟩,⟨⟨Z915,Z5171,Z915,Z915⟩,⟨(R Z1762 u100 100),Z6094,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2784 117),Z7620,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z6174,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2893 120),(R Z7711 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4290,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1156,Z5476,Z1156,Z1156⟩,⟨(R u121 Z2128 121),Z6466,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u79 Z526 79),Z4482,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1339 u74 74),(R (R Z5631 u32 32) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u46 Z2356 46),(R Z6805 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3412⟩,⟨⟨(R u79 Z743 79),(R Z4727 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1531,(R Z5800 u112 112),Z1531,Z1531⟩,⟨Z2665,(R Z7291 u64 64),Z2665,Z2665⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3914,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,Z6242,Z1928,Z1928⟩,⟨(R u57 Z2914 57),(R Z7786 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4346,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1178,(R (R Z5519 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2212,Z6538,Z2212,Z2212⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z566 4),(R Z4536 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1381,(R Z5655 u103 103),Z1381,Z1381⟩,⟨Z2439,(R Z6958 u64 64),Z2439,Z2439⟩,Z3469⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5101,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1590,Z5966,Z1590,Z1590⟩,⟨(R u53 Z2723 53),Z7476,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4172,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z5361,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1975 u110 110),Z6322,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2937 121),Z7846,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4418,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R (R Z5593 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2238,(R Z6626 u64 64),Z2238,Z2238⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4584 u42 42),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1420 u32 32),Z5707,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7052 u64 64) u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩,⟨⟨Z885,Z5133,Z885,Z885⟩,⟨Z1706,Z6042,Z1706,Z1706⟩,⟨(R u117 Z2751 117),(R Z7551 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4242 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R Z5424 u112 112),Z1116,Z1116⟩,⟨(R Z2055 u56 56),(R Z6398 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z4449 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1300,(R (R (R Z5612 u32 32) u42 42) u96 96),Z1300,Z1300⟩,⟨(R (R Z2292 u100 100) u124 124),Z6682,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3351⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4652 u112 112),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1473,(R Z5759 u42 42),Z1473,Z1473⟩,⟨Z2609,(R Z7187 u64 64),Z2609,Z2609⟩,Z3583⟩,⟨⟨Z935,Z5186,Z935,Z935⟩,⟨Z1771,(R Z6106 u74 74),Z1771,Z1771⟩,⟨(R u117 Z2788 117),(R Z7642 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,(R Z5215 u112 112),Z948,Z948⟩,⟨Z1805,(R Z6126 u74 74),Z1805,Z1805⟩,⟨(R u53 Z2820 53),(R Z7672 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4262 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,(R (R Z5435 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z6418,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1311,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1311,Z1311⟩,⟨(R u46 Z2299 46),(R Z6708 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3359⟩,⟨⟨(R u79 Z732 79),Z4676,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1495,(R Z5766 u42 42),Z1495,Z1495⟩,⟨Z2634,(R Z7237 u64 64),Z2634,Z2634⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R Z5266 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z6194,Z1871,Z1871⟩,⟨(R u120 Z2901 120),(R Z7731 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z253 u14 14),Z4310,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1162,Z5494,Z1162,Z1162⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6492 u64 64),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3072⟩,⟨⟨Z543,(R Z4502 u124 124),Z543,Z543⟩,⟨Z1349,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1349,Z1349⟩,⟨Z2403,(R Z6873 u64 64),Z2403,Z2403⟩,Z3420⟩,⟨⟨(R u79 Z748 79),Z5072,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u78 Z1536 78),(R Z5822 u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2680,(R Z7369 u64 64),Z2680,Z2680⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4126,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5346 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1940,Z6266,Z1940,Z1940⟩,⟨(R u57 Z2922 57),(R Z7807 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4364,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1205 u56 56),(R Z5552 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2221,Z6562,Z2221,Z2221⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z590 68),(R Z4556 u42 42),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1391,(R (R Z5665 u42 42) u112 112),Z1391,Z1391⟩,⟨(R u46 Z2455 46),(R Z7000 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3475⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5118 u32 32) u96 96),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u79 Z1596 79),Z5986,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u53 Z2736 53),Z7490,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4198,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5370 u103 103) u124 124),Z1088,Z1088⟩,⟨Z1986,(R Z6346 u64 64),Z1986,Z1986⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4432 u32 32) u42 42) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,(R Z6649 u64 64),Z2247,Z2247⟩,Z3259⟩,⟨⟨(R u78 Z635 78),Z4614,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5723 u103 103),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7098 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3546⟩,⟨⟨Z897,(R Z5147 u103 103),Z897,Z897⟩,⟨(R Z1736 u42 42),Z6062,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2761 53),Z7579,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z958,(R (R (R Z5236 u32 32) u96 96) u103 103),Z958,Z958⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6146 u74 74),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7686 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4270 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6438,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z493,(R (R Z4465 u32 32) u96 96),Z493,Z493⟩,⟨Z1316,(R (R Z5623 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2342 u110 110),(R Z6734 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3376⟩,⟨⟨(R u79 Z736 79),Z4690,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1499,(R (R Z5772 u42 42) u112 112),Z1499,Z1499⟩,⟨Z2649,(R Z7264 u64 64),Z2649,Z2649⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R (R Z5314 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z6214,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2905 120),(R Z7753 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z264,(R (R Z4318 u32 32) u96 96),Z264,Z264⟩,⟨Z1167,(R (R (R Z5511 u32 32) u42 42) u96 96),Z1167,Z1167⟩,⟨Z2189,Z6506,Z2189,Z2189⟩,Z3076⟩,⟨⟨(R u4 Z554 4),(R Z4518 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1367,(R (R Z5642 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2409,(R (R Z6900 u64 64) u74 74),Z2409,Z2409⟩,Z3427⟩,⟨⟨(R u79 Z752 79),(R Z5078 u42 42),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u78 Z1546 78),Z5837,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2691 u56 56),(R Z7443 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4138 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,Z6294,Z1957,Z1957⟩,⟨(R u57 Z2929 57),Z7824,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4372 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,(R Z5571 u112 112),Z1211,Z1211⟩,⟨Z2230,Z6590,Z2230,Z2230⟩,(R Z3207 u110 110)⟩,⟨⟨Z619,(R Z4567 u42 42),Z619,Z619⟩,⟨Z1398,(R Z5670 u42 42),Z1398,Z1398⟩,⟨Z2461,(R Z7021 u64 64),Z2461,Z2461⟩,Z3495⟩,⟨⟨(R u65 Z843 65),(R (R Z5122 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u117 Z2741 117),Z7503,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4214 u42 42),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1098,(R Z5376 u42 42),Z1098,Z1098⟩,⟨Z2001,Z6362,Z2001,Z2001⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z4440 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u42 42),Z6662,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u79 Z640 79),(R Z4624 u112 112),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1447,(R Z5730 u103 103),Z1447,Z1447⟩,⟨Z2582,(R (R Z7136 u64 64) u74 74),Z2582,Z2582⟩,Z3566⟩,⟨⟨Z911,(R (R Z5154 u42 42) u124 124),Z911,Z911⟩,⟨Z1755,Z6078,Z1755,Z1755⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7596 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,(R (R (R Z5240 u32 32) u96 96) u112 112),Z967,Z967⟩,⟨(R u4 Z1827 4),(R (R Z6166 u64 64) u74 74),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2847 117),Z7700,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4276 u42 42),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1141,(R Z5456 u103 103),Z1141,Z1141⟩,⟨(R u121 Z2123 121),Z6450,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z518 u15 15),(R Z4470 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1336,(R (R Z5627 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2347,Z6794,Z2347,Z2347⟩,Z3386⟩,⟨⟨(R u79 Z740 79),Z4704,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1509,(R (R Z5787 u42 42) u124 124),Z1509,Z1509⟩,⟨Z2661,Z7280,Z2661,Z2661⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R Z5329 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),(R Z6232 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2909 120),(R Z7767 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z277,Z4336,Z277,Z277⟩,⟨Z1175,(R (R Z5515 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2198,Z6526,Z2198,Z2198⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z4526 u103 103) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1374,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1374,Z1374⟩,⟨Z2418,(R Z6945 u64 64),Z2418,Z2418⟩,Z3443⟩,⟨⟨(R u79 Z756 79),(R (R Z5089 u32 32) u96 96),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1566,Z5954,Z1566,Z1566⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7467 u64 64),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4158,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z5357,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),Z6310,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2934 121),(R Z7836 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4394 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1221 120),(R (R Z5590 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2235,Z6610,Z2235,Z2235⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4579 u42 42) u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1415 u32 32),(R Z5691 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2469 46),(R Z7035 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3503⟩,⟨⟨Z859,(R Z5127 u103 103),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z6030 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2747 117),(R Z7521 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4228 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,(R Z5401 u112 112),Z1113,Z1113⟩,⟨Z2032,Z6378,Z2032,Z2032⟩,(R u57 Z2953 57)⟩,⟨⟨Z387,(R (R (R Z4444 u32 32) u96 96) u112 112),Z387,Z387⟩,⟨Z1282,(R (R (R Z5609 u32 32) u42 42) u96 96),Z1282,Z1282⟩,⟨Z2272,(R Z6672 u64 64),Z2272,Z2272⟩,Z3331⟩,⟨⟨(R u78 Z686 78),Z4644,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1470,(R (R Z5751 u103 103) u124 124),Z1470,Z1470⟩,⟨Z2602,(R Z7164 u74 74),Z2602,Z2602⟩,Z3577⟩,⟨⟨Z916,(R Z5176 u112 112),Z916,Z916⟩,⟨Z1763,(R Z6098 u64 64),Z1763,Z1763⟩,⟨(R u117 Z2785 117),(R Z7622 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R Z5245 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z6178,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2895 120),(R Z7717 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z225,Z4291,Z225,Z225⟩,⟨Z1157,(R Z5478 u124 124),Z1157,Z1157⟩,⟨Z2164,Z6470,Z2164,Z2164⟩,(R u121 Z3038 121)⟩,⟨⟨Z529,Z4484,Z529,Z529⟩,⟨(R Z1340 u74 74),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u46 Z2362 46),(R Z6828 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3413⟩,⟨⟨(R u79 Z744 79),Z4730,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u78 Z1532 78),(R Z5801 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2666,(R Z7292 u64 64),Z2666,Z2666⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3935 u42 42),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5342 u32 32) u42 42) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z6246,Z1931,Z1931⟩,⟨(R u57 Z2916 57),Z7788,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4348,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1179,(R (R Z5520 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2214,Z6542,Z2214,Z2214⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z4543 u103 103) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1387,(R (R Z5656 u103 103) u112 112),Z1387,Z1387⟩,⟨(R u79 Z2440 79),(R Z6970 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3470⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5102 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u79 Z1591 79),Z5970,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u53 Z2725 53),(R Z7478 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4182,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1070,(R Z5365 u103 103),Z1070,Z1070⟩,⟨(R Z1976 u110 110),Z6326,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2938 121),(R Z7847 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4422 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z6630,Z2239,Z2239⟩,Z3237⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4586 u42 42),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1422,(R (R (R Z5710 u42 42) u103 103) u112 112),Z1422,Z1422⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7067 u64 64) u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩,⟨⟨Z887,Z5136,Z887,Z887⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R u117 Z2752 117),(R Z7556 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4243 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1119,(R (R Z5431 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z2056 u56 56),Z6402,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4450 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),Z1302,Z1302⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6686 u64 64),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3352⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4654 u112 112),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1475,(R (R Z5761 u42 42) u112 112),Z1475,Z1475⟩,⟨Z2610,(R Z7201 u64 64),Z2610,Z2610⟩,Z3585⟩,⟨⟨Z938,Z5193,Z938,Z938⟩,⟨Z1782,(R Z6110 u74 74),Z1782,Z1782⟩,⟨(R u117 Z2789 117),(R Z7651 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,(R (R Z5222 u32 32) u96 96),Z950,Z950⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6130 u74 74),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u53 Z2821 53),(R Z7677 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4263 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1126,Z1126⟩,⟨(R u57 Z2100 57),Z6422,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4460 u32 32) u96 96) u124 124),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1312,(R (R Z5619 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u46 Z2302 46),(R Z6710 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3372⟩,⟨⟨(R u79 Z733 79),(R Z4682 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1496,(R (R Z5768 u42 42) u112 112),Z1496,Z1496⟩,⟨Z2635,(R Z7247 u64 64),Z2635,Z2635⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R Z5285 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z6202,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2902 120),(R Z7732 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z254 u14 14),Z4312,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1163,(R Z5500 u124 124),Z1163,Z1163⟩,⟨(R Z2186 u74 74),Z6494,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R Z3073 u64 64)⟩,⟨⟨Z546,Z4506,Z546,Z546⟩,⟨Z1358,(R (R Z5638 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2404,(R Z6877 u64 64),Z2404,Z2404⟩,Z3422⟩,⟨⟨(R u79 Z749 79),(R (R Z5075 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u78 Z1543 78),Z5823,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2681,(R Z7391 u64 64),Z2681,Z2681⟩,Z3682⟩⟩,⟨⟨⟨Z88,Z4128,Z88,Z88⟩,⟨(R u53 Z1032 53),(R (R Z5347 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1942 46),Z6270,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2926 57),(R Z7816 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4369 u32 32) u96 96),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5559 u112 112),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2222,(R Z6568 u64 64),Z2222,Z2222⟩,Z3197⟩,⟨⟨(R u68 Z592 68),(R Z4560 u42 42),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1392,(R Z5666 u42 42),Z1392,Z1392⟩,⟨(R u46 Z2456 46),Z7004,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3488⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z5119 u32 32) u96 96),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u79 Z1598 79),Z5994,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u117 Z2737 117),Z7492,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4202 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1090,(R Z5371 u103 103),Z1090,Z1090⟩,⟨Z1990,(R Z6348 u64 64),Z1990,Z1990⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4436 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R Z6650 u64 64),Z2248,Z2248⟩,Z3260⟩,⟨⟨(R u79 Z637 79),Z4616,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1444 u124 124),(R Z5724 u103 103),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2560,(R Z7109 u74 74),Z2560,Z2560⟩,Z3550⟩,⟨⟨Z899,(R Z5148 u42 42),Z899,Z899⟩,⟨(R Z1738 u42 42),Z6066,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2762 53),Z7580,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R (R (R Z5237 u32 32) u42 42) u96 96),Z961,Z961⟩,⟨(R Z1817 u103 103),(R Z6150 u74 74),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7687 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4272 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R (R Z5441 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u121 Z2117 121),Z6442,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z514 u15 15),(R (R Z4466 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1325,(R (R Z5624 u32 32) u96 96),Z1325,Z1325⟩,⟨(R Z2344 u110 110),(R (R Z6747 u64 64) u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3382⟩,⟨⟨(R u79 Z737 79),Z4692,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1500,(R Z5774 u42 42),Z1500,Z1500⟩,⟨Z2658,(R Z7271 u64 64),Z2658,Z2658⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z5319,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),Z6222,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2906 120),Z7754,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4320 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1169,(R (R Z5512 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2193,Z6510,Z2193,Z2193⟩,(R Z3077 u64 64)⟩,⟨⟨(R u4 Z555 4),(R Z4520 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1368,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1368,Z1368⟩,⟨Z2412,Z6914,Z2412,Z2412⟩,Z3428⟩,⟨⟨(R u79 Z753 79),(R Z5081 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1548 u96 96),(R Z5841 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u120 Z2693 120),Z7447,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4140 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5352 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z6298,Z1963,Z1963⟩,⟨(R u121 Z2930 121),(R Z7831 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4378 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1212 120),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2232,(R Z6600 u64 64),Z2232,Z2232⟩,(R Z3208 u110 110)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4568 u42 42),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1403,(R Z5680 u112 112),Z1403,Z1403⟩,⟨Z2463,(R Z7026 u64 64),Z2463,Z2463⟩,Z3498⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6018,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2742 117),Z7504,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4220,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,(R Z5380 u42 42),Z1101,Z1101⟩,⟨Z2003,Z6366,Z2003,Z2003⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2266 u42 42),Z6666,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 Z641 79),Z4632,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1450,(R Z5731 u103 103),Z1450,Z1450⟩,⟨Z2585,(R (R Z7144 u64 64) u74 74),Z2585,Z2585⟩,Z3568⟩,⟨⟨Z913,(R Z5165 u112 112),Z913,Z913⟩,⟨(R Z1760 u100 100),Z6082,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7600,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5241 u32 32) u96 96),Z969,Z969⟩,⟨(R u4 Z1828 4),(R (R Z6168 u64 64) u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2890 120),Z7702,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4282,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R Z5471 u42 42),Z1146,Z1146⟩,⟨(R u121 Z2125 121),Z6458,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z519 u15 15),(R Z4472 u103 103),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1337 u74 74),(R (R (R Z5629 u32 32) u96 96) u124 124),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u46 Z2350 46),Z6795,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3388⟩,⟨⟨(R u79 Z741 79),Z4706,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1518,(R Z5788 u42 42),Z1518,Z1518⟩,⟨Z2662,(R Z7282 u64 64),Z2662,Z2662⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R u68 Z1008 68),(R Z5333 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1919 u103 103),Z6234,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u120 Z2910 120),(R Z7768 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z281,Z4340,Z281,Z281⟩,⟨Z1176,(R (R Z5516 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2207,(R Z6529 u64 64),Z2207,Z2207⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4528 u103 103) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1375,Z1375⟩,⟨(R Z2423 u15 15),Z6950,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3445⟩,⟨⟨Z758,Z5090,Z758,Z758⟩,⟨Z1568,(R Z5958 u74 74),Z1568,Z1568⟩,⟨(R u53 Z2721 53),(R Z7473 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4162 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z5358,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z6314,Z1973,Z1973⟩,⟨(R u121 Z2935 121),(R Z7841 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4398,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1224 120),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2236,Z6618,Z2236,Z2236⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4580 u42 42) u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1417 u32 32),(R Z5692 u112 112),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2472,(R Z7036 u64 64),Z2472,Z2472⟩,Z3505⟩,⟨⟨Z864,Z5130,Z864,Z864⟩,⟨(R u65 Z1698 65),Z6034,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),(R Z7530 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4230,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R Z5402 u112 112),Z1114,Z1114⟩,⟨Z2052,Z6382,Z2052,Z2052⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4446 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R (R (R (R Z5610 u32 32) u42 42) u96 96) u112 112),Z1288,Z1288⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6677,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3337⟩,⟨⟨(R u78 Z692 78),Z4646,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1471,(R Z5753 u42 42),Z1471,Z1471⟩,⟨Z2607,(R (R Z7166 u64 64) u74 74),Z2607,Z2607⟩,Z3581⟩,⟨⟨Z917,(R Z5177 u112 112),Z917,Z917⟩,⟨Z1765,(R Z6100 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2786 117),(R Z7631 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R Z5246 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z6182,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2896 120),Z7720,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z228,Z4296,Z228,Z228⟩,⟨Z1158,Z5486,Z1158,Z1158⟩,⟨Z2176,Z6474,Z2176,Z2176⟩,(R u121 Z3039 121)⟩,⟨⟨(R u79 Z531 79),(R Z4486 u112 112),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1341,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1341,Z1341⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),(R Z6838 u64 64),(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,Z3415⟩,⟨⟨(R u79 Z745 79),Z4732,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1533,Z5802,Z1533,Z1533⟩,⟨Z2668,(R Z7342 u64 64),Z2668,Z2668⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3950,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5343 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1935 46),Z6250,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2918 57),(R Z7790 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z304,Z4352,Z304,Z304⟩,⟨Z1180,(R Z5534 u103 103),Z1180,Z1180⟩,⟨Z2216,Z6546,Z2216,Z2216⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z580 68),(R Z4546 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1388,(R (R Z5660 u103 103) u124 124),Z1388,Z1388⟩,⟨(R u79 Z2443 79),(R Z6981 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3471⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5115 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1592,Z5974,Z1592,Z1592⟩,⟨(R u53 Z2726 53),Z7480,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4190,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1076,(R (R Z5366 u103 103) u112 112),Z1076,Z1076⟩,⟨Z1981,Z6330,Z1981,Z1981⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z4424 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R (R Z5596 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z6634,Z2240,Z2240⟩,Z3244⟩,⟨⟨(R u78 Z631 78),Z4592,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1423,(R (R (R Z5714 u42 42) u103 103) u124 124),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7081 u64 64) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3534⟩,⟨⟨Z888,Z5137,Z888,Z888⟩,⟨Z1724,Z6050,Z1724,Z1724⟩,⟨(R u53 Z2758 53),(R Z7560 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4250,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1121,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1121,Z1121⟩,⟨(R u120 Z2072 120),Z6406,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4452 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,(R (R (R Z5615 u32 32) u42 42) u96 96),Z1305,Z1305⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6702,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3353⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4656 u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1476,(R Z5762 u42 42),Z1476,Z1476⟩,⟨Z2611,Z7206,Z2611,Z2611⟩,Z3586⟩,⟨⟨Z940,(R (R Z5195 u32 32) u96 96),Z940,Z940⟩,⟨Z1787,(R Z6114 u74 74),Z1787,Z1787⟩,⟨(R u53 Z2817 53),Z7655,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3840,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z952,(R Z5228 u112 112),Z952,Z952⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6138 u74 74),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u53 Z2822 53),Z7679,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4264 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R (R Z5437 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u57 Z2102 57),Z6426,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z464 u42 42),(R (R Z4462 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1313,(R (R Z5620 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2321,(R Z6712 u64 64),Z2321,Z2321⟩,Z3373⟩,⟨⟨(R u79 Z734 79),Z4686,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1497,(R (R Z5769 u42 42) u112 112),Z1497,Z1497⟩,⟨Z2639,(R Z7256 u64 64),Z2639,Z2639⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z5296 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z6206,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2903 120),(R Z7740 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u78 Z262 78),Z4314,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1164,(R (R Z5509 u32 32) u96 96),Z1164,Z1164⟩,⟨(R (R Z2187 u74 74) u110 110),Z6498,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z548 4),Z4508,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1363,Z1363⟩,⟨Z2406,(R Z6882 u64 64),Z2406,Z2406⟩,Z3424⟩,⟨⟨(R u79 Z750 79),Z5076,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1544,Z5830,Z1544,Z1544⟩,⟨(R Z2689 u56 56),(R Z7396 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4134,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,Z6286,Z1951,Z1951⟩,⟨(R u57 Z2927 57),Z7820,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4370 u32 32) u96 96),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5564,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2224,Z6570,Z2224,Z2224⟩,(R Z3205 u110 110)⟩,⟨⟨Z599,(R (R Z4564 u42 42) u112 112),Z599,Z599⟩,⟨Z1393,(R Z5667 u42 42),Z1393,Z1393⟩,⟨(R u46 Z2458 46),(R Z7008 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3489⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1599 79),Z5998,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u117 Z2738 117),(R Z7500 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4204 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R Z5374 u42 42),Z1093,Z1093⟩,⟨Z1995,Z6350,Z1995,Z1995⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4438 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2259,(R Z6652 u64 64),Z2259,Z2259⟩,Z3261⟩,⟨⟨(R u79 Z638 79),Z4618,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5726 u103 103),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2576,(R (R Z7117 u64 64) u74 74),Z2576,Z2576⟩,Z3563⟩,⟨⟨Z905,(R Z5151 u42 42),Z905,Z905⟩,⟨Z1743,Z6070,Z1743,Z1743⟩,⟨(R u53 Z2763 53),Z7586,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z964,(R (R Z5238 u32 32) u96 96),Z964,Z964⟩,⟨(R u4 Z1822 4),(R Z6158 u74 74),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2843 117),(R Z7696 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4274 u42 42),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R (R Z5442 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u121 Z2119 121),(R Z6446 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z515 u15 15),(R (R Z4467 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1329,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1329,Z1329⟩,⟨(R Z2345 u110 110),(R Z6763 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3384⟩,⟨⟨(R u79 Z738 79),(R Z4699 u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1505,(R Z5777 u42 42),Z1505,Z1505⟩,⟨Z2659,Z7275,Z2659,Z2659⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R Z5320 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z6226,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2907 120),(R Z7758 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4326 u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1172,(R (R Z5513 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2194,Z6514,Z2194,Z2194⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z557 4),(R Z4522 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1372,(R (R Z5645 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2413,(R Z6916 u64 64),Z2413,Z2413⟩,Z3430⟩,⟨⟨(R u79 Z754 79),Z5082,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1553,(R Z5845 u112 112),Z1553,Z1553⟩,⟨(R u120 Z2699 120),Z7448,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4142,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z5355,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z6302,Z1966,Z1966⟩,⟨(R u121 Z2932 121),(R Z7832 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4382 u42 42),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1215 120),(R (R (R Z5588 u32 32) u42 42) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4570 u42 42),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1409,(R Z5684 u124 124),Z1409,Z1409⟩,⟨(R u46 Z2465 46),Z7028,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3500⟩,⟨⟨(R u65 Z851 65),(R (R Z5125 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6022,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),(R Z7511 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4222,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1102,(R Z5397 u112 112),Z1102,Z1102⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,(R Z6669 u64 64),Z2267,Z2267⟩,Z3319⟩,⟨⟨(R u78 Z680 78),(R Z4638 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1453,(R (R Z5736 u103 103) u112 112),Z1453,Z1453⟩,⟨Z2600,(R (R Z7157 u64 64) u74 74),Z2600,Z2600⟩,Z3570⟩,⟨⟨Z914,Z5167,Z914,Z914⟩,⟨(R Z1761 u100 100),Z6090,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7617 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z5242 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1831 4),Z6170,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2891 120),(R Z7704 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4286 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,(R Z5472 u42 42),Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z525 79),(R Z4476 u42 42),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1338 u74 74),(R (R Z5630 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u46 Z2351 46),Z6803,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3390⟩,⟨⟨(R u79 Z742 79),(R Z4722 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5795,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2663,(R Z7286 u64 64),Z2663,Z2663⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3907,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5340 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨(R u120 Z2911 120),(R Z7781 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z291,(R Z4344 u112 112),Z291,Z291⟩,⟨Z1177,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1177,Z1177⟩,⟨Z2210,(R Z6530 u64 64),Z2210,Z2210⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z564 4),(R Z4530 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1378,(R (R Z5652 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2426 u15 15),Z6956,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3446⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5094,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1571,Z5962,Z1571,Z1571⟩,⟨(R u53 Z2722 53),Z7474,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4166,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z5360 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u110 110),Z6318,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2936 121),(R Z7842 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4411 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1229 u96 96),(R (R Z5592 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2237,Z6622,Z2237,Z2237⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4583 u42 42),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1419 u32 32),(R Z5705 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2479 u64 64),(R Z7044 u74 74),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3527⟩,⟨⟨Z882,(R Z5131 u112 112),Z882,Z882⟩,⟨(R u65 Z1700 65),Z6038,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2750 117),(R Z7538 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4236,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R (R Z5418 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z2053 u56 56),Z6394,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4448 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,(R (R (R Z5611 u32 32) u42 42) u96 96),Z1299,Z1299⟩,⟨(R (R Z2290 u100 100) u112 112),Z6678,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3341⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z4650 u112 112),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1472,(R Z5755 u42 42),Z1472,Z1472⟩,⟨Z2608,(R (R Z7171 u64 64) u74 74),Z2608,Z2608⟩,Z3582⟩,⟨⟨Z928,Z5185,Z928,Z928⟩,⟨Z1770,(R Z6102 u74 74),Z1770,Z1770⟩,⟨(R u117 Z2787 117),Z7634,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z5247 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z6186,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2897 120),(R Z7722 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4303 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1160,(R Z5492 u112 112),Z1160,Z1160⟩,⟨(R Z2183 u110 110),Z6482,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u79 Z532 79),(R Z4488 u112 112),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1346,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1346,Z1346⟩,⟨Z2401,(R Z6847 u64 64),Z2401,Z2401⟩,Z3417⟩,⟨⟨(R u79 Z746 79),(R (R Z5060 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u78 Z1534 78),Z5816,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2674,(R Z7352 u64 64),Z2674,Z2674⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4122,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5344 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,Z6254,Z1937,Z1937⟩,⟨(R u57 Z2920 57),(R Z7795 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4359 u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1181,(R Z5549 u42 42),Z1181,Z1181⟩,⟨Z2219,Z6550,Z2219,Z2219⟩,Z3158⟩,⟨⟨(R u68 Z581 68),(R Z4548 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1389,(R Z5663 u42 42),Z1389,Z1389⟩,⟨(R u79 Z2446 79),Z6983,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3472⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z5116 u32 32) u96 96) u103 103),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u79 Z1593 79),Z5978,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2729 53),(R Z7482 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4192,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1081,(R Z5367 u103 103),Z1081,Z1081⟩,⟨Z1982,Z6338,Z1982,Z1982⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R (R Z5597 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z6642,Z2241,Z2241⟩,Z3247⟩,⟨⟨(R u78 Z632 78),(R Z4594 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1441 u96 96),(R Z5717 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7083 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3540⟩,⟨⟨Z892,(R Z5140 u103 103),Z892,Z892⟩,⟨(R Z1734 u42 42),Z6054,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2759 53),(R Z7566 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z4258,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1123,(R (R (R Z5433 u32 32) u42 42) u96 96),Z1123,Z1123⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z6410,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1309,(R (R (R Z5616 u32 32) u42 42) u96 96),Z1309,Z1309⟩,⟨Z2295,(R Z6705 u64 64),Z2295,Z2295⟩,Z3355⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4666 u112 112),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1484,(R Z5763 u42 42),Z1484,Z1484⟩,⟨Z2613,(R Z7214 u64 64),Z2613,Z2613⟩,Z3587⟩,⟨⟨Z941,(R Z5201 u112 112),Z941,Z941⟩,⟨Z1789,(R Z6118 u74 74),Z1789,Z1789⟩,⟨(R u53 Z2818 53),(R Z7659 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28820 ok28820)
