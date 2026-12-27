import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s10469 : Store4 := (node (node (node (node (node (lf 155659) (lf 8120901719) (lf 126452763508790) (lf 155659)) (node (lf 1812127763) (lf 1071984270166769830) (lf 8322482228) (lf 1812127763)) (node (lf 15637749925) (lf 8121147447) (lf 1080987064193646688) (lf 15637749925)) (node (lf 5973352521) (lf 3244351) (lf 5973352521) (lf 5973352521))) (node (node (lf 319495) (lf 6510305357) (lf 112155286749228) (lf 319495)) (node (lf 5973155865) (lf 8389533805) (lf 123153356161078) (lf 5973155865)) (node (lf 1387172460663054372) (lf 115457101795695841518534718) (lf 1153022669072302092) (lf 1387172460663054372)) (node (lf 13893198019) (lf 3457381) (lf 13893198019) (lf 13893198019))) (node (node (lf 1384601) (lf 15101321435) (lf 1026943867054456876) (lf 1384601)) (node (lf 1220749) (lf 16175194343) (lf 112158508236876) (lf 1220749)) (node (lf 12416516248) (lf 3260681) (lf 1153022670414479392) (lf 12416516248)) (node (lf 44535523106831) (lf 3187075) (lf 44535523106831) (lf 44535523106831))) (node (node (lf 1171595) (lf 1153045214564909216) (lf 981897974504865844) (lf 1171595)) (node (lf 55528894341157) (lf 9445818464107210014896) (lf 1008926169741606998) (lf 55528894341157)) (node (lf 918844288368394372) (lf 3326231) (lf 7969876246530466807864) (lf 918844288368394372)) (node (lf 8855446076609906966672) (lf 112159112134700) (lf 8855446076609906966672) (lf 8855446076609906966672)))) (node (node (node (lf 106661890015364) (lf 123159866572952) (lf 139646903238710) (lf 106661890015364)) (node (lf 1237015) (lf 66528037642343) (lf 981896874993221686) (lf 1237015)) (node (lf 16040468623) (lf 7986798679) (lf 1144039658134372452) (lf 16040468623)) (node (lf 14027399367) (lf 3522881) (lf 14027399367) (lf 14027399367))) (node (node (lf 1368199) (lf 8389353549) (lf 112155958018092) (lf 1368199)) (node (lf 14563877015) (lf 8389501005) (lf 126452159529014) (lf 14563877015)) (node (lf 11437512784544570728486) (lf 141304358904033) (lf 6789122476433113088020) (lf 11437512784544570728486)) (node (lf 14698504331) (lf 3408241) (lf 14698504331) (lf 14698504331))) (node (node (lf 1006739467) (lf 17114587355) (lf 139646433427500) (lf 1006739467)) (node (lf 14966513807) (lf 16040911055) (lf 8412724216084984234060) (lf 14966513807)) (node (lf 4228325409) (lf 3260685) (lf 1153022670682914852) (lf 4228325409)) (node (lf 122609573945543) (lf 3416479) (lf 122609573945543) (lf 122609573945543))) (node (node (lf 2214731791) (lf 843875) (lf 8322203700) (lf 2214731791)) (node (lf 126455112851590) (lf 13651140118578578866258) (lf 123153624596566) (lf 126455112851590)) (node (lf 98530627489893313900199942) (lf 3178785) (lf 1153040265016705092) (lf 98530627489893313900199942)) (node (lf 745555) (lf 8926461996) (lf 745555) (lf 745555)))) (node (node (node (lf 303109) (lf 1794139) (lf 139646433427461) (lf 303109)) (node (lf 1677910037) (lf 108807456308923179341512744) (lf 123151745466422) (lf 1677910037)) (node (lf 15973351566) (lf 1024123) (lf 139646433460344) (lf 15973351566)) (node (lf 14564270277) (lf 3227975) (lf 14564270277) (lf 14564270277))) (node (node (lf 1384583) (lf 1826911) (lf 1144027563506122796) (lf 1384583)) (node (lf 14564139161) (lf 15906676941) (lf 139646433460278) (lf 14564139161)) (node (lf 66524279136309) (lf 141304291786976) (lf 1153022669609173012) (lf 66524279136309)) (node (lf 44535388872717) (lf 3359091) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 13624254603) (lf 6510338081) (lf 123151745204276) (lf 13624254603)) (node (lf 14899396750) (lf 1958095) (lf 1144026463994871884) (lf 14899396750)) (node (lf 175926021652512) (lf 3260687) (lf 140749300023344) (lf 175926021652512)) (node (lf 8781587041621250719886) (lf 3359103) (lf 8781587041621250719886) (lf 8781587041621250719886))) (node (node (lf 5436219409) (lf 129757943210148) (lf 119854821228596) (lf 5436219409)) (node (lf 7046832169) (lf 8389566565) (lf 8412724223781565628506) (lf 7046832169)) (node (lf 927851487757353094) (lf 3162407) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 729157) (lf 125351036878853) (lf 729157) (lf 729157)))) (node (node (node (lf 1351813) (lf 14899962058) (lf 139647037456508) (lf 1351813)) (node (lf 2214797333) (lf 1958125) (lf 119854821228598) (lf 2214797333)) (node (lf 7583703085) (lf 2089087) (lf 17180680254) (lf 7583703085)) (node (lf 6107553867) (lf 3178841) (lf 6107553867) (lf 6107553867))) (node (node (lf 1646725) (lf 69825364451415) (lf 1026940568519524396) (lf 1646725)) (node (lf 155037179535370) (lf 7584211023) (lf 1008918473160179788) (lf 155037179535370)) (node (lf 1515688) (lf 3547567) (lf 1153022669743390742) (lf 1515688)) (node (lf 130306155323533) (lf 3252619) (lf 130306155323533) (lf 130306155323533))) (node (node (lf 918813498284261508) (lf 6510288929) (lf 1026932871938015284) (lf 918813498284261508)) (node (lf 1319057) (lf 132507057856689) (lf 8855419053356566134862) (lf 1319057)) (node (lf 4765294659) (lf 3211543) (lf 1153040263674527792) (lf 4765294659)) (node (lf 62128917192781) (lf 3473791) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 14026940557) (lf 57731273252903) (lf 123153624596532) (lf 14026940557)) (node (lf 12416524455) (lf 958517) (lf 9372026973210245202010) (lf 12416524455)) (node (lf 7047028807) (lf 3424565) (lf 7047028807) (lf 7047028807)) (node (lf 48934106488855) (lf 8926494772) (lf 48934106488855) (lf 48934106488855))))) (node (node (node (node (lf 548875) (lf 8120967257) (lf 131950321729590) (lf 548875)) (node (lf 1220629) (lf 130857387475110) (lf 139646433427508) (lf 1220629)) (node (lf 12416589993) (lf 8523800679) (lf 123153624793184) (lf 12416589993)) (node (lf 7047094345) (lf 3350935) (lf 7047094345) (lf 7047094345))) (node (node (lf 581639) (lf 8389402715) (lf 119852807667756) (lf 581639)) (node (lf 10268893333) (lf 7584194605) (lf 123153624596534) (lf 10268893333)) (node (lf 1387172460663054356) (lf 17181958382) (lf 1153002877996924942) (lf 1387172460663054356)) (node (lf 14698537163) (lf 3457383) (lf 14698537163) (lf 14698537163))) (node (node (lf 1646745) (lf 15101321423) (lf 123153624596524) (lf 1646745)) (node (lf 10805764239) (lf 16175194319) (lf 1144026463994560588) (lf 10805764239)) (node (lf 8523341879) (lf 3326217) (lf 140748226281504) (lf 8523341879)) (node (lf 52232238784527) (lf 3219847) (lf 52232238784527) (lf 52232238784527))) (node (node (lf 13892706443) (lf 1153045214564843680) (lf 113257751363636) (lf 13892706443)) (node (lf 11275640964) (lf 9445818464107209818288) (lf 119855089664086) (lf 11275640964)) (node (lf 8412634141899923931268) (lf 3195163) (lf 1153040264211398712) (lf 8412634141899923931268)) (node (lf 8855446076609906933904) (lf 125353251864620) (lf 8855446076609906933904) (lf 8855446076609906933904)))) (node (node (node (lf 1089541) (lf 15034163352) (lf 123154228772960) (lf 1089541)) (node (lf 10256632912558071889926) (lf 66528037642341) (lf 112158239719478) (lf 10256632912558071889926)) (node (lf 16040386703) (lf 7986667575) (lf 1144039658134405220) (lf 16040386703)) (node (lf 14564270279) (lf 3547567) (lf 14564270279) (lf 14564270279))) (node (node (lf 1630343) (lf 794701) (lf 981896874993221676) (lf 1630343)) (node (lf 12416393365) (lf 8389500973) (lf 131949717749814) (lf 12416393365)) (node (lf 11437512784544570728470) (lf 17249059056) (lf 1153018271562596372) (lf 11437512784544570728470)) (node (lf 8043708269824413548682) (lf 3441009) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 1812045835) (lf 1144037465621479630) (lf 139646433460268) (lf 1812045835)) (node (lf 10738647182) (lf 1958119) (lf 1008918474770874444) (lf 10738647182)) (node (lf 4228259873) (lf 3162383) (lf 1153018272770555942) (lf 4228259873)) (node (lf 114912858267791) (lf 3441021) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 5435957263) (lf 57731139018789) (lf 139646433148980) (lf 5435957263)) (node (lf 1384489) (lf 8389599349) (lf 1144037459110920278) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 3211553) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6107619411) (lf 139646432804869) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 565253) (lf 6376087579) (lf 139646903238776) (lf 565253)) (node (lf 2214797335) (lf 132506789404901) (lf 8322203702) (lf 2214797335)) (node (lf 15973269646) (lf 1040507) (lf 972878681226281016) (lf 15973269646)) (node (lf 14564335817) (lf 3260743) (lf 14564335817) (lf 14564335817))) (node (node (lf 1187973) (lf 69825498701911) (lf 123151745466412) (lf 1187973)) (node (lf 155032951603210) (lf 1957999) (lf 927853679196356684) (lf 155032951603210)) (node (lf 8120639543) (lf 17248944352) (lf 1153029266679037972) (lf 8120639543)) (node (lf 5436448781) (lf 3391859) (lf 5436448781) (lf 5436448781))) (node (node (lf 13624270987) (lf 53332690018385) (lf 8321941556) (lf 13624270987)) (node (lf 1318945) (lf 1974385) (lf 1008919572671807566) (lf 1318945)) (node (lf 175926021586976) (lf 3326223) (lf 1153029268558086192) (lf 175926021586976)) (node (lf 8781650092566125297806) (lf 3383707) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 9731956877) (lf 1062977070777794724) (lf 119855089664052) (lf 9731956877)) (node (lf 7046897705) (lf 1024117) (lf 1008926171352268890) (lf 7046897705)) (node (lf 4899528773) (lf 3227943) (lf 4899528773) (lf 4899528773)) (node (lf 729109) (lf 125351036878855) (lf 729109) (lf 729109)))) (node (node (node (lf 1613957) (lf 1794250) (lf 119852807651372) (lf 1613957)) (node (lf 5972893717) (lf 1958091) (lf 119855089664054) (lf 5972893717)) (node (lf 16174686377) (lf 14093884496544902529118) (lf 792710503452590092) (lf 16174686377)) (node (lf 13758980291) (lf 3342681) (lf 13758980291) (lf 13758980291))) (node (node (lf 1253521) (lf 69825364451407) (lf 1080983764853276716) (lf 1253521)) (node (lf 10805747853) (lf 8523735143) (lf 1035940071327055948) (lf 10805747853)) (node (lf 1515672) (lf 3383707) (lf 140749299908634) (lf 1515672)) (node (lf 1062963875027697860) (lf 3375481) (lf 1062963875027697860) (lf 1062963875027697860))) (node (node (lf 1171471) (lf 6510223393) (lf 112158239719476) (lf 1171471)) (node (lf 1843361) (lf 141303419347121) (lf 981897976786665550) (lf 1843361)) (node (lf 13356277955) (lf 3227927) (lf 1153043562209460272) (lf 13356277955)) (node (lf 132505178595533) (lf 3539327) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 14027071633) (lf 108203214782563297027211302) (lf 1144037459110920244) (lf 14027071633)) (node (lf 15637749927) (lf 8523817079) (lf 1144034160576233562) (lf 15637749927)) (node (lf 5436416069) (lf 3473717) (lf 5436416069) (lf 5436416069)) (node (lf 52232641372183) (lf 112159112134710) (lf 52232641372183) (lf 52232641372183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 103972048137830297584074776) (lf 8926462006) (lf 77978150488493595035746308)) (node (lf 10182836929063844724740) (lf 1908841) (lf 139646433460276) (lf 10182836929063844724740)) (node (lf 15637881001) (lf 8523800663) (lf 1144037459111116896) (lf 15637881001)) (node (lf 7047159881) (lf 3375425) (lf 7047159881) (lf 7047159881))) (node (node (lf 1171591) (lf 745549) (lf 123151745204268) (lf 1171591)) (node (lf 10805780631) (lf 8389501029) (lf 1144037459110920246) (lf 10805780631)) (node (lf 34638441930775) (lf 140754603065566) (lf 1153018271159943182) (lf 34638441930775)) (node (lf 13893197963) (lf 3342697) (lf 13893197963) (lf 13893197963))) (node (node (lf 1646761) (lf 17114603743) (lf 125352647884844) (lf 1646761)) (node (lf 14966595735) (lf 1974511) (lf 8265123241897275113548) (lf 14966595735)) (node (lf 174830805049398) (lf 3195149) (lf 1153018272636338212) (lf 174830805049398)) (node (lf 52232104501263) (lf 3375485) (lf 52232104501263) (lf 52232104501263))) (node (node (lf 1695887) (lf 1153045214162190496) (lf 123151745466420) (lf 1695887)) (node (lf 1368103) (lf 9445818464106941382832) (lf 1144034160575987798) (lf 1368103)) (node (lf 1630279) (lf 3244315) (lf 140751447654462) (lf 1630279)) (node (lf 8855446076609772716176) (lf 126452763508780) (lf 8855446076609772716176) (lf 8855446076609772716176)))) (node (node (node (lf 106501) (lf 14564262040) (lf 123154362990688) (lf 106501)) (node (lf 10256777027746147745798) (lf 66528037642313) (lf 112158508154934) (lf 10256777027746147745798)) (node (lf 11812520078) (lf 13872496543863466164280) (lf 1080990362728530022) (lf 11812520078)) (node (lf 15638012103) (lf 3195205) (lf 15638012103) (lf 15638012103))) (node (node (lf 79791760605869320014184452) (lf 1024097) (lf 1026932871938015276) (lf 79791760605869320014184452)) (node (lf 14563877013) (lf 16175177957) (lf 8322482230) (lf 14563877013)) (node (lf 1515577) (lf 17249059040) (lf 7231952420594004721684) (lf 1515577)) (node (lf 1679437) (lf 3457393) (lf 1679437) (lf 1679437))) (node (node (lf 1812062219) (lf 1843297) (lf 112155286749236) (lf 1812062219)) (node (lf 14899478678) (lf 17114718415) (lf 1008918475039309900) (lf 14899478678)) (node (lf 3825606689) (lf 3211535) (lf 7231952435987167510576) (lf 3825606689)) (node (lf 122609573945487) (lf 3473789) (lf 122609573945487) (lf 122609573945487))) (node (node (lf 2214731789) (lf 107598678076773038304280612) (lf 1026940568519524404) (lf 2214731789)) (node (lf 7046766631) (lf 991349) (lf 131949717749846) (lf 7046766631)) (node (lf 127007486189767) (lf 3244321) (lf 127007486189767) (lf 127007486189767)) (node (lf 5973368853) (lf 139646432804871) (lf 5973368853) (lf 5973368853)))) (node (node (node (lf 1155205) (lf 14899962058) (lf 139646433427463) (lf 1155205)) (node (lf 3825410071) (lf 909421) (lf 1026940568519524406) (lf 3825410071)) (node (lf 1450033) (lf 1007707) (lf 140749837197368) (lf 1450033)) (node (lf 15638077641) (lf 3342663) (lf 15638077641) (lf 15638077641))) (node (node (lf 1253509) (lf 69825498701903) (lf 139646433148972) (lf 1253509)) (node (lf 1270064574753816586) (lf 7584211047) (lf 927853681746493516) (lf 1270064574753816586)) (node (lf 8120639541) (lf 3260675) (lf 1153040261795479572) (lf 8120639541)) (node (lf 114912724082829) (lf 3424627) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 111060205011083) (lf 53332690018337) (lf 139646432886836) (lf 111060205011083)) (node (lf 1297089471455625232) (lf 13577312605488510992432) (lf 113258019864654) (lf 1297089471455625232)) (node (lf 175925618933792) (lf 3227925) (lf 1153030368069730352) (lf 175925618933792)) (node (lf 62127843434573) (lf 3408255) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 10805715087) (lf 127558718357668) (lf 1144034160575987764) (lf 10805715087)) (node (lf 11342766245) (lf 8389566517) (lf 1008926171620704346) (lf 11342766245)) (node (lf 5436416071) (lf 3309863) (lf 5436416071) (lf 5436416071)) (node (lf 565269) (lf 8926462004) (lf 565269) (lf 565269)))) (node (node (node (lf 122887) (lf 14899962058) (lf 8321925164) (lf 122887)) (node (lf 3825475609) (lf 15973843146) (lf 1144034160575987766) (lf 3825475609)) (node (lf 131953274978448) (lf 14093884496544902529086) (lf 1153018271025725452) (lf 131953274978448)) (node (lf 14698520779) (lf 3244383) (lf 14698520779) (lf 14698520779))) (node (node (lf 1384593) (lf 69825364418639) (lf 119855089664044) (lf 1384593)) (node (lf 1319061) (lf 7449927759) (lf 1080976068271849548) (lf 1319061)) (node (lf 12416516248) (lf 3178761) (lf 140749836845082) (lf 12416516248)) (node (lf 1695823) (lf 3424633) (lf 1695823) (lf 1695823))) (node (node (lf 1215980696489771014) (lf 53332287299617) (lf 112158508154932) (lf 1215980696489771014)) (node (lf 2617548835) (lf 132507057660081) (lf 1008919574550937678) (lf 2617548835)) (node (lf 13624713411) (lf 3277079) (lf 1153049059767681072) (lf 13624713411)) (node (lf 8855446076609906966728) (lf 8925904940) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 1543675923) (lf 130857454854342) (lf 131949449314356) (lf 1543675923)) (node (lf 11879653541) (lf 8121147495) (lf 1144034160576266330) (lf 11879653541)) (node (lf 5973286981) (lf 3522869) (lf 5973286981) (lf 5973286981)) (node (lf 1777753) (lf 119855693643830) (lf 1777753) (lf 1777753))))) (node (node (node (node (lf 1597579) (lf 15034163400) (lf 8926494774) (lf 1597579)) (node (lf 10201768068) (lf 66527500755045) (lf 112155958018102) (lf 10201768068)) (node (lf 26941055082509) (lf 8523800631) (lf 1144037459111149664) (lf 26941055082509)) (node (lf 13490512069) (lf 3408193) (lf 13490512069) (lf 13490512069))) (node (node (lf 1237127) (lf 1024091) (lf 8321941548) (lf 1237127)) (node (lf 12416393367) (lf 7315693613) (lf 125352647884854) (lf 12416393367)) (node (lf 34638307581975) (lf 17114710238) (lf 1153022669206519822) (lf 34638307581975)) (node (lf 14698504387) (lf 3285391) (lf 14698504387) (lf 14698504387))) (node (node (lf 7379454317793767374980) (lf 14967070927) (lf 1144046255204073516) (lf 7379454317793767374980)) (node (lf 14966595727) (lf 17114718439) (lf 981896877275037772) (lf 14966595727)) (node (lf 4228325425) (lf 3244301) (lf 7231952429390097743908) (lf 4228325425)) (node (lf 100949364644899552838074382) (lf 3391869) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 1140973581) (lf 827491) (lf 8053768244) (lf 1140973581)) (node (lf 10846928731713944436742) (lf 9445818463007429755056) (lf 1080987063388209238) (lf 10846928731713944436742)) (node (lf 56630687948871) (lf 3277083) (lf 140752387293246) (lf 56630687948871)) (node (lf 712787) (lf 131950321729580) (lf 712787) (lf 712787)))) (node (node (node (lf 172037) (lf 123159866572952) (lf 8926494840) (lf 172037)) (node (lf 10201784454) (lf 66528037642281) (lf 113258019799094) (lf 10201784454)) (node (lf 15973351590) (lf 13872496543863466033208) (lf 1144046255204171888) (lf 15973351590)) (node (lf 14027399365) (lf 3211591) (lf 14027399365) (lf 14027399365))) (node (node (lf 1187975) (lf 1024077) (lf 1144026463994478636) (lf 1187975)) (node (lf 14563942553) (lf 16175177933) (lf 139646433427510) (lf 14563942553)) (node (lf 3825655861) (lf 141304291786976) (lf 7969822183543728963604) (lf 3825655861)) (node (lf 5436448837) (lf 3482023) (lf 5436448837) (lf 5436448837))) (node (node (lf 9597722763) (lf 6510338129) (lf 119852807667764) (lf 9597722763)) (node (lf 14899478670) (lf 2089199) (lf 1144026463994839116) (lf 14899478670)) (node (lf 175926021652528) (lf 3244303) (lf 1153022671488221232) (lf 175926021652528)) (node (lf 122609439662223) (lf 3539325) (lf 122609439662223) (lf 122609439662223))) (node (node (lf 5436088337) (lf 129757943210180) (lf 1035947767908483124) (lf 5436088337)) (node (lf 7046766629) (lf 8121131061) (lf 139646433460310) (lf 7046766629)) (node (lf 127007486173379) (lf 3277089) (lf 127007486173379) (lf 127007486173379)) (node (lf 5570600981) (lf 8925921332) (lf 5570600981) (lf 5570600981)))) (node (node (node (lf 1220741) (lf 1818843) (lf 139646903238780) (lf 1220741)) (node (lf 5972893719) (lf 909411) (lf 1080983764853276726) (lf 5972893719)) (node (lf 3288702993) (lf 1711436586065756268) (lf 140749837393976) (lf 3288702993)) (node (lf 6107537483) (lf 3457359) (lf 6107537483) (lf 6107537483))) (node (node (lf 1384581) (lf 52232909938767) (lf 1008926169741606956) (lf 1384581)) (node (lf 155037179535378) (lf 8523751535) (lf 981896874993303628) (lf 155037179535378)) (node (lf 12416516248) (lf 3416479) (lf 1153018271696814102) (lf 12416516248)) (node (lf 114912724033677) (lf 3539315) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 9887797105876965343236) (lf 53332689952801) (lf 112155958018100) (lf 9887797105876965343236)) (node (lf 1319065) (lf 13577312605488510795824) (lf 8412697195586731589710) (lf 1319065)) (node (lf 1597507) (lf 3162391) (lf 1153035865627951152) (lf 1597507)) (node (lf 62128917192783) (lf 3441023) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 14026940559) (lf 129757741613220) (lf 123153356161076) (lf 14026940559)) (node (lf 11879653543) (lf 7852564533) (lf 1080983765658763354) (lf 11879653543)) (node (lf 5973286983) (lf 3375413) (lf 5973286983) (lf 5973286983)) (node (lf 52232775720983) (lf 9060679732) (lf 52232775720983) (lf 52232775720983)))) (node (node (node (lf 188423) (lf 794715) (lf 139646432870444) (lf 188423)) (node (lf 5972959257) (lf 1941613) (lf 1026943867054456886) (lf 5972959257)) (node (lf 31339638464533) (lf 14093884496544902398014) (lf 7231952416195958210572) (lf 31339638464533)) (node (lf 13758980235) (lf 3318163) (lf 13758980235) (lf 13758980235))) (node (node (lf 1646737) (lf 12913153249393756520526) (lf 1144034160575987756) (lf 1646737)) (node (lf 1319053) (lf 8523735119) (lf 112158239801420) (lf 1319053)) (node (lf 12416516248) (lf 3227913) (lf 1153018272367902752) (lf 12416516248)) (node (lf 52232238784583) (lf 3449251) (lf 52232238784583) (lf 52232238784583))) (node (node (lf 9961593089371192508422) (lf 123710025179345) (lf 113255469662260) (lf 9961593089371192508422)) (node (lf 29140078338083) (lf 141303419314353) (lf 1080977168588996686) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 3293463) (lf 140749836894264) (lf 97926681079912863791333380)) (node (lf 8265082710607389065360) (lf 8925921324) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 1812111379) (lf 130857454854310) (lf 131949717749812) (lf 1812111379)) (node (lf 12416524453) (lf 8121147479) (lf 8486529217773582450784) (lf 12416524453)) (node (lf 7047028805) (lf 3424567) (lf 7047028805) (lf 7047028805)) (node (lf 6510288983) (lf 125353251864630) (lf 6510288983) (lf 6510288983))))))
set_option maxRecDepth 524288 in
private def p10469 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa64240812f09590a66099858685070b2c14141bb85320a6c0dd416182ba058223ac27104ea061c0ad82b102c10c3e23a813509f50bfe17f8201061d16362c68483025e12ba2c7c3b90655163609a813308a903ee07d81dc87670c540f483b28b0f04d422943b9848a161a121c241033d04061218065019d038e13b810101c5074e16881d285d3050c17443858482085a166c2fb05d60e1c1c282cd0ad60ee418b4589860216322bec2b702320aca1d5c3ab05a90dc61b8857c89b706142c443a985420ea219dc08106750ba615b82e888b701ac22d402382fe008a1dec09709b5085603383bc8347068c10a415f8122057a047c187011d1636099830c81af036406b8046800f058c003805881fb03f4071405f83260832001c1690006017a2c5c2d103a1162607980a1067d148e03b81de875304641c783a905ad05ee0bd8159037e148a127c2ad04e1015e024806700ad08fe1278213047d16160c580468b07097406a445b809a116a1b7c0b706de035201fc2d3007d1606024801c8aff06dc0ef4571832208222b7c04b00ad0cee049833b011515b6024806700bd149e15682e08a4707ec0b4405180a20a7207ac0f501c5116e0e0805e8047056413c802287a30bac18b42b3860e050c09782b30af9091e12383d1045a116a123c22707a10856123821489b707e404544d18126020419d805c839f061c0e7808e8763013400e407d812201f402e420f8326083a15dc3b10575131e0c5820e88a304cc22844c58126022a23ec18f02c50fde0c78079036e0792137c07903bd086615b82fb0af9047e0548026814b029401340a38a46047c29340878146021a080c277020209ba0cec19d04310ba6183857c85cf038417442e585ce0a64172421d871e0ea41c6419f843a06a40cf43d3859a0c5a1e1c1430af907b61bc839b0746048c0f6830e87570c341cd83aa871b0a8c2c142e985d204821a9c38d06a50c9e19383348783029c1dfc0f902790c9e1ab805c858f0b1c19341e380f2078a0dac2a105ea0c5a039c1b503720a72027c073009d0ef6024805f069a0c8c02b42c983420b22090c12f0241013e027805887730a542be414181020172055c0ab02810ede026805e87630e6c1eb42c985920a721d7c37902450eb607780b6874f038417b826c874b0384090439382660c3a1bec1a105390ba61be82e8871f0aac18b437181d20c5a105c2cb04f9023e0ad808e811b0e3c1b8808c82d702c41074103820604da0afc01f07ed0216189820a801f003c042408d8026057a02bc00d00ad022e00f808c80bb007c045401d803a017202fc01d00bd039e01080e68047008c0b54169804605a218fc313063d0cf61e9833c800b0e9c0024349874e0d221a8c3a706a10e461d3839286e70ee41b9435b87720d6a1aac3b906a90e2e1dc839086fb0e2c1be439f875e0eb21cdc3bf07790de61df837887070e0c1d2439587060e6a1c6c38307290dd61cf837486e30f0c1c6436387860d8a1a1c3c106e10ba61db82e8867b0ec4174402d868600b219ac33d0059001619a800486830c442b7432186260c82136c26704d90b8e15782e2864b0b3c19240b9805202e211ac2d1068105c615f857e811f00ac0b84027804e023a02cc01500b1021e00b808681c7006407141638036058a0b0c01b02c104ee188813a834b0c4418a831309f9018e031823504661352031c4dd047a13a202ac1a500c60152233c0b1026d0b8e16181db05c5118e17882a5062f0c4418b43a186fe0f2a1cbc3af072d0c0e1888303062d0dee09083a1075e0dea160c12f025109fe160827e87930ebc1d0433f87720cfc016439987320d5e1e0835687670f241d982e88677035419d835a88b708bc26243f780fa02321e8c3d1043e089426643d189ea08ac263437f877e0dfa1dac2f707470efc1da82e886970da41a2c3c106950cee1dc836c85530cec15484e2867708e411e84da866f0894268432387860d1218dc077008d0ace2b6814e855308ec26a429f859e0c8a13dc3af074508de11b848304920c6a134c26904f508de11b845b045e120211bc2a9053e0c4c157847d056e16040748236855315ec2388481056608dc1e8833b066e0a84154847d08b60f1e162857485670acc15f829d0346118a19bc48106260f142b840b7816e00b218dc4810636089c238431d858a043a18dc31b0352086218dc3f507ee067e0cf821c859b0cdc1e341d380ca074a11bc23706360c14233420b860e0c7a103c2070086082a11bc2370b0a120c1188326846f119c2c2848304620a6c1668463046e0c722c3c2cf064d16161fb83f50b0e16140d084710476118a2c3c467046208e418ec21d08e106860d281a100110c0e07482bb86260c0c15d831c8b0b069c0d483f707ea002207dc0fb01ea09c20cfc1a70011066e0cf819b0011160e08c82d48b0315c4240457f860a08f418d43a9878e0f241d4457d86260c722bdc227090115e608c82d68683019408840e981d20f4213dc16704f50c6e189831a81d30f4c1e240b9859603a205bc3a70681000605c8001016d15de01480f9008d15d60ce829c83c306240e481e283bb00a4074403f83ba00fc0f0457386b60ee41a7457185e60c5a1c4c19d04350ce619c838882770bd41558316827304ec02081388adf0bac15483168adb0e142b5c3d307a100ee01d80410239) (ReplayFast.packedGroup 6 0x7761b180b4839709ac2ae40f781ee07720e0c2cf022106be0d784c8836315b41db851a815b14ec28e80ad0aa506860148046833f096c2ab419b8a9e14fc0a48550814f029c01341818382116c1a980f0814314940e085548017009400540978102060410180968137026c04f80a10a5104a603c818f0afd03461838128819f1114067844501a208bc120842c81a311141168440819f089c21c40a5819e02940684173846608e427a4097812e08141cc801880b306240e5852280a3014402c416985620a720a8c1430479053604080b28017002c18d40d78016035a0a5c00b0611051e00582a6827f002c1a5413d8016067a098c00b0591048e00581a0822f002c0cd4107801615da004c00b0011011e0058046812b025402e40f182e605a2070c2ef01c102b60d88032811702a4263403980d20b7a001c3510722000a01bc0ad0ae100d603282d1022500ce036856e805b00b42a181470a8100b60a6814a803700441d64019812e022a00bc2f70749005615b838c8017005c0058107007200541f7813b079a08bc1e483fb040e0b84200828b0596100c297822707f9005e00a8133002d002e1218039002a041c175838f079e0ce41e5839b06fe0aac17d800b0066006409981430b1209dc1e3830302a2061404f80f1022e0a440958383003e00b200cc01900360ffc20182ad04e60a141dd830c806700dc01a813f04860054083831900660b4c08c832b023a0eec2a741078072005417582430032006c09182d5042a0f8c14282730562041a091c24300720054175801900360f9c091813107c609cc142829307ca0aec1ef413180720a941338243002a0bac17d831307be04cc1ee81ed062d048e1f38039055e041e11783e0802b090c01c82f307d20e3c1e7833907960de41898035006e101409f8307028609b414b83f50786048c0a783a3022a07bc00a80190036151c28f81070a9900e60988017806e00d409e8017003600e410643c7828604cc0a743b584ce0ed21e1c3bb07ea04bc20243bb826604d41f74243806e00d409f8017003600e41dd8131041b083412143bb87760a7c1c98329045a07a2098c40707f204c420743bb8812079c209429b8052009414d811282c7061c0b1416982b205a21d9c57300f90b7e16f83b0867701b419d43af840608121d3c06907610dee0338580826f01bc06a40438086011409b410f821e0cba18dc193063507a60f4830e84330aac1e8421585420bac10c83d083870c1c0a182c0836706cc0e18214861300ac2c2428781ca0a1a134c30904d10cb61508316861f1034205837b0a060cb4199830f054e13cc11484ca86f7128423b812f0272157c206840b0942050c282830f09e6140c114829f09960a9c1994269857a09a2198c2d3066109ae2a9826b0a890aee0a182bb0b110b56152828b08c6086615b82fb079a0f2c1e2839f073615ac16a830d028e0862188c14307650bfe0a1808481d303a423142ed855e0d02166c13505de0c32100c3070785052e0a5855e83cf0df409c8133059a14540f381330a2a0c44176846b05fe0f2c1c7843483cf0c44176820103ce0dea166c37d027212141d382ed0266145c28a82cc874f079c277437d821e0cb2002c00506ce02ca153c2af03360d02103c2a7040d08f6182823c85c30a9c1d341ab855e0b82029c0530355077e0c981de86ef07c42994325848a0c920b1c15b02c50d2e161837c8643061419f4203840607a211ec2bf047a0c8202fc26100be098a19ec3af079506560ca81de862b146418a430f8492067a143c05b0225081e14383a683ab133426e81d50a0107a619e832d02720d2c10384e9067a04e4196834b0a2e145410381e9061e050c248430f869604e4196855e83d30d2c0f482ed094a0c3c1bb847a87670afc136433d8766085c19e43b384920cf21bbc2ff07950cf60f48246859b0cf41bd837703e6048a0f4c3b302720d2c0f4832d040e0bb41dd814305990eee09c834b03d20cb41038490876704e41a581e9065a13ac103c201040e158a1b8c2a30af10b3617d846509d204d4166814f022a0dc421982e304da0afc269437189ce13a421982b704d90c561d983d484db0aac1b841ed83da0f2a0f4c3bb04da13d40f4831508f204d4176820709d2080425181390a260dea136c3bb04da089c21b426d87760bb41c783cb07360d2c136822709c10eee124819c8727043c199437b84ee0eec19ec30106790d2e09a845084ef0c041c9410f8b1e09dc08782af078d0d06162829c821f043c2c78341065208bc267434184ee163c162852f021e163c19482f3061e0f2c1cd858d04da08bc261430f871e0d0421742778b1e0ca408782f304ee13ec21f838f07960e6c187826d09c9054e037836e81e7053c0a9818301e601bc04e836e866f04bc09142ff860207b216fc34b01a909de113810e801f01fc007427185120bf4186426d85da0bfa070c2a301c20a2c1bd826c848309040ce41ed85da07b2121c52d0901057608c8152821f163c1948417083214441768243034a13f40f48485021e0b6c16f844b0ac212c407e82710ae9043e28884fd034a0b141768419082e0444087806109620c04004848503d20b1422580f5066e0a740ae82770aeb142c13382e68ac30c04258452f855e15d219bc2af066d06ae0ae81aa8a5b07cc0fa8560890314b40f8852e8533)) (q (ReplayFast.packedGroup 6 0x2c402182088027000c29f83a7069a004c29b808106c6013405940198006029c0cd40138026000c1e0819a8027016c086400b81260502001c00b0ab6031c08680290002035c00180570a6e002c2ad853b018e149400f80190ab207e42aa8189031a061c2ab855d0aa601ac00983b1069e136c2a780b902210066005855b018e070429d8525009a015c29b808100be064c0c585570aaa05bc22d824b069a08440ee400380ae14dc005855b0a760204001855900320d741a880c70a4a0dec01b851c8007002c2ad80c7000202bc028800300f600f2001c00b0ab6031c0288001000600ac06b40038016156c063855700d6015c29b852500be155407c802102ea000c024400b80ae14dc000801d0ab202bc29d80410a4a009403a800b0296011c2ab8555032207ec2a9817b07160e740114041803a156402b8537000201040fd85550056062c06b404180b600742ac804100a3064c0c8818b01f1010600080d700ae14dc29d8081003a156402f802b0aaa0714028835d008205ac2a7405186a20e442b6845b01e214742ab80070aa5007629d80570a6e07dc118808100320d641b18037003a1472022c1f704a6025a01ec1a1021900de05d8050803b023c01b4001803a14ec01e853f00ae14dc040804106b20d8c00080c70a4a01340a640018a7600f429f801d00ae14dc040804106b20d8c2ad82130001010602b8537012a154201ec01d01a604b40cd40378a76012c03c4023847e00862aa80a1037e031c2ad401d81d6010401e80450a9e041c07f810500ba14fc00e8067004601a404381ed0aae01bc2a280110a96008402f819f06de027c04c85590a5600dc0e581bb04ea0a0427f40878aae01bc082806701fe1514008803d008a0104083854b004203ac02f819f06de027c04c85590a5600dc2a981cb04ea06ba034c54f020a007403380ff0a8a004401e80450082041c2a5802100ba14fc011855700de03ac034805f06de09740b5855880d3017c049809f010d008e2a78105003a011402f802304de06ac0f140238a9e03fc082801d000e072c2a9806700ba14fc2ae803d008a0104083854b00be06f403481e5035a022c2aa8159011a008a045c54f020a007400380ff008a00f402f805d0a7e01a40f281b904e6072c0f0855b04a2067427882130a7501a60de80ff020a154c0338545002200f40228041020e152c010855d01d6017c1718069009e14ec29283b7069e0e2c19f80230126027c2aa80878a6e022c2ac400780be04a41fb82c3000d019e2ae805f030605fc0bc85570aa6155409483f702b6074200ec54f0aa2017429f851d00da03fc2a28011007a011402081070a96037401081050aba03ac02f801d0a6e024c09380e706860dd419a835f030a05fc03e85590aa6012601b852a803b017429f851d010e03ac01e80450082041c08280ff0a8a152c06e801100ba14fc2a8801d0a4a14ec064855b00da157402f804906da0d1c06a803304aa095c0d685590aae01940ef404980420cfc0c2811f0ab10076036854b00421574024801d069e0dcc07381270a6e047c2ac809f0641017604780570a6e00f40228041020e152c29d80bd017e14ac28e80910096019c2ad8213016a0d942a8835b00b9019e02b8537018e14942a880670431023e02b8537010214ea03cc53b0ab6084c05a40578186149403c852b018a156c29d804d00fe017c06c80bf0a3a019c0d982130aae02d41b38351069207cc0d880570ab206f40d681de80f314ec06180c50a4a156c05d851d0426019c000836706a20ec202fc05f01b614fc03c8537010f0264043852a80bf14ec03c8537011e156406d80cd04be02a402f40cd81b614fc03c85370aae098c037813706d20d1406483b10a49023e06d853f049a01e429b81fd04c203240f7406980da01a428e804f0a4901e606d853f011e033412f81610ab201e42a940cd819a09920b0c08f04be07c42ac408f84c2023c13140cd8a7614fc126855700de134404485510406049c05883bf0a95023e12f8089019901e60c780790a3a06dc047855503f2076c117822502c2086c27140798a76027c12c806d01aa07c42a9836906ae012c03c853701020ef42aa808f8392023a03cc09f01aa0da41a280c9003a1492028c1f30a55001e03c81b7031e0144156800680bb0204093805c8433049c1d9801c841f0a4c13f80f5049d076e0ed84c0840b04bc17a82b3029e0a541e9838683b7121c10281db0986036c183814308ae0bd4214826d057e04042594205898208b425c41db897e0c9410284b70982083c19481da841f1304214821907960e6c22b813505d612f41998271048a0b1c25d41db844612e209dc2f5067a04ea0e8c1db05c90606054808b041e0742071c2ad01c503e62ab85550a4a154c0c0853a817303e405c423d84ba025a106c20d089e04cc238421782ce0e5c13d81c7050e09a2106c13504190856175848305ea1442106c471025e12620a3c2ed0536051a0d4c341034f06a40d3829b0011076e0ed82c30a4e11f2092c2db065d0256092809483eb07d429a415f8556057a0d5c2c50355057e15280ce8007057c001835c840f020426242058492085a101c5510a6e04942a7419b805a066a09bc25b026d05be168811080e300ac0b7800880d701ac0388524813b026404e853083df14ec01c852483db15742a582790aa9) (ReplayFast.packedGroup 5 0xaa2016c143028e08cc0428009025e1174110804908e5006e277849308d204bc2498143001202141008231057e029403284d48013050c1eb83db06fe0ce4068814f01ca045418e400783b2075c25a400589d201340d181728007144400384fb000a000a003c385061e08b4288400586fa144402c824d082a104410a8007071e036c1e583cf095e04e42c683790672048419b819b005a14f40aa801701be020c03f809d0a1200e405180610212002400d8157009e0014025852080b301641dc810f00b20ee422382a107d60fb406d824d0062011c20f843105ea04bc0da82b9079a0f2c1cf837907360cdc041844902720c0413b82cd005a150404d828f051a054c16b4059870a089c0a3822f0855015e1dc81e88053089c01440518302032a026c0630a0d01260d3821a808f011c2128427045e108411382410845011e1168426808b099c18582f705cd005602082b70afa0ba40a183f107e60f641ed8015073e0ce40ae825b06e1010e038827c805f0bf4017403d807a07d42b4402f851200ba00ac119056e0f641ed839f06720dc407980148017002c1954041894e08b40208495044e129a020c385093d00f60f98376806f0c1c188403382860812018c0db0201006e00d8168803f024c040801f00de0c9a017c2b5075500ae15e8216805312740f384fa8027004c06b4025802604fa011c013027900860098130803b004c091401b8026045a004c01300110066113820c8027004c012802f005200c408e810c802700a401282c50225003e179838e801b04cc097800680170c641c94007846e15ec238400384460c3a000c53b00261494005855700ee000c29f80070a3a01b40068001064600842ac80190a6e024c00f805f010200cc0d680590aaa05dc0fc83bd06760d7412a80b70ab607340ca855d003603b42a280f50a95002e0038001064600842ac80190a6e004c29280030a7e017c29d80ad047a01140fc855b039e1552003c0130a4a001c0108559003214dc0fb855b03f215540e7801c800f002c1b0839500421564001853f003214dc049805f0a7608f42ab80070aa605f412c83ae8017006429b8003001614fa000c0190a6e000c29f83590002002e103853a80030d642a880190a6e002c093854b00020dac0108559000614fc04980130a4a017c0fc85550216003c2ab806f0b05003e03980588017000c29f80190a6e002c29d40018002000c0cd4001800614fc28e806d06d6006429b80930002035429d804b0156053400783648043000c29f80010aa20524233854e803b07c42a94013802614ea007c0030a7e14ac04c805f06aa0d6c0078207001607fc09785590a9e))) (q (q (ReplayFast.packedGroup 4 0xd407282c108fd0036276804909ee08e418580db0062137c23f82bf02a20664097814307b20f5c1cb837f038604ac07280890196016c0e3816502ce0a0c286400980320a62002c049001a0ee40d28009028e008c00d80050a16112c258848509fa07ac022400d8092051c1234009828e008c162800d063200240188025046a019401a801d05ba0b64092811b0b1603dc021816d02c6015400980c100a200f2004c021001a01240a38023002e0024178802d08c2113c01b841a80130104004846c802f005c020802b00130bfc0978008805708a422c4017802e03a417f4017808e005c114844c802f118c1e58379002e04d4114848a8043089c118802b00420bd40068049028e008c01980cf008200dc26b403380420034024802d828e00b4019831d01ca070c1d0846280670454019402d845e1222015c02d00490086118800d028e008c0af80490056113c20d846d02860bc4181803708de1184010802d846a007416e81d2805708c4006823b04720294032845e801b01240a380290772091a002c147000a1234006822b0945008e16280e3041e0ab407d81a9068200940298112801b051c2468453060a0c4c16283850062126c24782a903d6065c0b883d907ae00ac1da84a9041e0102002c319028600b40068009010a08c400280230062) (ReplayFast.packedGroup 3 0x400b81030012006c07e8549001a003c0a2845509620e0409d802706b601f429c400f8012003c256845301c2004c00a400f856e004400481190002005c081853d001e0bcc10e83a9079e060c077833902aa007c0138538803704640008017020600242af40138afa046400082a3056e03f400484ad05de0bec1d5802f050a12a423a820a80130124004400d85a6004a002c0050019006616981d480170b4c005401785a600ea006c00d045a07a41dc8385001a089c00682f309f2125c21d800d006e00c426c400d89560034287801380160a7a006c00d09da012427b823906320c2c1978143063e159c1eb824b06fe)) (q (ReplayFast.packedGroup 2 0x2400082f90886011c1c282e9060e050c18a843c801b000c00680010895001e006824d0662000c000844b008e050c10f843d0712068c003400980021072001c00300120124014400985e60cb41e2856b05d2011c0058000800f00fc2b280070031000e11680568003006c00680010286079c00140018232) (ReplayFast.packedGroup 0 0xa002c0068003000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10469 : (runProg 5 (evenMask 217) (s10469,get4 s10469 0) p10469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h42 h46 h64 h78 h79 h87 h93 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u93 (R u79 (R u78 Z628 78) 79) 93)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u95 := (R u93 (R u87 (R u79 Z1593 79) 87) 93)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u85 := (R u117 (R u93 (R u87 Z1064 87) 93) 117)
  have u94 := (R (R (R u93 (R (R Z1497 u77 77) u85 85) 93) u95 95) u125 125)
  have u89 := (R (R (R u93 (R (R Z1499 u77 77) u85 85) 93) u95 95) u125 125)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u94 (R u93 (R u78 Z1532 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1534 78) 93) 94)
  have u126 := (R u94 (R u93 (R u78 Z1536 78) 93) 94)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u93 (R u89 Z1274 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
  have good : Claims4 f s10469 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u42 Z2245 42),(R Z4350 u91 91),(R u1 Z12 1)⟩,⟨(R u1 Z398 1),(R Z2662 u113 113),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u1 Z398 1)⟩,⟨(R u68 Z1012 68),(R u57 Z3003 57),(R Z5848 u126 126),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z3609,(R u4 Z1836 4),(R u4 Z1836 4)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u46 Z2350 46),(R (R Z5090 u86 86) u91 91),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z566 4),(R u53 Z2755 53),(R (R Z5491 u91 91) u124 124),(R u4 Z566 4)⟩,⟨(R (R Z1310 u25 25) u30 30),Z3237,(R Z6838 u64 64),(R (R Z1310 u25 25) u30 30)⟩,⟨(R u117 Z1909 117),Z3780,(R u117 Z1909 117),(R u117 Z1909 117)⟩⟩,⟨⟨(R u68 Z171 68),(R u79 Z2431 79),(R Z5172 u86 86),(R u68 Z171 68)⟩,⟨(R u94 (R u78 Z695 78) 94),(R u117 Z2833 117),(R (R Z5678 u107 107) u126 126),(R u94 (R u78 Z695 78) 94)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z3355,(R Z7443 u64 64),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z1984,Z3866,Z1984,Z1984⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z2503 u110 110),(R Z5365 u90 90),(R u87 (R u79 Z321 79) 87)⟩,⟨Z882,Z2907,(R Z5789 u107 107),Z882⟩,⟨(R Z1760 u106 106),Z3430,Z7707,(R Z1760 u106 106)⟩,⟨Z2080,(R Z4142 u86 86),Z2080,Z2080⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z2290 u106 106) u107 107),(R Z4366 u91 91),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z493,Z2671,(R Z5446 u91 91),Z493⟩,⟨(R u87 Z1165 87),(R u57 Z3013 57),(R Z5861 u124 124),(R u87 Z1165 87)⟩,⟨(R u68 Z1851 68),Z3619,(R u68 Z1851 68),(R u68 Z1851 68)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u46 Z2356 46),(R (R Z5129 u86 86) u107 107),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z581 68),(R u53 Z2761 53),(R (R Z5501 u91 91) u126 126),(R u68 Z581 68)⟩,⟨(R Z1363 u25 25),Z3298,Z7071,(R Z1363 u25 25)⟩,⟨(R u117 Z1917 117),Z3827,(R u117 Z1917 117),(R u117 Z1917 117)⟩⟩,⟨⟨(R u1 Z176 1),(R u79 Z2443 79),(R (R Z5191 u86 86) u124 124),(R u1 Z176 1)⟩,⟨(R u79 Z749 79),(R u117 Z2844 117),Z5687,(R u79 Z749 79)⟩,⟨(R u32 Z1612 32),Z3376,(R Z7521 u64 64),(R u32 Z1612 32)⟩,⟨Z2008,Z3875,Z2008,Z2008⟩⟩,⟨⟨(R u4 Z339 4),(R u57 (R u53 Z2518 53) 57),(R (R (R Z5388 u90 90) u107 107) u126 126),(R u4 Z339 4)⟩,⟨(R (R Z967 u81 81) u91 91),(R u57 (R Z2929 u25 25) 57),(R (R Z5800 u107 107) u126 126),(R (R Z967 u81 81) u91 91)⟩,⟨Z1787,Z3469,(R Z7811 u64 64),Z1787⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z4178 u86 86) u124 124),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z2295,(R Z4725 u124 124),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z548 4),Z2689,(R (R Z5474 u91 91) u107 107),(R u4 Z548 4)⟩,⟨(R (R u87 (R Z1179 u85 85) 87) u95 95),(R u57 (R u53 Z3110 53) 57),(R (R Z5872 u124 124) u126 126),(R (R u87 (R Z1179 u85 85) 87) u95 95)⟩,⟨(R u68 Z1859 68),Z3645,(R u68 Z1859 68),(R u68 Z1859 68)⟩⟩,⟨⟨(R u68 Z162 68),Z2401,(R Z5147 u86 86),(R u68 Z162 68)⟩,⟨(R u68 Z592 68),(R u117 Z2785 117),(R (R Z5508 u91 91) u126 126),(R u68 Z592 68)⟩,⟨Z1398,(R (R Z3315 u96 96) u124 124),(R Z7127 u64 64),Z1398⟩,⟨Z1937,Z3833,Z1937,Z1937⟩⟩,⟨⟨(R u65 Z208 65),(R u46 Z2458 46),(R (R Z5320 u90 90) u91 91),(R u65 Z208 65)⟩,⟨(R (R u79 (R Z757 u77 77) 79) u95 95),(R u117 (R u87 Z2848 87) 117),(R Z5707 u126 126),(R (R u79 (R Z757 u77 77) 79) u95 95)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z3386,(R (R Z7659 u64 64) u95 95),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2026,Z3880,Z2026,Z2026⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z2608 u113 113) u122 122),(R (R Z5394 u90 90) u124 124),(R u4 Z353 4)⟩,⟨(R u4 Z989 4),(R u57 Z2951 57),Z5817,(R u4 Z989 4)⟩,⟨(R Z1813 u107 107),Z3498,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z4289 u90 90),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z2345 u77 77) u110 110) u125 125),(R Z4732 u126 126),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z557 4),(R u117 Z2737 117),(R (R Z5485 u91 91) u124 124),(R u4 Z557 4)⟩,⟨(R u32 Z1197 32),Z3211,(R (R Z6597 u64 64) u95 95),(R u32 Z1197 32)⟩,⟨(R u53 Z1885 53),Z3725,(R u53 Z1885 53),(R u53 Z1885 53)⟩⟩,⟨⟨(R u68 Z167 68),Z2413,(R Z5166 u86 86),(R u68 Z167 68)⟩,⟨(R (R (R Z623 u14 14) u15 15) u29 29),(R u53 Z2809 53),(R Z5673 u107 107),(R (R (R Z623 u14 14) u15 15) u29 29)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z3339,(R Z7247 u64 64),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z1966,Z3854,Z1966,Z1966⟩⟩,⟨⟨(R Z277 u86 86),(R u46 Z2467 46),(R Z5357 u90 90),(R Z277 u86 86)⟩,⟨(R u79 (R u78 Z786 78) 79),Z2898,Z5728,(R u79 (R u78 Z786 78) 79)⟩,⟨(R u1 Z1663 1),Z3424,(R Z7681 u64 64),(R u1 Z1663 1)⟩,⟨Z2044,Z3884,Z2044,Z2044⟩⟩,⟨⟨(R u68 Z373 68),Z2623,(R (R Z5401 u90 90) u126 126),(R u68 Z373 68)⟩,⟨(R u68 Z1004 68),(R u57 (R u42 Z2956 42) 57),Z5834,(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z3566,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2198,(R (R Z4306 u90 90) u126 126),Z2198,Z2198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u42 Z2254 42),(R Z4354 u91 91),(R u1 Z14 1)⟩,⟨Z440,(R (R Z2665 u113 113) u123 123),(R (R Z5416 u90 90) u124 124),Z440⟩,⟨(R u68 Z1013 68),(R u57 Z3010 57),(R (R Z5850 u124 124) u126 126),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z3613,(R u4 Z1837 4),(R u4 Z1837 4)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u46 Z2351 46),(R (R Z5094 u86 86) u91 91),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z574 68),(R u53 Z2757 53),(R (R Z5492 u91 91) u126 126),(R u68 Z574 68)⟩,⟨(R (R Z1311 u25 25) u30 30),(R (R (R Z3259 u95 95) u123 123) u125 125),(R Z6900 u64 64),(R (R Z1311 u25 25) u30 30)⟩,⟨(R u117 Z1911 117),Z3789,(R u117 Z1911 117),(R u117 Z1911 117)⟩⟩,⟨⟨(R u68 Z172 68),(R u79 Z2436 79),(R (R Z5176 u86 86) u126 126),(R u68 Z172 68)⟩,⟨(R u79 Z736 79),(R u117 Z2835 117),(R Z5679 u107 107),(R u79 Z736 79)⟩,⟨(R u32 Z1560 32),Z3359,(R (R Z7460 u64 64) u95 95),(R u32 Z1560 32)⟩,⟨Z1986,Z3868,Z1986,Z1986⟩⟩,⟨⟨(R u79 Z322 79),(R Z2504 u110 110),(R (R Z5370 u90 90) u124 124),(R u79 Z322 79)⟩,⟨(R (R (R Z911 u81 81) u86 86) u90 90),Z2909,(R (R Z5794 u107 107) u126 126),(R (R (R Z911 u81 81) u86 86) u90 90)⟩,⟨Z1761,Z3443,(R Z7726 u64 64),Z1761⟩,⟨Z2081,(R Z4166 u86 86),Z2081,Z2081⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z2291 u106 106) u107 107) u124 124),(R Z4662 u124 124),Z35⟩,⟨(R Z514 u15 15),Z2677,(R (R Z5451 u91 91) u124 124),(R Z514 u15 15)⟩,⟨(R u87 Z1174 87),(R u57 Z3015 57),(R Z5862 u126 126),(R u87 Z1174 87)⟩,⟨(R u68 Z1853 68),Z3620,(R u68 Z1853 68),(R u68 Z1853 68)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u46 (R u42 Z2359 42) 46),(R Z5130 u86 86),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z586 68),(R u53 Z2762 53),(R (R Z5504 u91 91) u126 126),(R u68 Z586 68)⟩,⟨(R Z1364 u25 25),(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z7117 u64 64),(R Z1364 u25 25)⟩,⟨Z1919,Z3828,Z1919,Z1919⟩⟩,⟨⟨(R u1 Z180 1),(R Z2448 u107 107),(R (R Z5192 u86 86) u126 126),(R u1 Z180 1)⟩,⟨(R (R u79 (R Z752 u77 77) 79) u95 95),(R u117 (R u87 Z2845 87) 117),(R Z5690 u124 124),(R (R u79 (R Z752 u77 77) 79) u95 95)⟩,⟨(R u32 Z1614 32),Z3382,(R Z7577 u64 64),(R u32 Z1614 32)⟩,⟨Z2010,Z3876,Z2010,Z2010⟩⟩,⟨⟨(R u4 Z341 4),Z2576,(R (R Z5389 u90 90) u107 107),(R u4 Z341 4)⟩,⟨Z970,(R u57 Z2947 57),(R Z5801 u107 107),Z970⟩,⟨Z1788,Z3470,Z1788,Z1788⟩,⟨(R u57 Z2095 57),(R Z4185 u86 86),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u46 Z2299 46),(R Z4726 u124 124),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z551 4),Z2693,(R (R (R Z5479 u91 91) u107 107) u126 126),(R u4 Z551 4)⟩,⟨(R (R u87 (R Z1181 u85 85) 87) u95 95),(R u57 (R u53 Z3116 53) 57),Z6513,(R (R u87 (R Z1181 u85 85) 87) u95 95)⟩,⟨(R u68 Z1862 68),Z3647,(R u68 Z1862 68),(R u68 Z1862 68)⟩⟩,⟨⟨(R u68 Z164 68),Z2407,(R (R Z5158 u86 86) u107 107),(R u68 Z164 68)⟩,⟨(R (R (R Z620 u14 14) u15 15) u29 29),Z2806,(R Z5654 u107 107),(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨(R u32 Z1401 32),(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z7151 u64 64),(R u32 Z1401 32)⟩,⟨(R u46 Z1939 46),Z3835,(R u46 Z1939 46),(R u46 Z1939 46)⟩⟩,⟨⟨(R u65 Z214 65),Z2459,(R (R (R Z5325 u90 90) u91 91) u126 126),(R u65 Z214 65)⟩,⟨Z758,Z2859,(R Z5718 u107 107),Z758⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3390,(R Z7666 u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2027,Z3881,Z2027,Z2027⟩⟩,⟨⟨(R u68 Z361 68),(R Z2609 u113 113),(R (R Z5395 u90 90) u126 126),(R u68 Z361 68)⟩,⟨(R u4 Z990 4),(R u57 (R u42 Z2952 42) 57),(R Z5820 u124 124),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z3501,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z4291 u90 90),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R (R Z2346 u77 77) u105 105) u110 110) u125 125),(R (R Z5080 u86 86) u90 90),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z561 4),(R u117 Z2744 117),(R (R Z5486 u91 91) u126 126),(R u4 Z561 4)⟩,⟨(R u87 Z1215 87),(R Z3232 u64 64),(R Z6767 u77 77),(R u87 Z1215 87)⟩,⟨(R u117 Z1903 117),Z3732,(R u117 Z1903 117),(R u117 Z1903 117)⟩⟩,⟨⟨(R u68 Z168 68),Z2415,(R Z5168 u86 86),(R u68 Z168 68)⟩,⟨(R u78 Z689 78),(R u53 Z2817 53),(R Z5675 u107 107),(R u78 Z689 78)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z3341,(R (R Z7342 u64 64) u77 77),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R Z1971 u110 110),Z3858,(R Z1971 u110 110),(R Z1971 u110 110)⟩⟩,⟨⟨Z281,(R u46 Z2469 46),(R (R Z5360 u90 90) u124 124),Z281⟩,⟨(R u79 (R u78 Z788 78) 79),Z2900,(R Z5730 u126 126),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u65 Z1689 65),Z3425,(R Z7686 u64 64),(R u65 Z1689 65)⟩,⟨Z2059,Z3886,Z2059,Z2059⟩⟩,⟨⟨(R u68 Z378 68),Z2639,(R Z5402 u90 90),(R u68 Z378 68)⟩,⟨(R u68 Z1006 68),(R u57 Z3000 57),(R Z5836 u124 124),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z3568,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2207,(R Z4322 u91 91),Z2207,Z2207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2267,(R (R Z4358 u91 91) u124 124),(R u1 Z18 1)⟩,⟨(R Z461 u14 14),Z2666,(R (R Z5417 u90 90) u126 126),(R Z461 u14 14)⟩,⟨(R u68 Z1016 68),(R u57 Z3011 57),(R Z5851 u124 124),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),Z3614,(R u4 Z1838 4),(R u4 Z1838 4)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u46 (R u42 Z2353 42) 46),(R (R Z5095 u86 86) u91 91),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z577 68),(R u53 Z2758 53),(R Z5493 u91 91),(R u68 Z577 68)⟩,⟨Z1347,(R (R Z3261 u95 95) u125 125),(R Z6981 u64 64),Z1347⟩,⟨(R u117 Z1913 117),Z3800,(R u117 Z1913 117),(R u117 Z1913 117)⟩⟩,⟨⟨(R u68 Z173 68),(R u79 Z2437 79),(R (R Z5181 u86 86) u126 126),(R u68 Z173 68)⟩,⟨(R u79 Z738 79),(R u117 (R u87 Z2836 87) 117),Z5680,(R u79 Z738 79)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u29 29),Z3373,(R Z7511 u64 64),(R (R (R Z1579 u15 15) u23 23) u29 29)⟩,⟨Z1995,Z3873,Z1995,Z1995⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z2506 u110 110),(R (R Z5383 u90 90) u107 107),(R u87 (R u79 Z327 79) 87)⟩,⟨Z917,Z2910,(R Z5795 u107 107),Z917⟩,⟨Z1765,Z3445,(R (R Z7786 u64 64) u95 95),Z1765⟩,⟨Z2082,(R Z4170 u86 86),Z2082,Z2082⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z4664 u124 124),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z515 u15 15),Z2683,(R (R Z5452 u91 91) u126 126),(R Z515 u15 15)⟩,⟨(R (R u87 (R Z1176 u85 85) 87) u95 95),(R Z3074 u64 64),(R Z5864 u126 126),(R (R u87 (R Z1176 u85 85) 87) u95 95)⟩,⟨(R u68 Z1854 68),Z3633,(R u68 Z1854 68),(R u68 Z1854 68)⟩⟩,⟨⟨(R u4 Z158 4),(R u46 (R u42 Z2360 42) 46),(R Z5132 u86 86),(R u4 Z158 4)⟩,⟨(R u68 Z587 68),(R u117 Z2780 117),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u68 Z587 68)⟩,⟨Z1394,(R (R (R Z3313 u96 96) u124 124) u126 126),Z7120,Z1394⟩,⟨Z1924,Z3829,Z1924,Z1924⟩⟩,⟨⟨(R u1 Z186 1),Z2454,(R (R Z5315 u90 90) u91 91),(R u1 Z186 1)⟩,⟨(R (R u79 (R Z754 u77 77) 79) u95 95),(R u117 Z2846 117),(R Z5691 u126 126),(R (R u79 (R Z754 u77 77) 79) u95 95)⟩,⟨(R u32 Z1623 32),Z3384,Z7635,(R u32 Z1623 32)⟩,⟨Z2012,Z3877,Z2012,Z2012⟩⟩,⟨⟨(R u4 Z345 4),Z2582,(R Z5391 u90 90),(R u4 Z345 4)⟩,⟨(R u4 Z980 4),(R u57 (R u42 Z2949 42) 57),(R (R Z5812 u107 107) u126 126),(R u4 Z980 4)⟩,⟨Z1797,Z3471,Z1797,Z1797⟩,⟨(R u42 Z2140 42),(R Z4187 u86 86),(R u42 Z2140 42),(R u42 Z2140 42)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z4727 u124 124),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z554 4),(R u53 Z2721 53),(R Z5482 u91 91),(R u4 Z554 4)⟩,⟨Z1182,(R u57 (R u53 Z3122 53) 57),(R Z6529 u64 64),Z1182⟩,⟨(R u68 Z1863 68),Z3651,(R u68 Z1863 68),(R u68 Z1863 68)⟩⟩,⟨⟨(R u68 Z165 68),Z2409,(R (R Z5164 u86 86) u107 107),(R u68 Z165 68)⟩,⟨(R (R Z621 u14 14) u15 15),(R u53 Z2807 53),(R Z5661 u126 126),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1407 32),Z3323,(R Z7166 u64 64),(R u32 Z1407 32)⟩,⟨Z1954,Z3837,Z1954,Z1954⟩⟩,⟨⟨(R (R Z225 u77 77) u85 85),Z2461,(R (R Z5326 u90 90) u91 91),(R (R Z225 u77 77) u85 85)⟩,⟨(R (R Z780 u14 14) u15 15),(R Z2881 u64 64),(R (R Z5723 u107 107) u126 126),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z3415,(R Z7672 u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2033,Z3882,Z2033,Z2033⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z2610 u113 113) u122 122),(R Z5396 u90 90),(R u68 Z365 68)⟩,⟨(R u68 Z999 68),(R u57 Z2953 57),(R Z5821 u126 126),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z3505,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z4302 u90 90) u124 124),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z2347 u77 77) u105 105) u125 125),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z563 4),(R (R u117 (R (R Z2752 u85 85) u113 113) 117) u125 125),(R Z5487 u91 91),(R u4 Z563 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z3233 u64 64),(R Z6828 u64 64),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u117 Z1905 117),Z3753,(R u117 Z1905 117),(R u117 Z1905 117)⟩⟩,⟨⟨(R u68 Z169 68),Z2418,(R (R Z5170 u86 86) u126 126),(R u68 Z169 68)⟩,⟨(R u94 (R u78 Z690 78) 94),(R u53 Z2818 53),(R Z5676 u107 107),(R u94 (R u78 Z690 78) 94)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z3351,(R (R Z7352 u64 64) u77 77),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨Z1977,Z3860,Z1977,Z1977⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z2472,(R (R Z5361 u90 90) u126 126),(R (R Z302 u15 15) u23 23)⟩,⟨(R u1 Z814 1),Z2901,(R Z5736 u126 126),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z3427,(R Z7687 u64 64),(R u65 Z1692 65)⟩,⟨Z2077,(R (R Z4126 u86 86) u90 90),Z2077,Z2077⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z2660 u113 113) u123 123),(R (R Z5412 u90 90) u124 124),(R u1 Z389 1)⟩,⟨(R u68 Z1008 68),(R u57 Z3001 57),(R Z5837 u126 126),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z3570,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2242,(R Z4338 u91 91),Z2242,Z2242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R Z4362 u91 91) u126 126),(R u65 Z30 65)⟩,⟨(R (R (R Z490 u73 73) u90 90) u106 106),Z2668,(R (R Z5445 u91 91) u107 107),(R (R (R Z490 u73 73) u90 90) u106 106)⟩,⟨Z1088,(R u57 Z3012 57),(R Z5852 u126 126),Z1088⟩,⟨(R u68 Z1848 68),Z3615,(R u68 Z1848 68),(R u68 Z1848 68)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u46 (R u42 Z2354 42) 46),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z580 68),(R u53 Z2760 53),(R (R Z5497 u91 91) u126 126),(R u68 Z580 68)⟩,⟨Z1358,(R (R (R Z3263 u95 95) u123 123) u125 125),(R Z6991 u64 64),Z1358⟩,⟨(R u117 Z1914 117),Z3823,(R u117 Z1914 117),(R u117 Z1914 117)⟩⟩,⟨⟨(R u68 Z174 68),(R u79 Z2442 79),(R Z5189 u86 86),(R u68 Z174 68)⟩,⟨(R u79 Z740 79),(R u117 Z2843 117),(R Z5685 u126 126),(R u79 Z740 79)⟩,⟨(R u32 Z1611 32),Z3375,Z7514,(R u32 Z1611 32)⟩,⟨Z2003,Z3874,Z2003,Z2003⟩⟩,⟨⟨(R u4 Z335 4),(R u57 (R u53 Z2512 53) 57),(R (R (R Z5387 u90 90) u107 107) u124 124),(R u4 Z335 4)⟩,⟨(R Z938 u23 23),Z2911,(R Z5798 u107 107),(R Z938 u23 23)⟩,⟨Z1782,Z3446,(R (R Z7795 u64 64) u95 95),Z1782⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z4174 u86 86),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z2294 u106 106) u124 124),(R (R Z4722 u124 124) u126 126),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z543 u73 73) u91 91) u107 107),Z2684,(R (R Z5462 u91 91) u126 126),(R (R (R Z543 u73 73) u91 91) u107 107)⟩,⟨(R (R u87 (R Z1177 u85 85) 87) u95 95),(R Z3075 u64 64),(R Z5871 u126 126),(R (R u87 (R Z1177 u85 85) 87) u95 95)⟩,⟨(R u68 Z1857 68),Z3644,(R u68 Z1857 68),(R u68 Z1857 68)⟩⟩,⟨⟨(R u68 Z160 68),(R u46 (R u42 Z2365 42) 46),(R Z5137 u86 86),(R u68 Z160 68)⟩,⟨(R u68 Z590 68),(R u117 Z2782 117),(R (R Z5507 u91 91) u124 124),(R u68 Z590 68)⟩,⟨(R u32 Z1395 32),(R (R Z3314 u96 96) u126 126),Z7123,(R u32 Z1395 32)⟩,⟨(R u46 Z1935 46),Z3830,(R u46 Z1935 46),(R u46 Z1935 46)⟩⟩,⟨⟨(R u65 Z202 65),(R u46 Z2456 46),(R (R Z5319 u90 90) u91 91),(R u65 Z202 65)⟩,⟨(R (R u79 (R Z755 u77 77) 79) u95 95),(R u117 (R u87 Z2847 87) 117),(R Z5706 u124 124),(R (R u79 (R Z755 u77 77) 79) u95 95)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z3385,(R Z7642 u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2021,Z3879,Z2021,Z2021⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z2607 u113 113) u122 122),(R Z5392 u90 90),(R u4 Z352 4)⟩,⟨(R u4 Z986 4),(R u57 Z2950 57),(R (R Z5816 u107 107) u126 126),(R u4 Z986 4)⟩,⟨Z1803,Z3472,Z1803,Z1803⟩,⟨(R u42 Z2145 42),(R (R Z4254 u90 90) u91 91),(R u42 Z2145 42),(R u42 Z2145 42)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R (R Z2344 u77 77) u105 105) u110 110) u125 125),(R Z4730 u126 126),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z555 4),(R u53 Z2726 53),(R Z5484 u91 91),(R u4 Z555 4)⟩,⟨(R u32 Z1196 32),(R (R Z3180 u30 30) u64 64),(R Z6531 u64 64),(R u32 Z1196 32)⟩,⟨(R u53 Z1879 53),Z3684,(R u53 Z1879 53),(R u53 Z1879 53)⟩⟩,⟨⟨(R u68 Z166 68),Z2412,(R Z5165 u86 86),(R u68 Z166 68)⟩,⟨(R (R (R Z622 u14 14) u15 15) u29 29),(R u53 Z2808 53),(R Z5672 u107 107),(R (R (R Z622 u14 14) u15 15) u29 29)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z3331,(R Z7237 u64 64),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z1963,Z3841,Z1963,Z1963⟩⟩,⟨⟨(R Z250 u14 14),Z2463,(R (R Z5354 u90 90) u107 107),(R Z250 u14 14)⟩,⟨(R u79 (R u78 Z785 78) 79),(R Z2883 u64 64),Z5726,(R u79 (R u78 Z785 78) 79)⟩,⟨Z1659,Z3422,(R Z7677 u64 64),Z1659⟩,⟨Z2038,Z3883,Z2038,Z2038⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z2611 u113 113) u122 122),(R (R Z5400 u90 90) u124 124),(R u68 Z367 68)⟩,⟨(R u68 Z1002 68),(R u57 Z2955 57),(R Z5833 u126 126),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z3563,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2196,(R (R Z4304 u90 90) u124 124),Z2196,Z2196⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u46 (R u42 Z2349 42) 46),(R (R Z5087 u86 86) u90 90),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z564 4),Z2753,(R Z5488 u91 91),(R u4 Z564 4)⟩,⟨Z1302,(R Z3234 u64 64),Z6831,Z1302⟩,⟨(R u117 Z1907 117),Z3756,(R u117 Z1907 117),(R u117 Z1907 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z2423 u15 15),(R Z5171 u86 86),(R u68 Z170 68)⟩,⟨(R u94 (R u78 Z692 78) 94),(R u53 Z2820 53),(R (R Z5677 u107 107) u124 124),(R u94 (R u78 Z692 78) 94)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z3353,(R Z7433 u64 64),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z1982,Z3861,Z1982,Z1982⟩⟩,⟨⟨(R Z303 u15 15),Z2485,(R (R Z5364 u90 90) u107 107),(R Z303 u15 15)⟩,⟨Z869,Z2903,(R Z5748 u126 126),Z869⟩,⟨Z1735,Z3428,(R (R Z7704 u64 64) u95 95),Z1735⟩,⟨Z2078,(R (R Z4130 u86 86) u91 91),Z2078,Z2078⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z2661 u113 113) u123 123),(R (R Z5413 u90 90) u126 126),(R u1 Z392 1)⟩,⟨(R u68 Z1010 68),(R u57 Z3002 57),Z5838,(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z3575,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u42 Z2243 42),(R Z4346 u91 91),(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10469 ok10469)
