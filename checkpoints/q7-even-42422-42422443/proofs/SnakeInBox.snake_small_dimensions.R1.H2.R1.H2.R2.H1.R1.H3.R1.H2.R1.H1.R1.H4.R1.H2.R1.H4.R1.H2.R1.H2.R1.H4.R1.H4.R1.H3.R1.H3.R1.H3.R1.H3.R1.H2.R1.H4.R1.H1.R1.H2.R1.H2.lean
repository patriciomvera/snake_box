import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s36870 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506477) (lf 7231916391796985692180) (lf 155653)) (node (lf 11879653541) (lf 9060434004) (lf 8191327260602071187536) (lf 11879653541)) (node (lf 15638012103) (lf 9298167921729048674362) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 1022408385615937568) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1006739467) (lf 3211609) (lf 8191147084731138834454) (lf 1006739467)) (node (lf 1071961176731369614) (lf 1035953265466703877) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 113813078204559) (lf 1144027563506221134) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056363) (lf 1022425979681292348) (lf 2056363) (lf 2056363))) (node (node (lf 7748434236364146507923) (lf 139647037456389) (lf 936856484968005700) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 927836087278747692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587159) (lf 1035953265466703962) (lf 48934106587159) (lf 48934106587159)) (node (lf 679987) (lf 7010483400919983849484) (lf 679987) (lf 679987))) (node (node (lf 6375530511) (lf 1008908580172857402) (lf 8191201135623248773156) (lf 6375530511)) (node (lf 12819243169) (lf 8265105215404137693238) (lf 12819243169) (lf 12819243169)) (node (lf 69825364451415) (lf 1022435872199081998) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089211) (lf 8191075022739054264334) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3506487) (lf 8560136008302017871892) (lf 1597579)) (node (lf 1400971) (lf 139646433132551) (lf 1400971) (lf 1400971)) (node (lf 13758980235) (lf 963882476215369804) (lf 13758980235) (lf 13758980235)) (node (lf 9076843046387410583718) (lf 1044959918857977888) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5167751181) (lf 3457381) (lf 8560289131788860375062) (lf 5167751181)) (node (lf 11879686289) (lf 1135033558995271782) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 1035945568885194836) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 1022435875822960708) (lf 16175177933) (lf 16175177933))) (node (node (lf 819738705199775878) (lf 1008900880973791237) (lf 6936714450018637217824) (lf 819738705199775878)) (node (lf 11585104751533025091634) (lf 1008900880974168108) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 119311441649815) (lf 9371981940512506298464) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 8191201122429109239820) (lf 1728691) (lf 1728691))) (node (node (lf 2617548835) (lf 112155823800325) (lf 990906278371524646) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 9298185933928534933558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139653010940110) (lf 1022424877485293588) (lf 139653010940110) (lf 139653010940110)) (node (lf 8523604031) (lf 990906276760911886) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 319495) (lf 3293509) (lf 990910675210141716) (lf 319495)) (node (lf 95119232770189) (lf 123151745499141) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1144026463994593356) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 1044959919126413348) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 3359091) (lf 999889287565262884) (lf 1187857)) (node (lf 4094058533) (lf 6863008545114027376684) (lf 4094058533) (lf 4094058533)) (node (lf 123709085556881) (lf 1080989262411497556) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 1022439175700070488) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893333) (lf 1144008871808172039) (lf 7010609512704666730528) (lf 10268893333)) (node (lf 8389107771) (lf 9298194935630231552044) (lf 8389107771) (lf 8389107771)) (node (lf 12691760790363645214744) (lf 1022398488668962828) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986798679) (lf 5903624714399380570126) (lf 7986798679) (lf 7986798679))) (node (node (lf 1026913085091496068) (lf 1080976069681348684) (lf 990896383974686776) (lf 1026913085091496068)) (node (lf 1026932878649892996) (lf 9371864826031473524794) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025212113) (lf 1022420479572934678) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227907) (lf 828747003764080660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1106053) (lf 3490127) (lf 6125039690877872898070) (lf 1106053)) (node (lf 11879669927) (lf 139646433181703) (lf 11879669927) (lf 11879669927)) (node (lf 61029271347279) (lf 1008919572671791182) (lf 61029271347279) (lf 61029271347279)) (node (lf 811083) (lf 124809335144496) (lf 811083) (lf 811083))) (node (node (lf 11879456909) (lf 3539325) (lf 855785094605422648) (lf 11879456909)) (node (lf 31339772698647) (lf 837764094731173932) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586627) (lf 8855446079352376918102) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074449) (lf 693636815382560780) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102264984453258) (lf 1135007170581987382) (lf 8191291205416773091360) (lf 102264984453258)) (node (lf 8523341883) (lf 8412634131997808754742) (lf 8523341883) (lf 8523341883)) (node (lf 15034196172) (lf 1022439170599796748) (lf 15034196172) (lf 15034196172)) (node (lf 16443580633) (lf 792718206342397966) (lf 16443580633) (lf 16443580633))) (node (node (lf 8486322021408760414342) (lf 1026933973664432206) (lf 990899682912272446) (lf 8486322021408760414342)) (node (lf 8486466157489772093574) (lf 963872580879171642) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 843875) (lf 103364428587068) (lf 843875) (lf 843875)) (node (lf 3375389) (lf 8191075026037589147668) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 6936804515414115024916) (lf 286739)) (node (lf 15637815465) (lf 123154362794068) (lf 999920078051590232) (lf 15637815465)) (node (lf 14564335817) (lf 9298185936127558189114) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 1130506871300915232) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624254603) (lf 3359067) (lf 8191183113528157863958) (lf 13624254603)) (node (lf 1369121227708629008) (lf 1080989263820882020) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 131405532684431) (lf 8486529207877977800782) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194661) (lf 124809335242812) (lf 7584194661) (lf 7584194661))) (node (node (lf 5704458261) (lf 837764097616855084) (lf 120959567872070) (lf 5704458261)) (node (lf 1515577) (lf 963864884029325356) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 1080990361923141722) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 7010501415318493364236) (lf 2007267) (lf 2007267))) (node (node (lf 1288081174635479062) (lf 1035930175722176517) (lf 8191237164420267802660) (lf 1288081174635479062)) (node (lf 12416589985) (lf 9298122883533751631926) (lf 12416589985) (lf 12416589985)) (node (lf 8523604059) (lf 1044959917650018318) (lf 8523604059) (lf 8523604059)) (node (lf 14020088513050675347516) (lf 8191093037137563779086) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 7969849205141493235732) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 117656804606038) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1035940071327039564) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498665) (lf 1022420480512458788) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 774698310208405636) (lf 3408231) (lf 846764701211131936) (lf 774698310208405636)) (node (lf 16174686353) (lf 1135039055815114757) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 123151745499220) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906676909) (lf 1044959921273897028) (lf 15906676909) (lf 15906676909))) (node (node (lf 963870385950048390) (lf 1026915279751708679) (lf 6789149504627947126816) (lf 963870385950048390)) (node (lf 105016045559979) (lf 1135001672419590188) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653068439) (lf 8855473108646722584676) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566549) (lf 990896381021896716) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013838499) (lf 112156226453509) (lf 990896383437815856) (lf 12013838499)) (node (lf 55530505183301) (lf 9371981917422762115126) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018385) (lf 120956211978260) (lf 53332690018385) (lf 53332690018385)) (node (lf 1148555360443678942) (lf 5903633724897170210836) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1368199) (lf 3260743) (lf 720660612841209878) (lf 1368199)) (node (lf 103915728511117) (lf 125353251864666) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629957) (lf 9298167931624653324364) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241449) (lf 1022425978204897318) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435957263) (lf 3506547) (lf 120957420388390) (lf 5435957263)) (node (lf 3825508373) (lf 7896026213243641315372) (lf 3825508373) (lf 3825508373)) (node (lf 8855446076609906966728) (lf 1135033558256894036) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718439) (lf 127558584336488) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 918834388467810358) (lf 7231979448788838760480) (lf 10805780629)) (node (lf 499757) (lf 9372080991117006307372) (lf 499757) (lf 499757)) (node (lf 123709622509721) (lf 1022407284762116108) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023655) (lf 990873291411587086) (lf 2023655) (lf 2023655))) (node (node (lf 56628540153895) (lf 1135019264605519879) (lf 7674737348549831868472) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 8486430117691059191866) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025113761) (lf 1022435872735952918) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 936833394821169172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3375445) (lf 7010483406417541988374) (lf 1646727)) (node (lf 16040468647) (lf 1026943869403299936) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 1144027563506171982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 1044959919931719728) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 3441023) (lf 855787293628678204) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 8855274919476792344620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117661905731730) (lf 8855464093750886432854) (lf 117661905731730) (lf 117661905731730)) (node (lf 1085498367919587504) (lf 8191029985643268849676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 4093812749) (lf 1144014369836744758) (lf 1044956070567280672) (lf 4093812749)) (node (lf 17114325179) (lf 9371864823832450269238) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1022399588314824718) (lf 1826911) (lf 1826911)) (node (lf 135256306680024) (lf 882790198889971726) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 3825541159) (lf 1135020364117164037) (lf 990910678028714046) (lf 3825541159)) (node (lf 5436416071) (lf 8855401027962940342330) (lf 5436416071) (lf 5436416071)) (node (lf 1859779) (lf 138001461231678) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 6936714443421567451156) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 8191183112428646236180) (lf 1204357)) (node (lf 3959791659) (lf 126452763508820) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 9371981919621785370682) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798886) (lf 1022425977802244128) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476885643) (lf 3490139) (lf 7674701301061115166742) (lf 11476885643)) (node (lf 11879686313) (lf 1135032459483644004) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 9298194954321929224270) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501029) (lf 1022424880303865918) (lf 8389501029) (lf 8389501029))) (node (node (lf 10000416900) (lf 94563637493765) (lf 999913476821074000) (lf 10000416900)) (node (lf 12416639129) (lf 1035922479140995116) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 1144046255204073562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023651) (lf 6936768482219049484300) (lf 2023651) (lf 2023651))) (node (node (lf 270361) (lf 1135009369000722437) (lf 990910676283883556) (lf 270361)) (node (lf 104465954111648) (lf 1135007169977729078) (lf 104465954111648) (lf 104465954111648)) (node (lf 8523604047) (lf 792714904921833492) (lf 8523604047) (lf 8523604047)) (node (lf 1139548161054703836) (lf 6936804512115580141582) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 565253) (lf 3440955) (lf 990899680093700116) (lf 565253)) (node (lf 59926403915789) (lf 1035945571099918422) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 963882476483821644) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960348811304) (lf 1022424878559035428) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 918828891648401540) (lf 3309929) (lf 936836693758705696) (lf 918828891648401540)) (node (lf 417827) (lf 1144046255204073477) (lf 417827) (lf 417827)) (node (lf 114912858316945) (lf 138546787336276) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007367613317292) (lf 1022439174492110918) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825410071) (lf 1080958476085460997) (lf 990888685782564896) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 8855446056262632734764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076770979996205891734) (lf 9372026978707803340900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958549) (lf 990900779068473356) (lf 958549) (lf 958549))) (node (node (lf 3020202019) (lf 1008918475643289676) (lf 8191291214212866113584) (lf 3020202019)) (node (lf 97926681079912863791333380) (lf 7600977394952135344186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 1022439171136667668) (lf 53332689952801) (lf 53332689952801)) (node (lf 9408965512754617893054) (lf 7010438369321756573716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204805) (lf 3375437) (lf 846761402407813142) (lf 204805)) (node (lf 130303739076749) (lf 131948912263173) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 9298185946023162839116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 1022418282294476848) (lf 909421) (lf 909421))) (node (node (lf 3288604689) (lf 3187075) (lf 882802294323183664) (lf 3288604689)) (node (lf 11363716797751540088852) (lf 8486322023603420708908) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 8855446076609906933904) (lf 1144052852273938516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2089199) (lf 8190993956846249820172) (lf 2089199) (lf 2089199))) (node (node (lf 14563942553) (lf 1008906381149601846) (lf 990896382364074016) (lf 14563942553)) (node (lf 12685107373) (lf 837769592289312822) (lf 12685107373) (lf 12685107373)) (node (lf 15101272217) (lf 846753702403866636) (lf 15101272217) (lf 15101272217)) (node (lf 17114783959) (lf 6493929531958414721038) (lf 17114783959) (lf 17114783959))) (node (node (lf 88859811120682653817520134) (lf 1144026463994478599) (lf 990910677626060856) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 963872580610719802) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709622460577) (lf 1130525562327777302) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 6051252713483388846100) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646725) (lf 3490133) (lf 8560009908611962896406) (lf 1646725)) (node (lf 12819194023) (lf 1080987063388209159) (lf 12819194023) (lf 12819194023)) (node (lf 114912858300615) (lf 8486466157483194499150) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 1022424879901212728) (lf 1941675) (lf 1941675))) (node (node (lf 10403094675) (lf 3178881) (lf 972880883940524092) (lf 10403094675)) (node (lf 105015777091751) (lf 7896125292435443646508) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308436063486623812) (lf 9298239994716249522262) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1085497268139327664) (lf 828747003227209740) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1279055281669701644) (lf 927843783054671877) (lf 990888686051000356) (lf 1279055281669701644)) (node (lf 12819325111) (lf 963870381587464246) (lf 12819325111) (lf 12819325111)) (node (lf 6510338139) (lf 1022407284896333838) (lf 6510338139) (lf 6510338139)) (node (lf 135255501242552) (lf 120956614983694) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 7046766629) (lf 1144027563976278094) (lf 990906280384790596) (lf 7046766629)) (node (lf 5973286981) (lf 1026922976333479994) (lf 5973286981) (lf 5973286981)) (node (lf 59930430971941) (lf 138002669191248) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522847) (lf 990882087907393556) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 7674692292762348781588) (lf 1335431)) (node (lf 12550774955) (lf 138546787287045) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 927853679464792140) (lf 6107521035) (lf 6107521035)) (node (lf 131407143297191) (lf 124809335013408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3020005387) (lf 3514795) (lf 8191246163922941165590) (lf 3020005387)) (node (lf 1450153) (lf 1080990361923141637) (lf 1450153) (lf 1450153)) (node (lf 1712209) (lf 9372081009808703979598) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 1130522266477199422) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517546404981246148614) (lf 963864887317676076) (lf 122060555894878) (lf 84023517546404981246148614)) (node (lf 1515689) (lf 963864884297777196) (lf 1515689) (lf 1515689)) (node (lf 119311441748119) (lf 9298185957018279116896) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 8191183108030599725068) (lf 2056403) (lf 2056403))) (node (node (lf 6509830161) (lf 1144016568860000314) (lf 6936804525309719674918) (lf 6509830161)) (node (lf 14161584323) (lf 9298167919530025418806) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 1022420479438716948) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089087) (lf 8191201123528620867598) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1613957) (lf 3350935) (lf 990900779605344276) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 1135024762902249558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301387) (lf 9371909871923351961676) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789404873) (lf 1130522264732368932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956875) (lf 3506539) (lf 1044923084815794208) (lf 9731956875)) (node (lf 12282388627) (lf 1144052852273938437) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595473) (lf 1080987063388209236) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211023) (lf 1022439175163199568) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893717) (lf 1135001673023848492) (lf 7969822190140798730272) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 8855464070661142249516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348821) (lf 9372081023002843512934) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 999920072951316492) (lf 2023543) (lf 2023543))) (node (node (lf 6778363941) (lf 1035940071326973957) (lf 8560289146082511536176) (lf 6778363941)) (node (lf 918844288368394372) (lf 8265060181606887161914) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510288929) (lf 1022405086409916438) (lf 6510288929) (lf 6510288929)) (node (lf 8389533793) (lf 720660612706992148) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 598033) (lf 3539277) (lf 936833394955386902) (lf 598033)) (node (lf 8707655931444491223180) (lf 138547391594586) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 9372026965513663807564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 1022424879364341808) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3416479) (lf 120958091477040) (lf 10805715087)) (node (lf 34638441930803) (lf 7527109346167288709164) (lf 34638441930803) (lf 34638441930803)) (node (lf 6107603027) (lf 1135024762163773526) (lf 6107603027) (lf 6107603027)) (node (lf 7584161873) (lf 7010429357724455305228) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403070090) (lf 1080963975053443126) (lf 990900780410650656) (lf 10403070090)) (node (lf 138551150198956) (lf 9297996782744185028662) (lf 138551150198956) (lf 138551150198956)) (node (lf 1558312547588464714) (lf 1022425976460066828) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 16577650871) (lf 990874390923231246) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282290339) (lf 963883579015348302) (lf 990899682778054716) (lf 12282290339)) (node (lf 127008023109831) (lf 1035930175722389562) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714698912) (lf 124805711085606) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162383) (lf 7231844334202947633172) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384601) (lf 3424599) (lf 6936723451720333836310) (lf 1384601)) (node (lf 16040386703) (lf 1135030260460388448) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967751) (lf 1008919572671840334) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958059) (lf 1130525564609478712) (lf 1958059) (lf 1958059))) (node (node (lf 12013723795) (lf 94567060045829) (lf 936853186433122366) (lf 12013723795)) (node (lf 105015642841239) (lf 8486421102795223040044) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308434414017740820) (lf 1035951066443415642) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 972862191303327756) (lf 974931) (lf 974931))) (node (node (lf 4228128783) (lf 963872583899070522) (lf 8191183121224739258404) (lf 4228128783)) (node (lf 12819341489) (lf 1035927976699134006) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701903) (lf 1022420479036063758) (lf 69825498701903) (lf 69825498701903)) (node (lf 1040507) (lf 6789122473134578204686) (lf 1040507) (lf 1040507))) (node (node (lf 11342766245) (lf 117656804573268) (lf 990910678565584966) (lf 11342766245)) (node (lf 7047159881) (lf 1144016568389943354) (lf 7047159881) (lf 7047159881)) (node (lf 107598382910851810972958756) (lf 138003608715358) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3309863) (lf 990883187419037716) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 990888684977258516) (lf 286725)) (node (lf 12416524453) (lf 123151745449989) (lf 999920077514719312) (lf 12416524453)) (node (lf 14027399365) (lf 9371954898024021098554) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229124) (lf 1022413883174158368) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9597722763) (lf 3227993) (lf 6936804516513626652694) (lf 9597722763)) (node (lf 1071961176731336846) (lf 1035953267547095140) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122609439694991) (lf 8412724217184495861838) (lf 122609439694991) (lf 122609439694991)) (node (lf 1663147) (lf 1022431477239513148) (lf 1663147) (lf 1663147))) (node (node (lf 1220629) (lf 819749699107340332) (lf 120959433654340) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8855364991469339918380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 1080989262411497562) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 990879888347234316) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375858199) (lf 1026922976333217797) (lf 990896382632509476) (lf 6375858199)) (node (lf 12685090993) (lf 8412679167994082541622) (lf 12685090993) (lf 12685090993)) (node (lf 6376087639) (lf 124809334865934) (lf 6376087639) (lf 6376087639)) (node (lf 2056379) (lf 8560009904213916385294) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3178809) (lf 7231979442191768993812) (lf 1335443)) (node (lf 12550758563) (lf 139647037456468) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 112156226519116) (lf 13893198019) (lf 13893198019)) (node (lf 9076870067985174806694) (lf 1022408385884373028) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 747685509408800800) (lf 81000834017446539126980612)) (node (lf 16174686381) (lf 1144040757645852677) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298487368) (lf 1080981565829988436) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175177901) (lf 124809335308356) (lf 16175177901) (lf 16175177901))) (node (node (lf 963853893275631750) (lf 1008900883457245228) (lf 7010501426313609642016) (lf 963853893275631750)) (node (lf 11585104751533025091626) (lf 1026915279752085548) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 135804250415255) (lf 9298240000213807661152) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 7305766414088694906892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422871587) (lf 112159112200268) (lf 990893084902883376) (lf 3422871587)) (node (lf 1613893) (lf 9371972910223507357750) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446862) (lf 1130511268542185492) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 115457101795695841518534718) (lf 999920073085534222) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 581639) (lf 3162439) (lf 8191327227616722354196) (lf 581639)) (node (lf 103915460059277) (lf 123154228576346) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960662733) (lf 8412724216084984234060) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 1022413883576811558) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973581) (lf 3391859) (lf 828753601236500518) (lf 1140973581)) (node (lf 4094058517) (lf 7527091331768779194412) (lf 4094058517) (lf 4094058517)) (node (lf 132505178579089) (lf 1135032458745249876) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 1130525566756962392) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805780631) (lf 1144008872412823596) (lf 7231970441589584003104) (lf 10805780631)) (node (lf 4094124077) (lf 9371981911925203976236) (lf 4094124077) (lf 4094124077)) (node (lf 12691792317210438467608) (lf 1022399588180606988) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798647) (lf 6051198666989325418510) (lf 7986798647) (lf 7986798647))) (node (node (lf 1026915284114751620) (lf 1080976069815566412) (lf 8191210153817619808312) (lf 1026915284114751620)) (node (lf 1630279) (lf 927843783457488954) (lf 1630279) (lf 1630279)) (node (lf 123710025212065) (lf 1022424877619511318) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293443) (lf 846761402273595412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187975) (lf 3244369) (lf 6493974572352735019030) (lf 1187975)) (node (lf 11879669903) (lf 139647037456474) (lf 11879669903) (lf 11879669903)) (node (lf 52232238784527) (lf 1026933971449708622) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 138003474677808) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 3359103) (lf 936849887898239032) (lf 14026940557)) (node (lf 34638307680295) (lf 8264979109117012951084) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586579) (lf 9298167937122211463254) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856721) (lf 6051207673089068548108) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214764557) (lf 1135007169977434119) (lf 990910676015448096) (lf 2214764557)) (node (lf 8523341879) (lf 8486421108292781178934) (lf 8523341879) (lf 8523341879)) (node (lf 16913268957) (lf 1130525561656688652) (lf 16913268957) (lf 16913268957)) (node (lf 16443580601) (lf 828747003361427470) (lf 16443580601) (lf 16443580601))) (node (node (lf 1384489) (lf 1035941170838618117) (lf 8191237178713918963774) (lf 1384489)) (node (lf 8486466157489704943750) (lf 8265105217603160948794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811075) (lf 124807187480636) (lf 811075) (lf 811075)) (node (lf 3391773) (lf 8560009907512451268628) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 7010591491709087449108) (lf 548883)) (node (lf 15637881001) (lf 125351037140997) (lf 1044957174105440350) (lf 15637881001)) (node (lf 15638077641) (lf 9371972912422530613306) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 1022421579755667488) (lf 1892455) (lf 1892455))) (node (node (lf 10403045515) (lf 3391835) (lf 7010609507207108591638) (lf 10403045515)) (node (lf 1369155862660481064) (lf 1080989262411497479) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 131406606491791) (lf 8855464089352839921742) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389533805) (lf 138003474776124) (lf 8389533805) (lf 8389533805))) (node (node (lf 696341) (lf 918828887084204037) (lf 999907979262935110) (lf 696341)) (node (lf 3825655849) (lf 94564040474668) (lf 3825655849) (lf 3825655849)) (node (lf 52232641372183) (lf 1135033558256894042) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 990882087370522636) (lf 2007251) (lf 2007251))) (node (node (lf 1288081174635479054) (lf 1035930175722176519) (lf 7674737337554715590692) (lf 1288081174635479054)) (node (lf 104466222612656) (lf 9371909859828724056118) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825364418639) (lf 124804905730068) (lf 69825364418639) (lf 69825364418639)) (node (lf 139104664527069) (lf 6936768483318561112078) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 106501) (lf 3326265) (lf 990896381558767636) (lf 106501)) (node (lf 33538393350181) (lf 1008923973335646294) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 1080976068271833164) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 1130506871569350692) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 918813498284261508) (lf 3424615) (lf 855771900465889312) (lf 918813498284261508)) (node (lf 1466419) (lf 1135039056419192944) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 125351037190228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484301) (lf 1022431477910601798) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 1026915282100977708) (lf 7010510433512864399392) (lf 1253401)) (node (lf 105016045559963) (lf 1144008871808548908) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002144061571270) (lf 9298194966416557129828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024117) (lf 8191210129628363997196) (lf 1024117) (lf 1024117))) (node (node (lf 11476983971) (lf 112159112249420) (lf 990899681972748336) (lf 11476983971)) (node (lf 55531042054213) (lf 9298239977124063477814) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338137) (lf 124809334915092) (lf 6510338137) (lf 6510338137)) (node (lf 1148555360443678910) (lf 6124994653782087483412) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1630343) (lf 3293511) (lf 747682210605482006) (lf 1630343)) (node (lf 130304007577741) (lf 125353386082394) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 9371954907919625748556) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145161) (lf 1022431475763118118) (lf 16175145161) (lf 16175145161))) (node (node (lf 2214731789) (lf 3539315) (lf 999890387076890662) (lf 2214731789)) (node (lf 4093943829) (lf 819749696221659180) (lf 4093943829) (lf 4093943829)) (node (lf 8265082710607389065360) (lf 1144040757645852756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 693632417335984140) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393365) (lf 918834388602028086) (lf 7305766425083811184672) (lf 12416393365)) (node (lf 8389107757) (lf 7527109351664846848054) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1022408384273760268) (lf 14564384969) (lf 14564384969)) (node (lf 2023639) (lf 8191020979543525720078) (lf 2023639) (lf 2023639))) (node (node (lf 56628540137507) (lf 1135019265344110668) (lf 990900782021263416) (lf 56628540137507)) (node (lf 98531217821732469624815622) (lf 8855364999165921312826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 124809334931478) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 972862191840198676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3391829) (lf 7969714098252183502870) (lf 1187973)) (node (lf 12819243151) (lf 1035951066443415557) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465358) (lf 963883575995449422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941731) (lf 1022420481854636088) (lf 1941731) (lf 1941731))) (node (node (lf 1543675923) (lf 3473791) (lf 882808891392950332) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 9297996777246626889772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369477) (lf 9371972927815693402198) (lf 48933972369477) (lf 48933972369477)) (node (lf 8892402629997261095088) (lf 720660612170121228) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 156134677938196) (lf 1144014369970962486) (lf 8560289137286418513952) (lf 156134677938196)) (node (lf 1564855) (lf 8855364996966898057270) (lf 1564855) (lf 1564855)) (node (lf 53332690034775) (lf 124804905680910) (lf 53332690034775) (lf 53332690034775)) (node (lf 135256306679992) (lf 891797398144729102) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7046766631) (lf 1135020364721520718) (lf 8191327250706466537534) (lf 7046766631)) (node (lf 5973286983) (lf 9298122885732774887482) (lf 5973286983) (lf 5973286983)) (node (lf 1859747) (lf 124807724351556) (lf 1859747) (lf 1859747)) (node (lf 3359007) (lf 7010501419716539875348) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 7010609506107596963860) (lf 1335429)) (node (lf 3959775267) (lf 126452897726548) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 9298239979323086733370) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 1022431475360464928) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624369291) (lf 3539291) (lf 990896381692985366) (lf 13624369291)) (node (lf 1450157) (lf 1144039658134208517) (lf 1450157) (lf 1450157)) (node (lf 8781650092566125297806) (lf 9371981930616901648462) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693645) (lf 1130512370872401982) (lf 7315693645) (lf 7315693645))) (node (node (lf 10201768068) (lf 94566926155820) (lf 1044949473094860880) (lf 10201768068)) (node (lf 1515703) (lf 1080958476085788716) (lf 1515703) (lf 1515703)) (node (lf 103367511432038389123694614) (lf 1144052852273938522) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635))) (node (node (lf 270353) (lf 1135009369605242938) (lf 8191327236412815376420) (lf 270353)) (node (lf 103366442483872) (lf 1144014369366687798) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025162959) (lf 1022413882368851988) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548161054703804) (lf 8191183109130111352846) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1155205) (lf 3473723) (lf 8191237155624174780436) (lf 1155205)) (node (lf 90671650296583557193433100) (lf 1080981565829988357) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386380) (lf 8265105227498765598796) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15638257893) (lf 1130511269615927332) (lf 15638257893) (lf 15638257893))) (node (node (lf 1171471) (lf 3359083) (lf 972865490777735200) (lf 1171471)) (node (lf 3959873587) (lf 1144046255673950320) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 139646433181780) (lf 123709085573321) (lf 123709085573321)) (node (lf 1957999) (lf 1022435876628267088) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 1080958477495304236) (lf 8191147090228696973344) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 9298167914032467279916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061472918) (lf 9372081021903331885156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072821) (lf 990906276626694156) (lf 2072821) (lf 2072821))) (node (node (lf 6778298403) (lf 1008918475777507404) (lf 990910677089189936) (lf 6778298403)) (node (lf 97926681115941660810297348) (lf 918836584202731578) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338081) (lf 1044959918052671508) (lf 6510338081) (lf 6510338081)) (node (lf 8523849841) (lf 7969669061156398088212) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 335877) (lf 3440973) (lf 855768601662570518) (lf 335877)) (node (lf 130304812884109) (lf 131950321729626) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 9371972922318135263308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 1022420481317765168) (lf 893027) (lf 893027))) (node (node (lf 5436088337) (lf 3219847) (lf 891809493577941040) (lf 5436088337)) (node (lf 11363716799950563344404) (lf 8855256905078282829868) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 8855446076609772716176) (lf 1008923970718351446) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958095) (lf 693635715870916620) (lf 1958095) (lf 1958095))) (node (node (lf 14564139161) (lf 1026920779524898870) (lf 8191210140623480274976) (lf 14564139161)) (node (lf 16980091067) (lf 8264979114614571089974) (lf 16980091067) (lf 16980091067)) (node (lf 1008925627905540248) (lf 1022420478901846028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783927) (lf 6789077437138304417806) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282306727) (lf 1144026464598868044) (lf 8191327247407931654200) (lf 12282306727)) (node (lf 118211393151171) (lf 102260621869114) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013431976714764496) (lf 124805308432416) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 6789122476433113088020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3539285) (lf 6789140491931134230550) (lf 1253521)) (node (lf 11476983951) (lf 1080987064931844192) (lf 11476983951) (lf 11476983951)) (node (lf 122609573945547) (lf 8855401038958056620110) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958115) (lf 1022431476971077688) (lf 1958115) (lf 1958115))) (node (node (lf 12013707411) (lf 3244417) (lf 120958896783420) (lf 12013707411)) (node (lf 105015777091735) (lf 918828888023990316) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544182333624451366932) (lf 9372026971011221946454) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974965) (lf 846761401736724492) (lf 974965) (lf 974965))) (node (node (lf 2214780943) (lf 102260219002885) (lf 8191147092427720228900) (lf 2214780943)) (node (lf 17114325179) (lf 100061598613558) (lf 17114325179) (lf 17114325179)) (node (lf 53332690001999) (lf 1022408384407977998) (lf 53332690001999) (lf 53332690001999)) (node (lf 134155989614776) (lf 999883789201817614) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3825606697) (lf 1144027564110495822) (lf 999920076709412932) (lf 3825606697)) (node (lf 7047028805) (lf 1035930175722438714) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 15235514522) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 8191093040436098662420) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 7969840197942238478356) (lf 1597575)) (node (lf 11611234443) (lf 138547391594580) (lf 11611234443) (lf 11611234443)) (node (lf 99739700883462732043010058) (lf 8265069198701746569292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 138003474546720) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5167489035) (lf 3375461) (lf 990906277297782806) (lf 5167489035)) (node (lf 1450129) (lf 1080990363332509798) (lf 1450129) (lf 1450129)) (node (lf 53331750412365) (lf 117653784674388) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 124809335259198) (lf 7315497005) (lf 7315497005))) (node (node (lf 118207768879251) (lf 94564040146949) (lf 127558114033768) (lf 118207768879251)) (node (lf 1515673) (lf 8265105209906579554348) (lf 1515673) (lf 1515673)) (node (lf 122610110881991) (lf 9371972933313251541088) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 7010609501709550452748) (lf 2056371) (lf 2056371))) (node (node (lf 15100813465) (lf 1144016568994218042) (lf 990893084231794726) (lf 15100813465)) (node (lf 13624729795) (lf 9371954895824997842998) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621446862) (lf 1130506870495608852) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 8523800687) (lf 990896381156114446) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8191246162823429537812) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 1144031961552699397) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 1008918473160212556) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 124809335046180) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892722831) (lf 3539307) (lf 828752501724872740) (lf 13892722831)) (node (lf 12550824099) (lf 1144052852743716988) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 1135030259721961556) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 1044959922079203408) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825475609) (lf 1135001673158066220) (lf 990893083829141536) (lf 3825475609)) (node (lf 1548349) (lf 9298185928430976794668) (lf 1548349) (lf 1548349)) (node (lf 48934106603593) (lf 9372081028500401651824) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800679) (lf 1044956069225103372) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274378863047984037892) (lf 1035940073407561804) (lf 7010609525898806263864) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 8412634134196832010298) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510223393) (lf 1022408384944848918) (lf 6510223393) (lf 6510223393)) (node (lf 1729451534465237088) (lf 738675011216506900) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 335897) (lf 3408207) (lf 972862191974416406) (lf 335897)) (node (lf 8707709976289488486540) (lf 138546787336199) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 9372081008709192351820) (lf 1695823) (lf 1695823)) (node (lf 1007727) (lf 1022425978875985968) (lf 1007727) (lf 1007727))) (node (node (lf 11879456911) (lf 3441021) (lf 999895884635029552) (lf 11879456911)) (node (lf 34638441930791) (lf 7600896322462261133356) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933443) (lf 1144031961552732246) (lf 5704933443) (lf 5704933443)) (node (lf 7584161841) (lf 7231790286609372577804) (lf 7584161841) (lf 7584161841))) (node (node (lf 12483518610) (lf 1080963973643681799) (lf 8191246169420499304480) (lf 12483518610)) (node (lf 1564735) (lf 9371783759039157452854) (lf 1564735) (lf 1564735)) (node (lf 1558312547387064394) (lf 1022431474018287628) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 16577798361) (lf 8191029986742780477454) (lf 16577798361) (lf 16577798361))) (node (node (lf 15503515811) (lf 113258623877198) (lf 990910677894496316) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1080966172667183162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976446263456) (lf 124806382174256) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244303) (lf 7674566191972782178324) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646745) (lf 3473751) (lf 990883187553255446) (lf 1646745)) (node (lf 855780697633505422) (lf 1144037459580928096) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858267791) (lf 1026933971449757774) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 1022421581634715708) (lf 1859787) (lf 1859787))) (node (node (lf 14161207443) (lf 112159246352389) (lf 972881983452151870) (lf 14161207443)) (node (lf 100617327796375) (lf 8855355984270085161004) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308436063486509076) (lf 1080987063388209242) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 120956614967308) (lf 974899) (lf 974899))) (node (node (lf 6375612431) (lf 102260621656069) (lf 7010609514903689986084) (lf 6375612431)) (node (lf 12819341473) (lf 1080963973643927606) (lf 12819341473) (lf 12819341473)) (node (lf 6510338127) (lf 1022424877082640398) (lf 6510338127) (lf 6510338127)) (node (lf 1007707) (lf 6936696425724523053070) (lf 1007707) (lf 1007707))) (node (node (lf 11879653543) (lf 6040485893) (lf 8191327255104513048646) (lf 11879653543)) (node (lf 13490512069) (lf 8412724206189379584058) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 127558583795816) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 8191102047635353419796) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 8191147083631627206676) (lf 548869)) (node (lf 15637749925) (lf 123154228576340) (lf 1044956073788506192) (lf 15637749925)) (node (lf 14564270277) (lf 8486529196882861523002) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229092) (lf 1022418281220735008) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403029131) (lf 3277145) (lf 7010591492808599076886) (lf 10403029131)) (node (lf 1071961176328683662) (lf 1035953267681312868) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131406606491847) (lf 9298167932724164952142) (lf 131406606491847) (lf 131406606491847)) (node (lf 9224444023323630321834) (lf 1022435875286089788) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 172051) (lf 819749693805658119) (lf 999906879751307332) (lf 172051)) (node (lf 9076653869361651826838) (lf 9298086849239174463532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 1135032458745249882) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 8191075021639542636556) (lf 2023669) (lf 2023669))) (node (node (lf 6375858191) (lf 1026922978548154426) (lf 8191210142822503530532) (lf 6375858191)) (node (lf 12685090977) (lf 8486466144289054965814) (lf 12685090977) (lf 12685090977)) (node (lf 69825364451407) (lf 138003474399246) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072701) (lf 6789140487533087719438) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3227961) (lf 7305766418486741418004) (lf 1597587)) (node (lf 12550758539) (lf 117653784674309) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 1008918473160163404) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 1022413883442593828) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 3539301) (lf 792721505682587680) (lf 112711552835723)) (node (lf 132503030833297) (lf 1144040758115811430) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553310987325458780586000) (lf 1135024762163740756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484325) (lf 138003474841668) (lf 16980484325) (lf 16980484325))) (node (node (lf 7896026202252887867526) (lf 1026915279751708677) (lf 990882088712699936) (lf 7896026202252887867526)) (node (lf 11585104750433446281258) (lf 1035922479141044268) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122609976631447) (lf 9372026976508780085344) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 7674701295563557027852) (lf 2007157) (lf 2007157))) (node (node (lf 11208532131) (lf 112159246417996) (lf 8191183127821809025072) (lf 11208532131)) (node (lf 55530505150531) (lf 8855473083357955145782) (lf 55530505150531) (lf 55530505150531)) (node (lf 139652943757518) (lf 936830092997951508) (lf 139652943757518) (lf 139652943757518)) (node (lf 140204310257855) (lf 8560289127390813863950) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1171591) (lf 3211591) (lf 999920073488187412) (lf 1171591)) (node (lf 103915728511141) (lf 123154362794074) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 8486511192379956658252) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388457) (lf 1022420480646676518) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214731791) (lf 3424627) (lf 846767999746015270) (lf 2214731791)) (node (lf 4094107685) (lf 7600878308063751618604) (lf 4094107685) (lf 4094107685)) (node (lf 132506252353737) (lf 1144039658134208596) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 124809469722718) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393367) (lf 837769590141796357) (lf 990895282852429856) (lf 12416393367)) (node (lf 68723570860077) (lf 9298239971626505338924) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691792317210304249880) (lf 124804905664524) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986667575) (lf 6936642382528994508814) (lf 7986667575) (lf 7986667575))) (node (node (lf 1026915284316102788) (lf 1135019264605519877) (lf 990899682509619256) (lf 1026915284316102788)) (node (lf 56630687948871) (lf 927843783860142138) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179345) (lf 1022425977131155478) (lf 123710025179345) (lf 123710025179345)) (node (lf 3416479) (lf 855768601528352788) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3293521) (lf 6789122477532624715798) (lf 1253511)) (node (lf 12819243175) (lf 1026943867054456837) (lf 12819243175) (lf 12819243175)) (node (lf 52232104534087) (lf 1080977167783460942) (lf 52232104534087) (lf 52232104534087)) (node (lf 614443) (lf 1022439173015715888) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 3383707) (lf 120958628347960) (lf 11879587985)) (node (lf 30239992635415) (lf 8412553061706957799468) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 9371954913417183887446) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 7010438364923710062604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4093911061) (lf 1135007170716205110) (lf 8191327234213792120864) (lf 4093911061)) (node (lf 12819325111) (lf 8855355989767643299894) (lf 12819325111) (lf 12819325111)) (node (lf 16913244364) (lf 1044959917515800588) (lf 16913244364) (lf 16913244364)) (node (lf 16443449529) (lf 846761401870942222) (lf 16443449529) (lf 16443449529))) (node (node (lf 2751782949) (lf 1080977167783411717) (lf 7969930293024530235454) (lf 2751782949)) (node (lf 1646665) (lf 8412679170193105797178) (lf 1646665) (lf 1646665)) (node (lf 1876195) (lf 138001327013948) (lf 1876195) (lf 1876195)) (node (lf 3440925) (lf 6493992585651732906004) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 7969822183543728963604) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 125353251864660) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 8855473085556978401338) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 1130507970812559392) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476787339) (lf 3440987) (lf 990895282181341206) (lf 11476787339)) (node (lf 1369155862660448272) (lf 1135032458745249797) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8781650092566125297862) (lf 9298185947122674466894) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 1130525564877914172) (lf 7584194637) (lf 7584194637))) (node (node (lf 83572884127876) (lf 918828890909671468) (lf 972891879056801872) (lf 83572884127876)) (node (lf 3825655833) (lf 1008900880974118956) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151174) (lf 1144040757645852762) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 8191093036038052151308) (lf 2007219) (lf 2007219))) (node (node (lf 1288081174635397134) (lf 1080966172666970117) (lf 8191246171619522560036) (lf 1288081174635397134)) (node (lf 104466222612640) (lf 1026920777310224438) (lf 104466222612640) (lf 104466222612640)) (node (lf 6376054863) (lf 1022405086275698708) (lf 6376054863) (lf 6376054863)) (node (lf 139104664395965) (lf 990888684574605326) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 172037) (lf 3359035) (lf 8191210134026410508308) (lf 172037)) (node (lf 26941055082509) (lf 1026938371710943318) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386436) (lf 1135019264605585484) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454227497) (lf 1022421580024102948) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 882793498230161440) (lf 7527046280383705464964)) (node (lf 450611) (lf 1135039055815114759) (lf 450611) (lf 450611)) (node (lf 123709085573325) (lf 126450683035732) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484269) (lf 1022435875957178438) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 1035922479140667397) (lf 990883188224344096) (lf 1677910037)) (node (lf 103916399648923) (lf 8412724198492798189612) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191327264458147414166) (lf 9371981942711529554020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564565) (lf 8560145011103226118156) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013854883) (lf 112159246467148) (lf 990900781484392496) (lf 12013854883)) (node (lf 55531042086981) (lf 9372026953419035902006) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 138003474448404) (lf 53332690018337) (lf 53332690018337)) (node (lf 1148555360443547838) (lf 6789077440436839301140) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 139271) (lf 3342663) (lf 792718206879268886) (lf 139271)) (node (lf 103915460010125) (lf 126450683035653) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 8486529206778466173004) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145129) (lf 138003474595878) (lf 16175145129) (lf 16175145129))) (node (node (lf 3288473613) (lf 3252619) (lf 846773497304154160) (lf 3288473613)) (node (lf 11363716799950966112292) (lf 8264961094718503436332) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8855378520966094717072) (lf 1135039055815114836) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1958119) (lf 6936615359831718608908) (lf 1958119) (lf 1958119))) (node (node (lf 14563877013) (lf 100064484294710) (lf 7674701306558673305632) (lf 14563877013)) (node (lf 1024061) (lf 837769591886659638) (lf 1024061) (lf 1024061)) (node (lf 14564384921) (lf 1022413881831981068) (lf 14564384921) (lf 14564384921)) (node (lf 2023607) (lf 693636815516778510) (lf 2023607) (lf 2023607))) (node (node (lf 10846928731713944436742) (lf 1144026463994478597) (lf 990906279579484216) (lf 10846928731713944436742)) (node (lf 118211393167559) (lf 9298086856935755857978) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890961569) (lf 138003474464790) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 120956615032852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3424597) (lf 990879889018322966) (lf 1253509)) (node (lf 16040583345) (lf 1035951068658057312) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929432590) (lf 8265105228598277226574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056429) (lf 1130506872911527992) (lf 2056429) (lf 2056429))) (node (node (lf 5570207763) (lf 3506559) (lf 891816090647707708) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 9371783753541599313964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 8855473100950141190230) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919390896) (lf 747682209934393356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 156134677938188) (lf 918836583665713157) (lf 6789149506826970382372) (lf 156134677938188)) (node (lf 17114325175) (lf 9298086854736732602422) (lf 17114325175) (lf 17114325175)) (node (lf 53332690034767) (lf 137999045214222) (lf 53332690034767) (lf 53332690034767)) (node (lf 135256306548920) (lf 936833394418515982) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 3288670245) (lf 1135020364855738446) (lf 999920076306759742) (lf 3288670245)) (node (lf 7047028807) (lf 9371909862027747311674) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 124807858569286) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 7231862348601457147924) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 7231970434992514236436) (lf 1138823)) (node (lf 3959775243) (lf 131948912214021) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 9372026955618059157562) (lf 6107553867) (lf 6107553867)) (node (lf 131407277777095) (lf 1130517866417356832) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 8191210135125922136086) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 1144039658604183652) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125265038) (lf 9298239990318203011150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315693613) (lf 1022431477373730878) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 94567060373548) (lf 120960775831640) (lf 1237015)) (node (lf 12416639145) (lf 1135001672419541036) (lf 12416639145) (lf 12416639145)) (node (lf 122610110882003) (lf 8486529217773582450784) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 990888684440387596) (lf 2023603) (lf 2023603))) (node (node (lf 794657) (lf 1135009369739460666) (lf 999920074561929252) (lf 794657)) (node (lf 4765294659) (lf 8412724203990356328502) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862871) (lf 1022418280415428628) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054572732) (lf 7010609502809062080526) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1220741) (lf 3506491) (lf 8560172037099036901396) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 1080981567373705302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 8486466156383682871372) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 128108608659657) (lf 1022431475628900388) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5301739535) (lf 3391851) (lf 120957017735200) (lf 5301739535)) (node (lf 12550856883) (lf 1144046255204073479) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353743) (lf 1026943867054456916) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211047) (lf 124809335406672) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797333) (lf 1080958476085460999) (lf 6936804522011184791584) (lf 2214797333)) (node (lf 9224227824150619963546) (lf 9371954890327439704108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798001593970114710) (lf 9298240003512342544486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007269) (lf 8191291194421656813580) (lf 2007269) (lf 2007269))) (node (node (lf 3020234789) (lf 1026932871938015237) (lf 999920075367235632) (lf 3020234789)) (node (lf 125907840311491) (lf 7896125300132025040954) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510288977) (lf 124804905746454) (lf 6510288977) (lf 6510288977)) (node (lf 8523849825) (lf 990874391325884436) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 204817) (lf 3457357) (lf 882790199426842646) (lf 204817)) (node (lf 6936768500368374268044) (lf 131950455947354) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 8855473095452583051340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 1130506872374657072) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3375485) (lf 936845489851727920) (lf 5436219409)) (node (lf 11363716799950965997588) (lf 9297978762848117375020) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1728595) (lf 1026938369496268886) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 6051198665889813790732) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576596) (lf 1035927976698888197) (lf 8560145022098342395936) (lf 7969822190145161576596)) (node (lf 139100906021037) (lf 8412553067204515938358) (lf 139100906021037) (lf 139100906021037)) (node (lf 12765696389844703002698) (lf 1022421578413490188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577781975) (lf 6936651389728249266190) (lf 16577781975) (lf 16577781975))) (node (node (lf 15503532199) (lf 113255335444485) (lf 999920075904106552) (lf 15503532199)) (node (lf 127007486173379) (lf 1008908577555513402) (lf 127007486173379) (lf 127007486173379)) (node (lf 8302034753247350751392) (lf 137999447965728) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326217) (lf 6936696429023057936404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3359063) (lf 6936714444521079078934) (lf 1384593)) (node (lf 12819193999) (lf 1135030259721961477) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300559) (lf 9298122896727891165262) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056431) (lf 124809335210040) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 3277185) (lf 999902481704796220) (lf 14161191059)) (node (lf 101717107859607) (lf 8265060173910305767468) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308436063486623764) (lf 9372081014206750490710) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958547) (lf 855768600991481868) (lf 958547) (lf 958547))) (node (node (lf 4228128791) (lf 102263507550266) (lf 7010591500505180471332) (lf 4228128791)) (node (lf 17114325175) (lf 1008906378532257846) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701911) (lf 1022413881966198798) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056315) (lf 6051252710184853962766) (lf 2056315) (lf 2056315))) (node (node (lf 7046832169) (lf 117653516222469) (lf 990906280519008326) (lf 7046832169)) (node (lf 5973352521) (lf 1080966172667232314) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280644) (lf 16846127258) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 6789149498030877360148) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 990895282047123476) (lf 1204363)) (node (lf 1400995) (lf 139646433132549) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 8855365009061525962828) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266394310) (lf 1022439171941974048) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3020038157) (lf 3391845) (lf 8191291199919214952470) (lf 3020038157)) (node (lf 1974449) (lf 1135033558256893957) (lf 1974449) (lf 1974449)) (node (lf 62127843434573) (lf 1008923970718318676) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177957) (lf 1044959920871243838) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782161559) (lf 94566926204972) (lf 1044957169676255326) (lf 118209782161559)) (node (lf 1531963) (lf 8855401020266358947884) (lf 1531963) (lf 1531963)) (node (lf 135804653084887) (lf 8855473106447699329120) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 7231970430594467725324) (lf 1859795) (lf 1859795))) (node (node (lf 15100813457) (lf 927853682350473292) (lf 7010609516003201613862) (lf 15100813457)) (node (lf 14161600707) (lf 8486529194683838267446) (lf 14161600707) (lf 14161600707)) (node (lf 123160269340878) (lf 855765299705135124) (lf 123160269340878) (lf 123160269340878)) (node (lf 8523800639) (lf 8191210130727875624974) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 122887) (lf 3195205) (lf 990906277163565076) (lf 122887)) (node (lf 90673421238059478307602444) (lf 1144031962022789206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 1026932871938129996) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257865) (lf 138003474579492) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892706443) (lf 3285391) (lf 846766900234387492) (lf 13892706443)) (node (lf 12550824083) (lf 1144052852273938439) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579145) (lf 1144037459110920276) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927759) (lf 124809335472216) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972959257) (lf 1144008871808172037) (lf 8191183119025716002848) (lf 5972959257)) (node (lf 4094124077) (lf 9371972904725949218860) (lf 4094124077) (lf 4094124077)) (node (lf 48934106603545) (lf 124807858315334) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800663) (lf 5534689832924518449166) (lf 8523800663) (lf 8523800663))) (node (node (lf 774711505958748292) (lf 1035940073541779532) (lf 7969840217733447778360) (lf 774711505958748292)) (node (lf 1026930679425286276) (lf 8486421110491804434490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12986944728738332016672) (lf 1022413882503069718) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 211114554949728) (lf 747682210471264276) (lf 211114554949728) (lf 211114554949728)))) (node (node (node (lf 598057) (lf 3440975) (lf 120956615049238) (lf 598057)) (node (lf 8707709974640019669132) (lf 139646433181701) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 963883575726997582) (lf 52232238784583) (lf 52232238784583)) (node (lf 909387) (lf 1022431476434206768) (lf 909387) (lf 909387))) (node (node (lf 14026940559) (lf 3473789) (lf 1044931880908816432) (lf 14026940559)) (node (lf 34638441930775) (lf 837764094328520748) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933395) (lf 8412724221582542372950) (lf 5704933395) (lf 5704933395)) (node (lf 62129454063665) (lf 990873291277369356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12483518602) (lf 1080963975187660854) (lf 7969930276531855818784) (lf 12483518602)) (node (lf 4228341815) (lf 918834385179476022) (lf 4228341815) (lf 4228341815)) (node (lf 139103322218701) (lf 1022435872064864268) (lf 139103322218701) (lf 139103322218701)) (node (lf 16577798329) (lf 8559964868217642598414) (lf 16577798329) (lf 16577798329))) (node (node (lf 127005875298467) (lf 113258758094926) (lf 999920076172542012) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 1135009369000935482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013430876934635680) (lf 138000521707568) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277079) (lf 7969714097152671875092) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646761) (lf 3490135) (lf 8191102048734865047574) (lf 1646761)) (node (lf 1071961176731369638) (lf 1144037459110920199) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131406606508239) (lf 1080977167783510094) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859755) (lf 1022424880169648188) (lf 1859755) (lf 1859755))) (node (node (lf 12013756563) (lf 126452897726469) (lf 120959031001150) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 9298077842039919706156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1135030259721961562) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 999883789067599884) (lf 811091) (lf 811091))) (node (node (lf 6375858209) (lf 102263507599418) (lf 7231970443788607258660) (lf 6375858209)) (node (lf 12819308721) (lf 1135007169977679926) (lf 12819308721) (lf 12819308721)) (node (lf 8523620447) (lf 1022425976594284558) (lf 8523620447) (lf 8523620447)) (node (lf 1007675) (lf 7010483402019495477262) (lf 1007675) (lf 1007675))) (node (node (lf 12416524455) (lf 8926216276) (lf 999920076843630662) (lf 12416524455)) (node (lf 14027399367) (lf 8486511182484352008250) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132933) (lf 1022407286104293408) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440941) (lf 6936768486617095995412) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 8560081965106489327636) (lf 90119)) (node (lf 12416589993) (lf 123151745449991) (lf 8560289163674697580624) (lf 12416589993)) (node (lf 15638012101) (lf 8855464078357723643962) (lf 15638012101) (lf 15638012101)) (node (lf 9003056068993060733092) (lf 1022420480244023328) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476770955) (lf 3293529) (lf 990893083158052886) (lf 11476770955)) (node (lf 1450033) (lf 1080989262411497477) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 9371954909019137376334) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 1130522266342981692) (lf 1941613) (lf 1941613))) (node (node (lf 204821) (lf 837764092583575557) (lf 936857584479633478) (lf 204821)) (node (lf 9076653868811560468630) (lf 9371873825534146887724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1144039658134208602) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 6936714439023520940044) (lf 2056437) (lf 2056437))) (node (node (lf 1288081172622131214) (lf 1026922978682372154) (lf 990899681167441956) (lf 1288081172622131214)) (node (lf 12685025441) (lf 8855401025763917086774) (lf 12685025441) (lf 12685025441)) (node (lf 6376087631) (lf 1022439170734014478) (lf 6376087631) (lf 6376087631)) (node (lf 8389566525) (lf 6936714440123032567822) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1597603) (lf 3277113) (lf 7674701299961603538964) (lf 1597603)) (node (lf 1417261) (lf 117656670388310) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1026932871938080844) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 1022418281489170468) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552868493) (lf 3359079) (lf 828750302701617184) (lf 112711552868493)) (node (lf 16174686377) (lf 1144040758250029158) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461298487312) (lf 1144031961552699476) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906676941) (lf 1022439174357893188) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870386017198214) (lf 1026915281966759980) (lf 8191093047033168429088) (lf 963870386017198214)) (node (lf 11585104751532957909034) (lf 1080958476085837868) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122609976533143) (lf 9372081019704308629600) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 7969849200743446724620) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476967587) (lf 963882479503720524) (lf 990895283926171696) (lf 11476967587)) (node (lf 46734412161093) (lf 9298194941127789690934) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1022431474555158548) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 693636815919431700) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1237127) (lf 3227975) (lf 1044956069761974292) (lf 1237127)) (node (lf 97318390243469) (lf 125351037190149) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 8855446073854818779212) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241481) (lf 1022424878693253158) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473615) (lf 3473779) (lf 855775199000772646) (lf 3288473615)) (node (lf 4094107669) (lf 819749695819005996) (lf 4094107669) (lf 4094107669)) (node (lf 132506252353681) (lf 1080990361923141716) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974511) (lf 138003609256030) (lf 1974511) (lf 1974511))) (node (node (lf 14563877015) (lf 837769595174993974) (lf 8191201133424225517600) (lf 14563877015)) (node (lf 8389107771) (lf 9372026947921477763116) (lf 8389107771) (lf 8389107771)) (node (lf 15101272279) (lf 1022405085738827788) (lf 15101272279) (lf 15101272279)) (node (lf 2089207) (lf 7010429358823966933006) (lf 2089207) (lf 2089207))) (node (node (lf 1368103) (lf 1135019265209892940) (lf 8191237175415384080440) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8412643141396086767674) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179297) (lf 1022431474689376278) (lf 123710025179297) (lf 123710025179297)) (node (lf 3449251) (lf 882790199292624916) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384583) (lf 3342673) (lf 6936696430122569564182) (lf 1384583)) (node (lf 11879637135) (lf 1026943869269082208) (lf 11879637135) (lf 11879637135)) (node (lf 52232104501263) (lf 1135020364117213262) (lf 52232104501263) (lf 52232104501263)) (node (lf 109412288176133264657432618) (lf 1130525564072607792) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 3408255) (lf 999900282681540664) (lf 14027071633)) (node (lf 34638307581975) (lf 8486340038001930223660) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 8486529212276024311894) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 990874390789013516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 4093911053) (lf 1144014369366392837) (lf 999920074293493792) (lf 4093911053)) (node (lf 1564859) (lf 9298077847537477845046) (lf 1564859) (lf 1564859)) (node (lf 138553499295948) (lf 1022398488803180558) (lf 138553499295948) (lf 138553499295948)) (node (lf 15638143161) (lf 855768601125699598) (lf 15638143161) (lf 15638143161))) (node (node (lf 3288670247) (lf 1080977169327194190) (lf 8191291221909447508030) (lf 3288670247)) (node (lf 4899528773) (lf 8486466146488078221370) (lf 4899528773) (lf 4899528773)) (node (lf 1892579) (lf 124807321698366) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 6789140490831622602772) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 990893083023835156) (lf 1138821)) (node (lf 3020251171) (lf 126450682986501) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 9298194943326812946490) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 1022424878290599968) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624270987) (lf 3473755) (lf 8191201127926667378710) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 1135032459349426276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191291231262545068174) (lf 9371972923417646891086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194605) (lf 1044959920737026108) (lf 7584194605) (lf 7584194605))) (node (node (lf 83572884127876) (lf 927836090164428844) (lf 120960238960720) (lf 83572884127876)) (node (lf 1405154423445192728) (lf 1026915279752036396) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103367511432038939215151126) (lf 1135039055815114842) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 990883186882166796) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 1080966174076698682) (lf 990906278237306916) (lf 1318945)) (node (lf 104466222547104) (lf 1080963973643976758) (lf 104466222547104) (lf 104466222547104)) (node (lf 8523604055) (lf 1022407285298987028) (lf 8523604055) (lf 8523604055)) (node (lf 139104127525053) (lf 8191147080333092323342) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 303109) (lf 3391803) (lf 8560145015501272629268) (lf 303109)) (node (lf 33538393350157) (lf 1026938371845161046) (lf 33538393350157) (lf 33538393350157)) (node (lf 12248998395249496195084) (lf 1144026463994544204) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13282128667113555558440) (lf 1130507971080994852) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918828891447050372) (lf 3506535) (lf 891800697484918816) (lf 918828891447050372)) (node (lf 483379) (lf 1135039056553410672) (lf 483379) (lf 483379)) (node (lf 132505178595533) (lf 131948912263252) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906480301) (lf 124809335324742) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797335) (lf 1035922481221517356) (lf 7010555469509138186272) (lf 2214797335)) (node (lf 103916399583387) (lf 8486511174787770613804) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571222) (lf 9298240002412830916708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958565) (lf 990899679556829196) (lf 958565) (lf 958565))) (node (node (lf 1351717) (lf 1008918473160097797) (lf 990906279042613296) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 9372080996614564446262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338129) (lf 999880487781253140) (lf 6510338129) (lf 6510338129)) (node (lf 1148555359906676926) (lf 6936651393026784149524) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 335879) (lf 3244363) (lf 828747003898298390) (lf 335879)) (node (lf 130304812884133) (lf 126452897726554) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 8855464088253328293964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 1130525563401519142) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435957261) (lf 3449251) (lf 855780696558911536) (lf 5435957261)) (node (lf 11363716799950966112276) (lf 8412535047308448284716) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8855446076609906966672) (lf 1144046255204073556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 990869992742436876) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458905) (lf 963870384875814966) (lf 7969849211738563002400) (lf 12416458905)) (node (lf 8389107757) (lf 7896044233139708969014) (lf 8389107757) (lf 8389107757)) (node (lf 15101272265) (lf 1022418279878557708) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 5903633721598635327502) (lf 17114783975) (lf 17114783975))) (node (node (lf 10847144904496058220550) (lf 1144026464464650316) (lf 8191291218610912624696) (lf 10847144904496058220550)) (node (lf 127007486189767) (lf 9371873833230728282170) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709890896033) (lf 1022439171270885398) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 999883789604470804) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384581) (lf 3473749) (lf 8191075027137100775446) (lf 1384581)) (node (lf 16040468623) (lf 1080987063388209157) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644899552838074382) (lf 8412679181188222074958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 1022421581366280248) (lf 1941707) (lf 1941707))) (node (node (lf 10134659219) (lf 3539327) (lf 936852086921494588) (lf 10134659219)) (node (lf 101717107957911) (lf 918828887621337132) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 9371981935014948159574) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367650955440) (lf 792718206208180236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 156134677839884) (lf 918836587491065914) (lf 8191102056431446442020) (lf 156134677839884)) (node (lf 2089151) (lf 9371873831031705026614) (lf 2089151) (lf 2089151)) (node (lf 69825498701915) (lf 1022405085873045518) (lf 69825498701915) (lf 69825498701915)) (node (lf 1108019664322756792) (lf 972862191437545486) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825541157) (lf 1144027563506122757) (lf 7674737355146901635140) (lf 3825541157)) (node (lf 5436416069) (lf 1008908577555562554) (lf 5436416069) (lf 5436416069)) (node (lf 59930430971973) (lf 124808529657936) (lf 59930430971973) (lf 59930430971973)) (node (lf 3490079) (lf 7674584206371291693076) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 7305757411287486660628) (lf 1204359)) (node (lf 1417387) (lf 131950321729620) (lf 1417387) (lf 1417387)) (node (lf 6107521091) (lf 9372080998813587701818) (lf 6107521091) (lf 6107521091)) (node (lf 128108608413863) (lf 1022435873407041568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3490145) (lf 8191237156723686408214) (lf 1155085)) (node (lf 16174686381) (lf 1144039658738401380) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092016033906830) (lf 9372026966613175435342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389501005) (lf 1022435875420307518) (lf 8389501005) (lf 8389501005))) (node (node (lf 5838921751) (lf 963864887183458348) (lf 999917874867585112) (lf 5838921751)) (node (lf 12416639129) (lf 1144008871808499756) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 8855464099248444571744) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 990893082486964236) (lf 2056419) (lf 2056419))) (node (node (lf 6509830169) (lf 1144016568389681157) (lf 990888686185218086) (lf 6509830169)) (node (lf 13356277955) (lf 8855446061760190873654) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 846758100450377748) (lf 140202833862863) (lf 140202833862863)) (node (lf 1139548160517701820) (lf 990895281644470286) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1351813) (lf 3522875) (lf 7674737328758622568468) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 1135024762163740677) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531337228) (lf 8855401037858544992332) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175145191) (lf 1022435873675477028) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961593089371192508422) (lf 3457387) (lf 999887088542007328) (lf 9961593089371192508422)) (node (lf 12282388643) (lf 1144046255808168048) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573265) (lf 1035951066443415636) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523751535) (lf 138003474939984) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825410069) (lf 1135001672419213317) (lf 7010591498306157215776) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 8486529189186280128556) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 9372026979807314968678) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 990910674673270796) (lf 16980549861) (lf 16980549861))) (node (node (lf 6778331173) (lf 1026932874152804428) (lf 1044956071641022512) (lf 6778331173)) (node (lf 125907840344261) (lf 918836584605384762) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332287299617) (lf 137999045279766) (lf 53332287299617) (lf 53332287299617)) (node (lf 8523751521) (lf 8191029990041315360788) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 335889) (lf 3490125) (lf 891797398681600022) (lf 335889)) (node (lf 8707709976289488486564) (lf 138546787336197) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 9371981929517390020684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 1130507971886301232) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3391869) (lf 972874286870757424) (lf 9731956877)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1080981565830021206) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 6936642381429482881036) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102264984453258) (lf 1080963973643681797) (lf 990899680899006496) (lf 102264984453258)) (node (lf 16980091053) (lf 8855274924974350483510) (lf 16980091053) (lf 16980091053)) (node (lf 1558312547588464722) (lf 1022424876948422668) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 16577781943) (lf 7010438366023221690382) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005875314855) (lf 963883575726948357) (lf 8191210156016643063868) (lf 127005875314855)) (node (lf 127008023044291) (lf 1026922976333430842) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714764448) (lf 124805576867876) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195149) (lf 7010483405318030360596) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646737) (lf 3408215) (lf 8191093041535610290198) (lf 1646737)) (node (lf 12819161231) (lf 1135030260326170720) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945543) (lf 9371909873022863589454) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958091) (lf 138003474743352) (lf 1958091) (lf 1958091))) (node (node (lf 10403111059) (lf 3342721) (lf 882809990904578110) (lf 10403111059)) (node (lf 135802102669463) (lf 8412634126500250615852) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974708232082422267924) (lf 1026943867054456922) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958515) (lf 936833394284298252) (lf 958515) (lf 958515))) (node (node (lf 6375612439) (lf 102263641767994) (lf 990893084097576996) (lf 6375612439)) (node (lf 12819341497) (lf 1026920777310175286) (lf 12819341497) (lf 12819341497)) (node (lf 6510338135) (lf 1022418280012775438) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 6493974567954688507918) (lf 1024123) (lf 1024123))) (node (node (lf 7046897705) (lf 117656670355540) (lf 8191291226307494019142) (lf 7046897705)) (node (lf 7047094345) (lf 1135009369000984634) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280612) (lf 124809469182046) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 7010510426915794632724) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 8191201126827155750932) (lf 1335435)) (node (lf 1532075) (lf 139646903238740) (lf 1532075) (lf 1532075)) (node (lf 13758980291) (lf 9371873843126332932172) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 1130525562998865952) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5167521805) (lf 3424613) (lf 999920073622405142) (lf 5167521805)) (node (lf 11879686313) (lf 1135033558861054054) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434513) (lf 1026938369496236116) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980517101) (lf 1022431477776384068) (lf 16980517101) (lf 16980517101))) (node (node (lf 118209782145171) (lf 94564040146951) (lf 6789140497428692369440) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 9371909854331165917228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110881943) (lf 9298194964217533874272) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 990895281510252556) (lf 1859763) (lf 1859763))) (node (node (lf 123156108083344) (lf 927853682484691020) (lf 990896382766727206) (lf 123156108083344)) (node (lf 14161633475) (lf 8855464076158700388406) (lf 14161633475) (lf 14161633475)) (node (lf 139653010940118) (lf 1022421578950361108) (lf 139653010940118) (lf 139653010940118)) (node (lf 8523735103) (lf 990900779202691086) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 188423) (lf 3260741) (lf 8191291198819703324692) (lf 188423)) (node (lf 97318390292621) (lf 1144031962157006934) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 1080976068271882316) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257833) (lf 1130525563267301412) (lf 15638257833) (lf 15638257833))) (node (node (lf 927820697673220230) (lf 3482023) (lf 120957286170660) (lf 927820697673220230)) (node (lf 837769598262853778) (lf 1144052852877934716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353741) (lf 1035953265466703956) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735119) (lf 138003475005528) (lf 8523735119) (lf 8523735119))) (node (node (lf 5973155865) (lf 1144008872278605868) (lf 8560118000500578123808) (lf 5973155865)) (node (lf 499771) (lf 8855473077860397006892) (lf 499771) (lf 499771)) (node (lf 103971162662587912732344344) (lf 1022395190134030348) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800631) (lf 693635716005134350) (lf 8523800631) (lf 8523800631))) (node (node (lf 8412490009117514285188) (lf 1080976068271767557) (lf 8191201146618365050936) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 8855355991966666555450) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212121) (lf 1022418280549646358) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162371) (lf 792718206745051156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3457359) (lf 999883789738688534) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 139646903238746) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 113255738146894) (lf 44535523106831) (lf 44535523106831)) (node (lf 909355) (lf 1022435874480783408) (lf 909355) (lf 909355))) (node (node (lf 10805715085) (lf 3506557) (lf 846777895350665272) (lf 10805715085)) (node (lf 65425170178103) (lf 7896044227642150830124) (lf 65425170178103) (lf 65425170178103)) (node (lf 6107619411) (lf 8486511197877514797142) (lf 6107619411) (lf 6107619411)) (node (lf 7583965233) (lf 8191020978444014092300) (lf 7583965233) (lf 7583965233))) (node (node (lf 102264984453258) (lf 1135007169977434117) (lf 990906277968871456) (lf 102264984453258)) (node (lf 69823216705591) (lf 8265060179407863906358) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553499295948) (lf 124809334849548) (lf 138553499295948) (lf 138553499295948)) (node (lf 16577667257) (lf 720660612304338958) (lf 16577667257) (lf 16577667257))) (node (node (lf 15503646887) (lf 1026933971449659397) (lf 1044956072446328892) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 1144016568389894202) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827491) (lf 124806919045176) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 990879888884105236) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7379454317793767374980) (lf 3178841) (lf 990888685111476246) (lf 7379454317793767374980)) (node (lf 1071953479747289230) (lf 1144037459715145824) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609573945487) (lf 1135020364117262414) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056395) (lf 1130511271226540092) (lf 2056395) (lf 2056395))) (node (node (lf 14161240211) (lf 138547525812229) (lf 999903581216423998) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 9371864818334892130348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 1144037459110920282) (lf 48934106587207) (lf 48934106587207)) (node (lf 811059) (lf 6051252709085342334988) (lf 811059) (lf 811059))) (node (node (lf 4228046863) (lf 1008908577555300357) (lf 7969840206738331500580) (lf 4228046863)) (node (lf 12819308705) (lf 1144014369366638646) (lf 12819308705) (lf 12819308705)) (node (lf 52232909938767) (lf 1022431474152505358) (lf 52232909938767) (lf 52232909938767)) (node (lf 2072827) (lf 990879888481452046) (lf 2072827) (lf 2072827))) (node (node (lf 15637749927) (lf 6040485895) (lf 990910679236673616) (lf 15637749927)) (node (lf 14564270279) (lf 8855446063959214129210) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644005) (lf 1130493677161185312) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457325) (lf 7010555462912068419604) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p36870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7437653458f022a5c54a86750aa24cbc99084c70dd94d0e0c787070e1e1dac325864d0eda0cec33a87b5053a1bb41c8835b268629a42a385c5096a172c2638a4919063b1a524ca4b149201fa641c5810b0a31ba534c35b0f062fec5338a6919ee01fc25c84c31906310c2c2925f882a1a5c92f53438eea1e0c2a8854d17f633dc0ae8cdca68321a427a533f94ce29a403f533d949629249905333930e26149905267a666192c31b831b0cea0ddc1c183130dda4cfc933933ca67f1a0433a80dd05014cf633a868104f94cee417881ca6730d7c5bb45458a8a1f4602f87d111094cd699a87cea66f220c99ac8cd10c54cce33a933187061ba2997ca95152e01fa996c70f0cea1c1c32086e907061daa995c0dd00fd4ca60a9807ea64f0a741c8532591221e0c60487811a664c941b08de8a64b341444893230f0234cc33a85891bf24c9468c85c106f21bb2992c19506f63752448c78302b5057639e858109be155c4488899106a23b4191865f0f45056e0ad815ca6471e0c6fa932302b700740ad4c758b0a31d2991c78302b94c8615482a700fd4c7e14b931d8d8e0a0298dc30705fe03dc0a28122a5971e0436892caa6331dec15983270aae4c5e41b883b11254c563c0874f0d921eaa97fc74525fd4ba697487aa90f3233c43c486191322182989c153040e4c46074807ea4af1df492b530f907620da986c8bf11594a963be835f25494c2e3be82b306ba0c7a984c3d90c394c1e91c88d4a60b137c2b58554a6071df42b88558a5531784954530181b602fa97fc11705d94bf61e2860ea5f71a7c3c952378d36028491b52f98a4e0c1a97bc783056a0d9419c52f5883a113a45ac40700fd1bf644588b50df94bce3e8805ea5e3233441252ef916a236442d52ed910e20a644a88288ff7137c28747cb8f961fea975c6a10dcd4ba638a8330a5cf1b1c37652e5916e199a971c6c30f51235e363827c8f8b1f1446b52c38f06087c96152e1843e1a1296bd2d710f122264728888a5bf01dc03d819ea5bb0f6490848978d8a1b9a3e4c7c9112d4b6e07b81288a671e0c1b487ae8a5b14cc389852ca5b31b1434252d7919e23a296ac425084600a2309c5e10c254b4e2f386cb07b21d5431152d1883a49e2967c7510f514b36795816923ad4b2e1b987aa9167222445986fd8aaa1bf433352c988664a7c42886fd0f9622cc33352c78f12199c46a88e511654b1614e86e8a5870d9c19a52159122485492652c185461ba295fc7c91121108646c888a883f108420f8028899f133c44552bd804a05621cfc093073e03fc01452bb8c4e184295cd2ad11d14ade2f485eb00514ad646e8855917e2152910c55d24414ace347849d0822028421952798d5e49e2958c5e50e6e1a9430252af843e0a0294cd29911c54ab646788aaa5570d5c92952a9878a184a43dc8ad117e21ea953c667111e22fc45b52a585660c7a951c14702414a8626b850ca53f155494ec4331112239442851b98dbe1b648dc529b91124a6647288d4a52f1b340f052958d9a49a2949c30f00be209c3e8c8bd0fa14a461cb83dca51f00dc0fc81a5038102a6019824901514a3607a80f30e45022604482210d09044e01a8112a4231d5c908528b8e2a1c8429552898a2a147439152878b6a1b7c2545285806a052c03f46198bce18643425283834a06f2940c1a5037d49fe025839b083a0f6a1f6d14b07da455293ec1fb03f2095a93dc6a70d42193a93cc78304321a1293bc04903fa01fa086c0f10296043293ac3fd08ee1342939c04b080201fa938c24d24d549be078810ca4db49ac05586af04ad49ae01980a88fe7234c3f9526580924992934c1f9009206940f05267809207f4932c1e1002601fa421c8d11085498e3c0874724b1498625d807ea4bf1ddc92d85590642222437b925d8f9623543c4525b8eee20b441a87cb0f92235444885570ab21bd432a8788a4b31b441b787aaa4af0c94380855aa4ab086412e8257066e021407080aa8f8f06e41a487c6a4a71dfc35287370f25494618c831b00fd493e189836b071949363bc873f06c61e8a925c40b00fd492639487790e7a135c923d2470f1223543e5882d11820c7c3318702a48f194c32b8703063e491646288cf1061490e0778110a4831de41b08d29244a1e8a3e3c3ad0e5a02842ef85fb113e1f1c91fc7fd10a6489c3328434a47b01cc2a9523b89ae14e4286523991ca20b2267c7c511cd13262648077099d48de24d8411086548d63c1821906a20cd2913c69b244d488e2ef872f0d2a488a919c10b09e948c63558560a45f1794301522b8eb21c8a910c6ab0f2d2a6e69b92210f6a34d43bf87330f2619c435286ad24561f2c4168b3f0efe34a454d8c0c9a531de41b0834304220c8a54dca9b06ce0cc254dccc7167e34a454d82bb057a070c088922d869206e40858fe8a4571dfc39987930d4a34a42ef86ad167e1aac62a86871136331c1d681b90e5a17ea914c4050ed1488669b922106c248a2910cd37244248a660687b506a634d2912c8e7105f2364417522186761de4910882d0f961f840ca9224a44f028411d522582d6042c6635223837217ea910c33b055e0c8290fc77b243b13642aa521b872e0fec39a83bca4331dec191521791ca238a90ac7c911d9484e050816ca423179c36681df0c45483e3a987b0a41b15cc20883c508d1) (ReplayFast.packedGroup 6 0x49744594a11927e1ed449149fd92ea244c4d18a1f142227f41a282110d76104c9634da38e4e1a4401a80370072177c3ba83ad0bea368c719889f119e236c16587889b6f1aec30747cf919a1f3c02f4dad89524cd402f4d85913e233c46d4d63828a01fa25cc4b926912a466b681731b6e149c6fc48c39b36230c3b64a2d8aa201fa461c14f14590b9635e874325fa22a4172859b91b2230c38144b98032358c4c38a910dca166c25c8e090e1e1c1c928876c89731c3c3838a910032261c6b1859b0eda1c9c31b85ed0f021dd43c180e7098e12e426183c10abe3afc7528e1b0b72361427583ad188a312c5dc873b06262d7c157834106be491a6c2c7811952318465e85850b423b1a218c411086120961a08aec8b37166c07384c701ba12e4261855f104a3b1c6c2817b1c3520963c085a08b371d9c37286370c9a1a0433a859b1c5639b238dcaa70f6a29b22cdc6d50b36157c2f683c11c1201fc0958151028e05343c0871b0e1e38f43da8ea51b9a398c73b8e1b1b5a00c401f81f301a220941818e4d16fe393e1d592929c7b3a947318e771c3636b40688e4f104b07cc1468807119a209418782d7059249a471e4e4f8e361c3c1818e4d16be0eb45ba4e4d9c9a37341708e769c131a0433a8e2a8b371a0433a84af1c5601fc2a68e090f02166c2b18ec69c131e04704857f8afe15ac2b6856f18ed15fe7278c870afe3392727c5810b0a31b2704c7811c1233fc70fcc790b16334a704c7810aea336c2b98c808aeb15d42bc8c6a9ac7261c31b864d152219d414e86ed1ac61c3c383876d0cea1a043c08e2b1cda382438c867f0f060dac70f827f03c2009c00f802324ce0f740b085a125463b0a70fc70f0e0e1db473687810daa037413b807f025615340a881470b3e3a1c73c8e671ba2387c72781f301a20b84978c28d25930c3c95cd2f1100d3a1e74384af0abe4ae42d98e1aa5731e04693928599fa16046714ec39d8614d474352679cda12e403f854d0b3e0f7c24b4ec38f0216846fc4e6d8aa238e6263807e9c570114024827e9c131c3c383876d0d0219d41c8815101ce01fc02282809ac719d414e86ed1522358c704835b0d0219d414080dd24a138261ad87810e361c3c3c1804700922afc4ca830706be25926b1c9870ece19d414e86ed0c6e193431280190bda2a44340831b0626358c715925124ee3822715c6750dda1a04071825b04b20ddc6ffd28f04f9358e2f681c51bfe01fc0738d629bff1e0c4ca8e2b1275358e2f681c50bbe1e043ba87190e1e01fc07184c70972358c1f08ec31c7204546ff8b411cda2d22761c7811bfe2ca45a485851609358e38c870f1ac6045471c85690a563a1a71cc3090f021dd43c18ec31bff37fc715c33d037238ac1bb8e2e9bff1e0c60081b91c7216e46ff525f8e761d0c5d74ec395d62d0456a8b490e7e0acc35d87a31c7f0bac474881f919e207a6b1c7810e321c3c92f85310b3638fc7338ec31c3e358c11685b91665497e38c870f0ad214bc7434e8d8e5e3a2e46788c50e05204646c88109107233444147d991a21f62743c78118ea344c64c857f19e931d67438c7519b13a1e2c0858b18fd39b639d86bb0a6239b42974e7f8e761aec24984911cdb15a41e187a32572183a72ac7410a1a21ec30747d791a61f5a6cdc151145b039403f49878cea4b1200cca910e2e1c3c33a87071cda261c32086e90dce180c3b58605040e03a401c807f0032081c15181bc930f2a4433a8a2d130e081c32686e895231c3c33a87070c961b9c534c4090ed1261e14e8a2d1cda497c34086750f061bb437486370ece2a44534898701c6096c9964987930e49441a08984930f0d044c34a698d0219d4743831314d249946cd8e09808a09fa6cdce8724a24a1401c8d9b1cfe13bc5064a698f02039c263838f1c1229a42dc8d1a952312643c087750d021e0c6998d0518122a3c5488d2b00fe1aec07184c70972130c12d8d19191a314459d81c50ade105434d8211067a38ac964822d1ca9320e073807e945b4c9492f8e6d0e0e1c3c3b5864d0c961db46418a2d151e2a449904a2d8f020aa499e932f0f6a4cfc2a38e8b0b7e3a342c08a2f145a01fa641d25f1cda1c1c387876b0c9a192c33a86ed24ce320c0c78392a4cf2a3c548926700fd4c9692f8e6d0e0e1c3c3b5864d0c960cfc33a8783130e2614999807f0dda499e07383929cdb499c3208e6ca4cf1c3c383876902a61daa736d25f0cea499c376932506361c3c383876d029a0a8c03680790f060714736932d86820d2c57253258cea497c93386ed00da01e438787830e0e302418d876d029a0a8c59d81c5067a39b67158e6d0592366a933c31b0e1e1c1c3b5876d0dca05441c9525f8f021c3c383932d264a499c3b5876d0c6e497c9a185510a9a05449a486e5268a1ed467b8cdd0b02387c70d859b095e157a9a2c70f0e0e1db40a887811a5a4d2c1ad8390a687497c933932d264a19d49a38c838e0e1c3c3b5864b0c9a1db464180e7098e130c2af8e1a94d31ed45344c838f024cbc52487b5267e151c2e885c51c3e12d4641525f831e1c1c38792670ed618dc325864d0eda4cb4992833b0f021e0c9a18d07181634b49a28d1b0b664d24372839106b64d2c99784b90986323c92f8c52a6971e0c3c08c0b06761dd42a68ceb198a135c3a08729055e491a9a4c675268f)) (q (ReplayFast.packedGroup 6 0x2324381484f918e1c0a3eac8c10e05199e45d86668fa722e4333441b909e106a02fc7d500bd1f363e9805e8f871f3402f400d8f8600323e0c7c1001920de41b883b11de1e8a95dc6b50bc24aea9b4c58906c20c8438087790646199437d865f0f46239c445c8d91116155218fc77d063d0c9e3be832686431df419043258efa0c923d1c7790f4515663bd85588aab1dec2aa45578ef6155a2adc77b0ab517de2ef85f68bf3177c2fc45fb8bbe17ea3e3c69b0f8d4d4e0259352a69f01149a752a3808e4a8a965c781259522ce3c088b2a603011498048ab8bce22aa73bc4af1ced1196350846480331dfc00c531f842e4c7a97dc77f25f54b8e3c092e28a671b4429952cf8f024b3a94bc049252d02a607080a8a523012c94852db808e4b6a910c77f24414a060fc9280821b00d4086526f806a49ba9b3c08524e149663c0925883c301240f043df80960f7a1f1c04b07c50f7602583dc87b7012c1ed43e180960f823d6c7810f591eae3c087aa8f5f1e043d747a98f021ea23d8c7810f61483e3c0920e837f00dc0df43398f060ce23cac77f0f2902be01980ae815700cc05543a18bd20e82088c0350221188e2f38622a48700d49214123808e048a092c047024904a60238128824f011c09340bf808a02fa056c033015902c601980b0821f00d40874121808e0482302c5e50c09181e2f286068c43179c310461f8bce187a30ec5e70c3906f601b81bc838b00dc0e241c1806e07020e1c03703850eee01c83ba877300e41dc43bf80720efa1dec03907790f0601c83c086631e0c19843338f060cca19ac78306690cde3c183368c13179430447978efe1e5a3c9c77f0f251e463bf8790a6af01149ab53098eee4c2225cc69d097138f63518e3ca43700e490d5365868a4d92977c46f25de199a9b2d25b24311efe3df800ca6c703549b0c3e91b59023e0478684873b0f7c2f4839d0e454d7e33e822504461c8c9aec4e509ce00a29adc4730b82132a9acc6bb0c214d5e06e8475269d4d5610b80dd01c609fc9348258a6a70e6c1ee53518e121c443b4534f811e02fa922c5e703be49129a6c7350c821da29a5c695037208d29a4c57d0b1233f2984c77b0ef2344a905c74b0d8a179c31b93088ee71dcc18bc04b0a590c5618b8314a32b482c8ca85f323e5180e39a92290c054d1e3a5852f0e161db23b9c74b0a5a14bc1ce83dc8ee31dc43828772a68b28b42ee53439e5240ac0b19150945b153c516533d82c63bea932c147028a1db2812c54d0a613d1e2a885da9cef1b1420e8492942315342964315862a01fa4f0d04502c63ce24d8c74d0c9a0c543b54917a24e3f84164913c918b3d1c813845f204922de0238049060d22b600a801702b1119636284af0dd90186038806f00c2003c035806d1cee1b1c42d829d0dda18dc932933d00e201bc030800f00d601b414e86c70dda216c31b92650c4a498c73b8777007212e44628699122e26c44c2895315062a54108835f0e864a942f086bb106620dc45f883b0f6a22b445b88ef14ce36dc33387a3096a11944f049b190b6189439385df0d321ddc4d8491780e201bc030800f00d601b414e86c70dda216c31b92651c7a4d0a471d21711352316038806f00c2003c035806d053a1b1c376885b0c6e499431292631c7a39dc3bb892f121224fc39585e1055e1cec35d934312060d7c9a288dd11b6235445f88cf11ca22b446288e31b6e1c0c3d183c30a1213542b48a11122e151c3a5852aa68b00e425c932d124d4d0e189836b2685499614e86c7043e0d9c140827d24ca0c4c1c8819f096a02fa9a1c35907154cf6019803706764cf41a0834b12114cf6151825e905b04dc94947cb8f9620b299ac70b0a321db2999c5df1136203c2fb82cd0c4a0c243b5532d8e4e1a443c4c7770f114c962f39244a5971d1c45952c78e8e4b2a933c8150fff22fc3ff525d882a487a923c6c5096a1252922c6370e9222aa90ec6c5096a1bb2817c6370d821ba2796c4df0b02155a42fc8bf10bd3b0e8178f2d02c6455275fd0a91d4b058c7794e878a2e1c8a73bc85b0c6e2a7c312803909722a3c3638e3d12720a749318abb03721aec39d87790d2a177c39785f71136239441688a71cee18440e3827d041a087c4c982af067a0c9273cc5d1033d39de1b5836712c2264c733c211067a4a92726c2cd1143228445f88149c7b00cc01b8297042e0962719c89f119e1ff2704c6790dd937367bc82c91e81368e922870294ef164c2ed49fd837238a24f5c26304d60ce24ddc6c5096a1b9a4c3c31306ca0bfa459c6c30f5522ae360861e90bb1d2c2a3876890b71b1c962477586261d343b544b98bca12e237ec8ab119e217225cc7350c82180a00cc4b9006600dc4c386370c4a00643c087750d0219d43c1934909321b9412c88b3097e12bc37e878114221a444dd46fd8bbe296455d8993153e24e453b89eb04221cec35d86950ade105437e88d910b622a423586110166071c13f48b38c6e177c3c087750f0622cc34989fd14b22aec4c98a9f1272104c10886bb0cce22dc45f888f1b4612d44f58a1b0b0a48726d1c41314ee15bc90e8a1a93fb1a4c31285df0f021dd43c187271b4627f24ddc7270bbe1dd41a589b183721e246c285f6933b22fc45048b3939e26ec4b789c7121a26ac35d82110d221c9c1a287b5136212d44ce8585082a) (q (ReplayFast.packedGroup 6 0x4df69be926ca78312b42ae85d8a3ef4b6c0aa915b81e20442430c8e708db108493642c1858247dc9db8ba516d61af403c85e1277e15445c383e10ee21d041e2858d0c4a193c46c8735115e4ab43b6886111d21d1c5d687a303363d1c8ad849902f211b29d8c33b06a64ec29dbc569250747dc1608079174a4efc2a88b870ee2193c39a876d0e8e2eb45c7928317564edc5bd53a9a5361e22941c6bb0e824a0c95f88ed27514ede35d87410e52066c45d92bf11be23b43d1835b276e0e34149833b15a64d6e34c8788a3ef4f045c38b9727220b045d2935b23ee1d049c8931b175a1aec3da8bab0e664f1c474886d250e1a943558b9f16ca2dec1d6853909ae1cb427853c78d761d049d4d3a90f4547ee3da8bab2722227494386ab16c947de5c38b9700e62e945b583e109a20f148fb85bb0b6a456c0a891faa78b0e8c1d68b9f0d4a48ba194c33b06b60834194921916ad4f0e39b922ea7830b049dfc74b00f215343b893610ed94ec69b48b56a5071cdc35292830f214ebe3558790a757022c9805379811602fa160d3ab274e2eb416088cf8b122e3a160cb8f174a4eac9d38bad0d76233c1608b870e82137c9bc93af17561ccc9d493b0a75f1b4c26f8741274e2eb435d895d12b24ed49db87a311ce4ebc21083c327162d949dec4ad083a12329dbc35b06c20e2c5ab833b06a22b4c34c872b27671e2494d88baa6f32e1c26f8ba516d60f1420a93b30aa922663a387a885831dec4678ba50bc24de43a58547175a2dec3b8936b0eda1cec26c862507861c943998735117e2eac5cf88a90d2222643e282c10b354ec63d188e708424a1c355938916c94eae5d293ab170e1d042b488cf27621b4c2cb8bad171e1aec9db93bb8f464ee6473842111754ede4ac895d276a0d6c1b0839116ae171c0ce821f0ee201fc0ff827ca7632e949d593b0a75f1d0447593af11d14ed614d829900fd4ece3a0888f111a4ebe9868879275e22fa9d8cb8716d60f1435e87410ad22e3c26f84150aaa223c446930d10f2183c9d7c50d0c4a4eb629b8770a75715a44678ba50bc24de43a58547175a2e3c5bd87710eda1de439d84d90c4a1c94399873517562e7c9b78691111e223495f899d1d16237c160c5f705821e22467d35b119d2276209889ca74318941e188bea72b1b4496748cf972e4e445d293a3272a2eac98d8733175a1aec39d88cf250e1a1c35286ab173e4e845b253a98e6625744ac835b06c22d5c10f835307160e3419882990e2a230a9d3c36f274b1b443d75395974a2dac35e8b9727224e545c383e1078a2e1c5cb8b7b0aa614e48fd53a38f6a498c5d65395919e1d2c5d686d10f51484e0ca9212a6b74d6c5cb939524c6167a9ccc35327314e865c38b9716f6154c29c84d70ee218941d6872d273f17d49cec4f1273721c44515399a4822d5a9cbd26d111a21b427883ad173e1a942b08790a72b2e942cc8bad0d76233a9adcb97174a2dac35e9263175a168c467cba50e764e443da8bab0e964e045bd935b0f460d6c1b08b5706a6494c9bf838a8937126c46753938ea249629c8c5690afa15dc2bd8bad170e4e345b552a78d2e1ddc20992a727154e3e3558792a71b1b3c967535b91d626749ad538b89be4e262098554a70f1b3c2cb87a8a70b07cc9495383840207129c0c7330ed54dfe104864e854310542aa429f85420a7c03f537d89e24dee436888ca6f31d442ca85470f524dac9a386cf26ef0f740128120a6eb03dc09053738d2a17da9b8c4130ab14dbe2c98b6b24ba2e3a9b6c7cd10160a3a9b5c52d0a56139c09053658c4a17d29b1c20926c31cd4327535b8e664a1c3b586870d4a1aac3128b9f16ca4d663969355875a17d299ac0e5033d4cce2c7858d175a2dac98dc74726331b3c3d453058cde19a43a085e10c1e23641e1848d16d5123e33b848ea5fb0e5c1ef52e9911a155a972c13b25254a7e3df87c2a50f1e4c1a9835716ae490456952838aba2d945bd8b8f24db104c90f52578e5e4cca172c5e105c939fe3bc8e7ea4ab010c9b1520d80864d82812c77b253d3cb63c192549d4b08449b24295852a4d5272ac5e11ca92a465488dd49cdb13147364db78826495a4f5c35d2631261e45b931a82bb1df40ae48f7806e4a0a472c03324d9180e2f2860291b31d0497e48d38f024ba2468c3f5250d233e35e920c919b10e49ad48cb8bc24d62464c7132669231e3c189ea9183059475248bf8bc236da45ec2b5130d22ee3bc8f2c914f1d2c812489d8ef64c12191c77d064517d62ef85f48c1f178430741bb805e06ea1d8c03107610ebe01883ae876700c41d940a38056028a08cc03f023102de01e80b6839f01040e741d1808207420e6c04103990f2602183c88797010c1e543c780860f1a308c5e10c211f8e46c87e290d72364435489991b222723eac8e50fa921d647288a69093239443a481b91ca206a3f5c8e50fd520fe45e883e901322f44044847917a21223e0c8cd0f8120ee4668846903320ec40c48039076200a3f8c83b0fe11fa641d87e890fb226443e4871913221c242bc89910ad1fbe44c87ee8fcf22643f3489f917e4b92409c8cf102521b6467886c90cf233c44f48399072219a458c83911ed213641c884c912b2254458480b912a202a3fcc8950ff11fd644a87f4907b234c41e47bf91a21efa3fbc8d10fed1c0e46587029173) (ReplayFast.packedGroup 6 0x1b343aa85e712ba2564311820f03b61c849ae8b7b044249744478893133a4c3c16087930d0a0cec1cf936906722d5a4adc0b50d9a151c3aa87690c662e7c2ef876d0d7e10543bd895d12ae256c4ac86910e4e49449f5831b276a03041c793db0f3a4a1c70683c30c2e09f4141820d01664bba706c6cd0eaa179c31181db251e4d741078e0d1d323a4c72b8e2f07d604f40f69282a50f088405c828091e302d42a387550ed218cc3128595175a1afc20a8569250e2eac5cf8595175a15a4478528786ce2d5c9ea83410df215545d2d31726d123c65bd925d111e224c4ce930f05824ec43c94629907a0ec224dc36f26290b0639693e8841f1c8c29880f9278102d65c7936f016a083c2c18589170e4e345d6420f8582126c5c780b509661dec2d3936f174a178498d854f26662eb42e98b870d761cec9cc87850e66157445d8b65111e4a1c209930d0f7a19a433786870d4a1ab498288f1091a227c5cf8ad30c521fdc1e1820f039a184a9ccd31b175a2e3c9dc8baa816b2dac20a8587174a1af49cc8b870e820f1426f80b5175a22ec447888d257e217c43c88ed08de144c0bf87a2a733126c160854f0b0e4dbc03d874b26d62dec20087690e4a1ccc92e8bab257e4f2c46f91fb869a1e2224dcb8f0ef6126c5cb939126de0b045d285e126362eb435d873b0f6a2eac39992870d0e1a9435586ad173e2d94569841327324ccc5c384df23f6223c44692bf113e23b410887a316ae0d6c9ef82ab1d194cce03d874b0a960f349b5449b971e2e5c5d28b6b0d7a4e44a008b870e824ccc5d687b517561ccc94391fb0d56223c5b2885f09354cce9c89401170e4dbc3a387ad26664e8c5d58b7b0e664fc2a00d36f058201ec3a5854b26d610043b491938e66464a9ffc6a50e6e1e429f6c3ff08021da29f4c6870d5617d41d68b64a7971a1c3488b9f0c07191c301536f974a4f2c5d6873b0d7615a49b793ff0b262e3c5c393e917561ccc45d92bf11da1e8c1b08b5706a64a1c910925327d94fa62c98b87171e15a49dcc72b0e761aec9dc833b27b619549d953b98bc21aec39d84df0e564fec5ab877928023a2c15593b927d21e8a953d38b254e4afc10688ed06620d6c3d143b78d4e0edc9175401911a22ea9ffcba527962eb439d86bb05822e5c9fe859f0f6a2eac39985690a961da45c786250c8e4a1c5cf86870d561ab43978b6515a6104c0dc85f7113622242ac53fd8e96167a9b7d3cb26de16929fdc77906c20abc3d193f78b36239a9b7c2c127962e945d686bb0e7616842a78b6b0ef215a42f0874b171e10545bd84d926de2eac399925d0ed2223495f864711da2e7c3d1872d06b60d847458b5705560d4c9ef536f971e15a439493db0e562e3c3bc856926de136444692bf1d1623b415582af0f462d5c9f4c35b27bd4f2e5d293cb0b2a4fa45c353f5a57e22e29e1c6a527854f2e9c98b87172e15a416087470b3a1b3c3d58b8f27462eac39993cb16f64fc626f853906ee4fbe9298793173e1aac3968b6527a70eb49be53cb8e664e049e4c40d0ed94cce5d28b6b078a1af45bd853909ae3954312938123274e8c5d5446da72a4f22160c46d27a64ccc8c993d30582151c9e593f0a7cf03dc9e0c145024111b68c993d305822e949fa8b8727de2eb49fb8b8f27f62eac4ae8959063649449f593e727822dec473846d16c94fee4ae8959063649449f584b727ce1cac2ed88e90a6e21b45bd93f989ae48ca9fbcba527ea2e1c9e982c116d60f841e2831b16f6044c085903aa7eb464c9e982c112ba25642a393f124a24fac9f9c4b70bb54fc63a58773028a04849b593c7804a0f728c9cb9727224f4c1608ba5278e2e1c3a093ef175a1aec3da8bab0e660c6c18c92870d4a1ab45cf8ad3038a2dec2a981b90a72464a9f7d3d3274d4f1e9c893d305824e545d687b517564f1c5c753ed8d5a2d945cf8ad30f8e2dea9e3c733174a1cec35d874b278d4fae0ce9250a7d315a42cb8b8f016a2daa445c20b0c9d02d635e85e10e820f140d188d90c4a137c3a380b517561ccc3b485370a1a2dec43b842124b902d64ab895b016a2dea0d1c41509be222c45440b5878a1af420a84df0ef61d042f08729243e223c446885f261a21e4745846f08d22364309850d016a0fdc0f581a30a7a1f343fc81cca7cb137c29b850d16f621dc210921ea7bb0a04141821d03c14f4e5d282c127a64f745c3856912ba256418d925124c62eb49f28b8f27724f9e35d874112ba25643d1835b06c22d5c36993b501764aba9f2d3d305824f7493185a4a7c7202c3e653dd8ad2164c2ca8b6b175a4f745c753e18296043a9efc21f06614f762a3874b06362e9439d86bd12ba25649288319033a4f745d58733250e1da4352864ea7bb105439d86bd0e564f6c4ae8959276a4f541c753db86764f5c5ab835115a61a649ecd3a90ab14f5e1b0883726d14f561ad83670f462d5c4738341105e4da29e9c2c106364f3c5cb82c127a64e8c5d585530b3e1ccc16086cf0e8e1eac3b4820b0c9e0ddc92953d38ad22e942cc874b175a2e3c35d873b0f6a2eac39993c786324a1c35286ab16ca4f1c3278768a78f1ccc29b876716f6136439893c6a7a306e492b53cfa4c616829e6d28d021d4ede06892838f9a202c14642c185824edc94193cb26674ccc5c353cba71a4f264678baca6ab1a4c9aa53c7a78a)))) (q (q (ReplayFast.packedGroup 6 0x4e446878d3b19e20d8c39f811709be22ec44692bf103e21e44768513249a0f0c35986bb1a6a0ab497f81c70e92188a9c8d41f24c64c242b185bf016a50a46888cd7055a1caca1994190e7e50c49c887491a1150ce46d88e9285950c635d940d11d24932a14d263283e4c2405a94312851188639a8620a8634fc42ab92bf285f237c476942da49a19448fd542999e6137c3a28557111a4afc46f9416a83f498c2b185bf016a164ca0f8d111a1e31f4a0d88e911ce204c3e29428a8570d9c149838ea72350347458d090bbe4e446815429a85232ba8fdc72b23f550a6394874b055a0d340858789059e1a441848d03284f1cd43b6541f8ac6164c93180b5283e34ec64a941b082a509647384210ab150861a3925b26d1507e2b1859324c616fc05a941f0dea1364a1092bf18ca508e20a8558a843237c4768ccf249a19448fd541fa61202d42ab888d257e237c3a586f3282d507669b82ad0e565032a0dc6bf24991bce379873f0e8634dc1a687890d2234c49c8c7352721506626b8caea82f0ab43958e8b0ca647eaa0ac117078a144a90ac141024127ae4f585570cbe48529fbc4d90e7e0ab439894130aaa197433093f72499504e39f888d257e3a2c47686592499504634c8afaa81f0d2c3c4540d8bc21d0c745540b86ba3052a04c35d05660d1c190530b84220d14985540782524b6c07c8332a80b1f5446a540385664bfaa00c66327e94fee341825aa7e3137c26c8ca28ff7045c3a287faa7df496c19053d5828e049a9e5c34d067e304a9e2c8190e054ec603a8079033d234e334867111a54df6382870d0f5619e4198536f8da2087c4695359869a0d245a252b9a5720a3a999c07309a54b5e195815aa4f3050c09048f1869a4a1a467c6a90c11227615783248a1b1b4c342446d84320cc2161c08724d5083e0a7807e816b02d410782c1175a0b0c2c7846d170d0b0e16180b5041e2e3c96b82c1175a179c2868b6b0d964f2c93c8b868a1b2dec39a8b9f0d22177c392870d0ef21afc20a88f124b90b0e05a820f05822eb446782c31756227405a820f171e4ccc3658b7b0e92256c5b284d924da223c446899d10f24d643b493c50c3a14dc2a383c326fa2e1c379850ca6670b045d68b6b16f61d244ad8b6524ba13644478893133a4c3c9ac87690a6e4ec49f742c385862e3a278c74927a90b0e05a889d041e0b0c5b593fb170e2dec1608bad0e7a1b2c3a483d10ef213649b78b9f0bbe1a449998b6524da13c44478537133a4fc2999c95d12b212b420e848d07864ccc29b876d27d6176a999c7290a1a21dc43587c526654fee3a4854707b21db418d936a85872dec1608bad0ef21364394925d111e223495f899d10da237c9f885370a8e2e1c39e936f173e177c34882c31d154fc63a483d112ba25643b4876d26b24fac9288b650982176a9f4c8df27cb1f9c0b653db87b212329e5c6cb0e161c141ec861d0ec214aa9acc63326b21a4c5cf53918c661da244ecb97171e02d410782c1175a2dec3da8bab0e664e4426c889d16ca104c936888f1126215498793b124a61e4c9f78b9f0d0e16d41d6842ca54f1c8c8c9c39907710b063a786c90f51083e05a820f05821b2c2b485e723262e5c2cb8593175a2e3c5c392d724f3137c39e87250e1a1cd45bd8b9f0bbe1a449e593fb16ae49e45b2841327b64a9a93cc73d09be4fec5ab841d24f22b4c1a593b2a7971de432e921f111a4afc74588df055e1e245ab833b260b0d9c9ef52d78e662eaa41dc7311d15143e96b850e865320ec43142c1816a083c9828bab0652165c2c98bad171e2e1c5bd874905814d66312863326b22e7a160c5691176224c987888d10f2223c4ce873d09be4ec431087950f262e7c2df82c1272f18943b44329816a083c9828bab16f60ca49cb44f1875a1a4c39684d709e221bc434899d109217d42868625078618729cbc569175a22745b280b50e92083c3658b8f0b3e49b41ec888f112618744ce930f0c4a18cc9d88b9f05821e4a44ec6ab0f262e3c9d884d927950ca65bd8b97260a2eac36585690bce1d3c98a8599170e2e3c26f853927de0ca45b2889d111a21e49cb86f30e5a14345cf83c327ab18cc74c539796ca2dec9cb8b8e86531dfc20e86ab0d0a0ca49e5c83527734afc2ab5305a60a15a45c78593170e165c5d6873d16f64dbc5cf86910e52137c1a693a38f124e6646a88890aad4dbe394874909be1ddc3198e990c421da41e188770a6e4f9443587c50caa1984999c2c30b354c169d18b96a5df0654943c10b02d53a66366861c9d271ccc3a486330d4a494c9c0860506ae0c6472bc1a9037938be085834d09f21e2443888de85871ca427a82c30f1118863a486330ed21dac29b83190a1a0f0c30e86210cd24a5c0d2860489370e5c1ed420f816a083c24d85a49c1b21f445c495b8aba4eba1e8c54f0c7a1da2107d3cf016a1d542a3820f00f601f41e8863d0ed2188430e870b252e14c40118120841f2dac9e78595175a1afc5c784150ef615a4107870d0e4a1ccc39a8b7b17562e7c90f86910bbe23c644792bf113e237c106878906760d045ab839f86ce0cc2107d3cf0a8e2dac2ca8bad0d7e02d43aa8b8f082a15a43b4876d0c4a18cc5cf86cd11e2256c5d5820f0786185c5bd925d111e224c4ce885f261e0b04237879301660cec1429369043e2d5a107c77f016a) (ReplayFast.packedGroup 6 0xee2a4ec08501550f561ea914f07e245241f5914b072e0f94a4e83b8a51b4a34088549d87aa453c1f8914907ea52da1eac3e502a6053489b8fd70a9a52f4a4e914d07d20fbc1fb914b2292455497e83d5077a1804a5f54b385c206840e8549d829a051c83494bd29863f5c0a9913707ca52cc8a583e722925274a59914b07ce52d48a454c387da52ce23b94b2a97b15341f294bb229a52f48a483f307ce45548a583e100e618dc26894c18b964542a5ec54d029a3f5c0a9913707ca126c1f694bd293b5274a5fc2c9224552f62a694b729770f941f483ef2296126c8a454b9872e0ee2a5bd14d296b10fc8a854b388f6454c0c08f7ca9630f948aa83ed07e60f4c1dc9148816f1b941c84081810202daa56d1530b9610fc8a483e7229611ec7be94b1028e52b2a58cf7d22a60f942a994af8a4252b60c09068a9571d9c1c854a98bfa0ef2a53c08301ae02faa52c71f0e220c0aa51c08701c602aaa50c2010381527e3a682fe916b00e445a400ba5e6017c3ee884d0232002c1e3549d8c020f02a4dc4df09ae32c2253c02d006200bc7f644a389460164253549985e6049aa4bc4df09ae32caa4ad35d0a5d38be3958e2ea5fb0fec97e5493848e06fa915c783056a48aaa48c14d0225523e10c8334a91b05442a98077033d522e6678c591a621f1c5a3548986a651ac10c870d066d0ac6050817083630ac40d882d2a90f188469b5461857a0cda9fcc53927f1515e26b84f4a87b037c058542f8286049a97bc21f25ed501e04281588f17022c0ac46f381ae02c21cfc39f0de650bc2ae8c3f195e170c9318d1106a6494c681878b280e0ad41b2944f2879501e66b8353016a0d8c08b83672856501c593834921151e2e1cf86f306a6494c681942f0aba30fc65792631a221de42c98c7d0d7e1044a2b88eb249a518405a870d0f160d94a34944f0446070aa2bcc3f06a6494c68183ad0d261cb42ef899d10aa227c2fd8435035e08a43c5946b164d50bea2b86f3873e343c9318d11285e158c2df85c30de6237446a930d242e521c66b873d29161d34a44548b8f461aec684944d8e925132a43c5930eb231f435f948729131e7418988bd0ee2071c0ef862511963422a43c7a30e765134684548590260b3aa41c10b059d5206156940c9e5b0ce415e81288f1730fc529870d0f163cb4a1ec7c7164d1bce687943d0de551fe1a7935b8e524d6aa1cc693287151f610f8338a8f7104c21a547991121f82a3bcd1703722cc29b7c0ff09d200840ac437386e64dbaa3ac7330ed151ce35683550f2551c60ef8306a8db03dc09142eb822e0baaa33c67906714e5e15a8722a6e716d421652ef8a6e4e5a441c1af074618221cfd26311060e7c97785c30aba4dcc447888d1126215443687e9261e519ca36833b06ae4da45748bdb177e0284085816ea8db224c987888d10da223c42a815b24a64fdca36546f8e6651aaa36cbdb177e301c26c841328d9519e0ad8ccf18b21364209946f06760d5ca33546fa4a634c4a36c72d0d260eb427c8435012e05a475f546b8d5a517e1ab8792a5df0e7c977945f0aae156437c84d90cba2f6c19f93d6a5df0e7c449930f0fd248c419d835728ce4da45ff92ef17b5519e60a8b4728cb0abc1088324a7ef0cfc9b4439fa8ae15749b9835324a6223495f88ed28ca519c9f8939106a619c4a3480b5249a19641cf873f0ef60aac74593f70e5e3302a34c2b506ca0cc2a33c35324a6519495f88ed0b2651843869304a8c30d4c929877f0f26518435680b528362c0c6328c8b0f8e3072a32c88d10da333c6988c5909b21cb41d69463821613e2a30c2b506ca1d6445b8333066208949af801102b1517ea1d8ccea8bb1b2c3aa83d90c39516e1a99459856a0d949ef545786a648c69189390a8ab06e439785f6a7231ccc3c9488391064e42a29c665064d50de3da8cb8a723158c9b9d4370b264fc42ab4883a4c64dcc2b185bf2722224c98792bf11be1d34189876d0e4a1cd44418c131a764f2c9b454518f6a2ffa9b9d391056a0d94a2792bf11be223c4ce85630b7e170ca1e8b450e9a0c4c3b687710e4a1cd43128d2f03724dcaa1ec2b506ca513c3a683130eda0e343958735067650f2441c34d0f121a4460393691a61218e25588631106150aa1ed43d0f11513e1a8846ca89b077c45e544b8e6a18229bec3130719234e1b4835326fa234c3c952598ea64962a24c313288f1ccc3b654458cae0c92a21c21704b5510610b8280a87f085c34254118d2e5042a1ec6910d322ce2a1dc4d90aad50e61d685faa86f155c2ac84d9082a3192a19c32d0e4550b62099302a72302d43799391274e34ec687877b27ee3332379d3910de650bc05a8bf505660d740ad834721fe0c8498788e111de0dbca168d10a85f1bcc9c880b50a66344465785630aca1ca439f8777055a50cc1a6810b10260b4c0d7942f11aa485ca0d924d18fa196435d841d095a3a2c68493db09ae335aa17d1fb28521a1c3488b271a060d4410c825d0e6a112c304541d90162192379c6f3016a507495f85590caa197492688e7283f1f148fd541d816a50bc37953ef868e4fbaa0bc4ad083a4f6e36593da8de7507c05a8ccf09b21cac3bb810b0aae223495f886d283a237c27a8749282e14dc37954358cc21552a14c72b281f1a64a07541fa7224e9aa0cc08300514e4605a9263283e)) (q (ReplayFast.packedGroup 6 0x9be34e89ba84c712042448684847b098c1378684846708cc32b823cab4f100430b9352ab4b170c0cf55a3828e147c09141d18ff20742ad0c07700ea0ef401381c081f7149407d8122ab3f03dc951559d890e0f6a91ec0772479566e10582030c09211e2439378800b211c9798005078d492e074924a9da700c41f892f29183230476955998e6e0702a2fc6ad0e12517aacbc25704ba038405555878cfa17942f5957d015601d40709586ab2b022c95b557d8cfa55f2ac9c04700925292ac8c267293d389e6cc8e271cd60b2c6ca558f818a35faabec25d2942096a754d57d1d520fbc75d558d9cd6059c6a7558b806e00cc12e55898cfa17942f595878382095aa50c5e50bd65282ac2c0d5018e35faac1c40507793666ac18d99058a363aac1c2c7059238a2ac0c445015555fe018802f1c6155f61fb83f31d3d55e66f181651b15557606580d31ab5354eaae8d5302c63662aaec1652af1065e0cb955caa9f005403180aa98bb1c4438e852b0ce619ec2468d8d1c26384470b954f18ba3872abdd56704ad55e60b38d40aa8f0ffcaa34eb39d66385c70e85a91c253aceabc8eb30b5a3ae2abcc5b70b623b02645cc8b183a0eb46325577913e20cc1924c5d88ba140c62e557589de36c2ab9c5cf0f2155c66cf84ef1d2155be0a48112aadb0c84ab5c16b2ad31f9c41a520d88ba4832ab3c5e50bd654c2ab2d239101d558e00e80aaaac3377c6eb82c91b15557e2f98e0eaabb03449b6555b808600fc6e25559803a043aaa5c7110e3a179c2f485310a5e11dc1ee5545aa8a552aaabc3252aab19942ad55538bca17ac10281c0aaa34dec27a539f8d260eb49cf554f9c1e13bc70b42a5854a1bb2aa6c5e50bd20ef2aa5ce130b6a385aaa4c8950f99551e2f385e90a360f7aaa2c5b90b763acaaa1c403077554ae01a952aaa83052c089553f8806038c22084d2aa7b239c4178320aa7717942f3806900ce193aa9ccd5f02c636aaa9bc1e104f94f8e9f182889cd33aec36f8e68aa6b038c2654a698e221c242058a68a7db1c4438493ecaa671fdc3e1553184060702a97c72f0be60b3270fc7990afe387aa96ceb11d82141c6e7525588be4952a95c0f1010a4adaa94c5e50bce549e03d80790c9d5496449930f06414bb607484d08fa31f4429f4541861e4bb42a0552386521292a90c6690ce20a02a8fc84711095476354922e824b051c2908124aa370e5c1de55198a7e0ecc41fc83f1109545e0fe81e08c37185c30d8768aa2b038493555138576088c19855118c120814917550f829a49baa79c74729e5543607380e9071d542e7c0906f02fe454aa84c6ef2a0f0e243b85505a4a201fc3268770aa07107425793daa8e71ccca3955018d8218dc37354ff8e9a0c02a7ed4fd0ee2153c2a886f1a6421bbe37886690ddd53f626385c5098a49443b848d98bc22362a7dc73325f553e60bf8f7aa9ef050c09154f5855a1d143ea54f386d21eaaa78c7510f5953be08b906ea9db051409354eb87b21d5429553978e9a4e5aa74c6a904b5539e0428334a8d30d4ca3453978f064e5aa72c7550c39538e36192cea9c3227c42754df8a8e1db2a24c74d28914c6e2cb931aa9bb267444754db90ae228a914c3c1080e48a2a6cc2050389535e20383c0a9ab18cc3b754d3861214dc3b654d1835e1822a67c211063d4bd625692f49a3b05342a94a9b9536347217cd4cb028e048c951851905f25322a66c64d00c201faa65c0f901f6532273cc0e71cf153263b0875b0e45531e011801d02365252a61c0fb01f21c8aa60c08301ae49ac05594a7297f10743698478a9771b3413e54b78046050c0ec812088b3051ca5f44518cd219dc229444d88b219bc228443d889a10f434254b18576088c19b54af8292043a0e7c60d039d52b601580cf0f8552ae37186e10d0952a620386a1295549fe2e586ec892b21343ef448f891e125284cc043007e426293dc6c90f61455607484d2a29f038c268514b84121dc28a4c40107c111e6357943e88e31d5c36681df0c3d0fb6337868304ad0c1621d84470d090bf6182871505f90f561f283ed225e11c4074914d07d20fbc8a59149072e0ee41f6912f08e203a48a680db1efa0fa48a594b7229e0f548aa85bf08f145561f294b7229e0fb4897847101d245341f7914907ee45541f4914b072e0f54a5480e108aa49fc28d85d887ab0fb4897847101d245341f4914b296e453c1ea83e524f6146c2a9527b87da44bc23880e9229a036c7be83e9229652dc8a78479a2a611e4a5794ba88f3454c1f6912f08e203a48a683ef2292036c7be83f722aa0fa48a594b7229e10742498615295e4bf2238c3ed225e52dc8a783d507ca52c48a483f307ce0fbc8aa914b229a0824372927300665304a6184d124ea11e423d8471295a115c338927b0c2e0a12a61d4b129864522a60d4b122920fcc8aa83ed225e0fbc8a686e5296e453c1f294c109a552c61f6912f07aa00e4a58914d07d20fdc8a59155041249caa58d151296e453c1ea83e50b9610fc1e0855309a6132c32094b0a96b11040718021015552ae2fe83ba87db0f94a55915507da0fdc1f9914d22920e5ca5a54ab850e52dca55914ea98b03f439145ff8bfe0702a61d4b7229e0fbca60914ca97f148409154bd8e6a181217bc2f705de1c8aa5bc3f122920fac8a5839707ea45341f294b5a96a) (q (ReplayFast.packedGroup 6 0x5aa6b1b968ead4f1f9c40056a5874613e2b4ac8890ab558f6418855b0cc23a2a8b5c4d920e25a3a3fac7411d1500363fa800ca0e31df444688931d164c3c33183268347068c46c4f83a2d63e0c0c09070ac331074b0c9694a41f00dc019825486eb1b441ba920ea4331364209963d24310586010802502c15a8ea628160ad431bfc44f569fa39a10ac78b569da2623e340b9907e8473028434d8238a28b104421a4f1fa03a3c7c0b19144ad371a6c44f56999ef6419c0c0914685e703dc179563f82d24512b0acf7f20da06048b34f799ef258548474f7982ee05cc7cc4f539ea644f483281811ef13d4eb1f908902f63d4a7a0cfa91fc206047a0569789b2161c1504f5182f63d42b4ac4ad09255a4e10f8334ad2317843ea56878e5a0eb4b43968f89b25a36209855aad1702240555597ab2e021412e56898faa226ab43d4dd0bf55a1607080b0ad0719a433b844ead0318ccb3fc7490c3d59f67cb914502e6423295ec021257959ee012811080bf017c41c84a48c0f1cd431984f10c0a181c1fd83970d4e0ee2b3cc04b07ae00a2b3bc0e32bc959d63138d38801709f4005827aace7051c09154bb83be52eaa38c75728e1024e049808508a959c6a628158a3a3474480784ef238959be12d95b504f559b626c855aacd7096cada9440a5174a2c9518534acd3008405f56678576592c19c56658ef613642cd55118c1254440de5663a366400c27791aaacc31a84362841d1cee12344dd951b08a535466a880af1bc1199e2098667113e4c3c4478db6acbf4afc2ac40af810a02bab2ec2a30d461bb2b2dc35d16fd4e562ca9394acb31a4439385f6a4c3130493056578d46595610c8256aca7592ca5855778efa55dab28c7470f55593e10b86a30d09593620083daac97007c0118158a7b3104c9ec564981420d2478354e7815e021ca7356478ee217443774e39898a38e2af4c2af2bd1533e157833d299d150609f8540a99b192ca664e7f8bc239fa000c3eb00010ebe1f883aeab1319acac441a38b0e068aa09c779282550c63bc9430a6bf1e0c9af439d80960e72812c4132049590609f830eab0f19acac354c780da531a4f5c58913d54f5e2c493d6a7a71cb49e953bf80f64efa41fc2b32c810f26023883e83d70fcc1e441cf83d6073a1cfc569073d0f463a483d0a8570d44a1548d181aa23422ffc2050bfd56c60a095b091ef171447b55c783fe571aabec66b2af9236635e88d88103030c04054938402524aa4cc145293150463459410a8371644a0d48cb8e76232a45fc73b117d22f63a688bc9377020c4dd5645829249baa8dc3fb2a35590e202954ca4f71d3c93d449b87f6126a00cc66d00314a461fd9290a50300dc940564184220d7c18f563f82e605dc7c9563d906a4afc2ad5443852e510ab1dc4df193958e63a392e2aa0748e418f53a18b0a1562955c6550d0e195cb1c8cb525562c3434c869b0d1e32ec6128cb90e6e4bec19d835319522f541578325106620d498692bf0ab2156c2b486f909be3274a718cbd0b0a318436284af083a540c373848d274232da955d2ab19761a2c65c9639196a1a1cb1952abac724aac65a56398d2232ec34a946f161958de98b8324ac6b190439a8774ac67190442d56318eae188a97cd21103be4be2994c207265158be10081bcac5b038c058551f8da6529a005c6d326f1001628185a9000a547c29f40058a0611741e340018086141c005800500021f7408c562b807e04cc3e7562983d617cc0d081ba811f088413c808eac4f037423f9378ac4b151c296562381c25792b10c6790d06125ab0fc0e7033d587607184452939586e0a8819e9cf3054473c561984ea1a12b0bc6690cf2095ab0ac17b1ea9492e104924aac27024c0488684ac230874014560f81ce134aad9c0e32b6558360a693ccac1711fcb04c0dd0995581e362841d19071a84342483f8286320a176c2b305da4cec18f43af907e0ebab02c6a1083a08f473b5603882210b2b00c73312b550168fd82ad280957fe38587130ed957f6296874b119214aaafdc5e90bce1c74388852b18ef0ff41ee4283850631dc2c38cda850716342c18c8084f70a0c33c827aabf318cc23855f786d60c02afac6d3092157ce31b8770abbf577c22755f1856a0d94a2755e1856a0d94af043bd80f60ef2af7c0d926f157b614e931cabd71c3418055e9867e0c82af3c0df2bcb021493555e38d42082437288b5089d57861898300abbf1abc935844c85e705141798120abbb4bcc4428542abb701f403c8552a98b03fca624f1181863c42aecc2410d09575e0d081ccabab0c1405555d380620fbc97955d188b6529aae7c5cf033d57361388684ab97433407e9581a60a056aa8cc0e32b01097e23f80dd017d0176206805c84ab0954338825e892b046424a83ca80bb05442cc405b80ba016ca8c483f907e14faae4c1e1252e1872ae3c61703c1571620383bcab8710041ef55c181be02aaadfc39707f60ee2adec3e9078d56ee105807eab73190434e86e8ab6f530c09155b58106035c05555b3888202aaad8c0ef024556be04288e4ab5b004400b807eab57003c00a807eab5312dc51648f78812051c28f855283f307e447b43c9872a18341e442a58d460a929c6c14728d926ee06b926a8b3300cc06f807e89130f9c1ca83c7075e20f442244818b324e321ccc399077d) (ReplayFast.packedGroup 6 0x262e361874726252626936888f10aa104c1d6869326e64f4a318cbe717b2262c4c4855d177a2fcc26c926d0826223c446899d10aa21b4a358c050e5a0eb434993d32f924d54a3d84f9085a07c41fc809f02121b64aa48630a8d7494c19d873717b251ac57397cd82165f2e05096aaaf9349b4a6e943897cf2f9c608858917e52f9e5f38bf2af8f15c4a1d57c5891a5f0e1ff83deaf83022c0ab47c98f92228abdfc7b524c63042989c69d0c8256e49a686030dce4c4c3b555bb881656ea5f3c5830b0e2f9c2408bc8af7b0e8c1d684b918095eee189874d0ed95ee657387c717795ede3e38ae6aaa35b7408584d92aa15ed615687310b355ece205888aaf6309140fc57af824e04843a594c2af5b1a7cbd5c7330f215ea63b285190e455e9e1249622af4b104c34d80a108660fbca3d57a3857a0ce2bd0c287046548fe050869b247d5e7e26c8bf8af3b1074257844eaf370d24726400587d60012babd429069606e4bab88da8a1b087c286570dae1a10caa11c4132d8e15642d8816c8adb15b4a1157918d425e42958d2b103f2187ab78c7832de10ec61f983b0ac7f058cb1f43b58d4e0ed2b33c2232ccd59060fb9640a98f0194a6357678e7a5d9aa5dc36b297550e63969438ae031cecb8056e78d425b9aa1fc77f287d4d563969354a8ab1a54a2a5799835254c2a02c72b2809393634a945503723932bcbc6a10dd127864f09166af2b1b7c11c54358812132a90fc4d9286a1e2432986551d16223490f5793901e48e4bc35791897e1bb2af1c6a10dce578c376530b8d324c2abc7c33d16915e361438238af1715aca1d578989b2135c66d56df8d4a5b7a3e5c7cb244d5e1e159835d06415e164188324af072224b6e423186ba08c2a71c59529c55db63aa976c8777348c2b78d0e872f0e5c1dd5453905e1084a2952c18d461b1c96057818d7e104224fc49f08d1514ea298554aeff1a8c90e577d8cee115a430c883244d06ee3be82110d1e227a006c00d0375161643087a285435da42c282a0acd7085cb35577b8b26174abbcc6a305460954b0b825729465972bbbc6d328815dd62c78cd8aee74c3c4778835257e137c2c087a30cba1552bb0c4bf2ec15dc6341827eaedf1a7c90e576d87b214d2975c6c525d55dae34f885aaed31afc2c287a2aecf1afc2c587a2aecb085c13f53e5a7ca20d2bb1c7550d9a187abb0c6a125cd5d7e25f86eeaebb0a741c954178b26505aa74c21929d1539636694e4aeb748e4af45721ae422feaba9c10b067e0b3ab1ec2b3064d555600b975284630acc3bd82312c7a5552bacc0f902514c1e35186e8863f4c1c18f530b868a4c2c983d3070f115d5e40982ccaeab51fcb7f88d4aea701940875665884213642ad86612cc9504e2c49412aea3042c8225413a826155a1e9c3d307415216a4291faae9f053c0cf5485a90a236aba6d22f2b7e3a62ba5c5e127895d260118156a0e31614838569b82161f54b4d574786c62d4aa1ac8db11aa3a2c4449434ae8b1a7442d52eb895e4baaba1d4c3025120de41b8326ae8309ec0ff93dcae7f49a413e573d89ae1fd4474573b8d8a1bb2aaad555064d5ce68ad8111057a0ccab4dc80f059d1046208969aa0e31afc3d188e708425bd2118c35d056641c2114c2290462227ab9bc5890aad1f4e34a87d2ae6b0a8c23257338292067ab30c4af2cc15a861a182110d1e5a82b98ce332695570604295c0ae5f0abc169572d86a64c12b95c1c324595ca6aa0956f07195c9e08582af2e4b06e4a2a972391420b4ab90cae30f8e2ee2a9ec6bf06c21644a9e87a2ae3f0abc10881b92acb0c94ab282d2ae3b0a74232571b83720d247f452e7853a4b9ab8ccd292ad355a40b757178d7649029a0c7d526811e5e3568796ae2b3a2cb89c88d0aa95c4627a937b0aa95c3e91c889aae1b12643774f9582f63e52b85c18f07215c2627a96c1059d5c1e14e827aae0b19e412d441b8f82106ab81c86d09e95c0635d8612adff2224a1d54bb842e0a4ca5d56b7a4720c92459c0d9017d1d4e3a9836d11650ade15b96b6adfb1f1c67b56fb817609eab7cc58f19a55bde95f926cadeb161492e56f3884250d237fc77d105e1bfa455c7571155133e14384648543133c1504c79ade616442c48c78ade733fc2c38c86ade31b1c970564f8d8e593ab77c4010a595816b028464ac2314bc29687190e3a139c272804b2c215bb63848792add715a4a1d46ff8dfe166ab08d6110d095ba67cd909302e64542b73c4af2dcb107422956a3ac265a8ab71c1691dd55b86446943aa87f1ab4a2f943e878310141e056df807200dc30456dd8ada4972b6dc62528b94f4e26c93d2823f047c2738100adb3206447056d791125a3ab6ac3f92bb95a86b508324ada71ca43bb84d70fe91bfe33186ff063d0c1e08a81c7060d0ec62f983b0aa231cd4a8855718da6124a74bd5711d2d5b461f895dcad9f2cf43138b42ad9b1d2430e56cba472222426c96b4ad9301240258622ad8f104c21956c58d4e48bab61c02d006213e23fac5e10fe9558e0399562ad8321c440b561184425842b5fd30d11b15af62779162ad77536ca3d56b990e222e21dac027076a5442b5bc2b900515ad62ad866506455ace3328324ad63222440756af83be0bfa8a1d14302c64052aabc8892472555ab56c7e902d53ff67fe96851dad5aaeb47947902dd))))) (q (q (q (ReplayFast.packedGroup 6 0x5ecc1ad85e51c6e346c312867d0cd60df41bb83672aa6300c12b986916695ece339867d0bce4f242f5820b03c209f471b8b9b0bca346c31283090e3e19ac384838305261e4c1988b35055a1cbc69388251c9955162f285e72f6538de3b385e7279217ac10581e10ce619f42f2866b0e120c6c71b837d06ee0dfc715827f0f26551406e840b299a222a71bc5e7279217ac10581e10ce619f42f2827d1c6e5ece14e97b2b0931e4ca664e8584161c442f285e70e12222c46198589c6f554c3b3867d0e3e179433587092a8a0e141c487930662095c742984d1c6a16d471b4e859d0a16d474153c986264f24c2d87090cd61e44388867330920a74376944924ca49fc1b5961f07214b16339866b258961a6a2a970f299d619e6e9986582c6362ac2dc31330b5618e339866b07061bb2998c6730cd64cc2c26d84d104b0d2c41258618d22303ac2fce3d127d35ae6da8d6b02e6374aac9d59330bd616e9e4829d06d6616cac993c930bf1c4438f8301028619cc33586ed0dd2617607394cc9cdf16cc63c4e2d83de07cc7124d9f9c5a39bc1648d9eb0b7615c9e458598ce619ac376585786d64c9a21bc415086d61560f980d1051d614e2f385e90a420f7ac28c34b13f95296388871f06020994a52555faabe37f2b3ad6751a65613ec268b49067a38a2b76c66b2dd9613669981b91691612e06892929b6705946fd950f1b656126388871f2bed611e09e95dc89ff3a0c74287770b4e381c069813d0f12577446d84ff0fe9611622985649b27364c2778e58b08717942f3984180ee01d4327583f8e221c24c1b56cf8bca179cb67583d83722d1a933c2af0e5e08440dc934b24ce0b32c1bc76d081a4dfa9e4c36b306e0c4c388871f27920bfaacac0f72b2960ee06c8280a7931c442f285e70e1207fc9e45839881a193a9e4d3c90c9d60de18998358e221c243b5583386d60e42c18c40909a160be0858cceb05b608c49f54758a8e51d2c15c10b19a160a633886790dd16096c1284f4a65710249955773aee6239ac13c09702dd60962dc816a8fc71f8c0b5582380da01ac01a803700e24cbc9168a1eb043192c326807ea3fb480c7d1845f23f9607e2d38560aaa31cc4aa8543f8d9e107424b474f8c662b9a364c6c90e9e5b229d7c733275d0e6e36681df073650fa2cbc5972749607631b96ccb037054c2a9581982163b5aa6fc047009614d29b0d3610ee14a7e2c7859118e54a2e34887351a610fe638a928a83e31d2ca6f409b82165f8c46f87e702de026c04f816b11b621b446e899d0e521a5c1d68c0f287238bc27d81f107f206cc26d84dd027a4a7ac0bc29304b160561d69030b00b0eb4c0258138cca08ea20bc4170aa9604605580b10d46022290ac0ef24294f961a180a127ca533a978c1f325e1603e2b58556a8e30c24c0451db856a077c97b947125f20bfc0a2946ca3b3476480e84ef23b508d6473882f11d2204c47587ff133a1a5410882af067a1cbc0dc9455254a08d416697cf05a617ec1f981f51059603607e8158b01710742568490a88b51148fd58098ef61364398969ab00f0e441498358b00b042c81858038b2a1eb2a01c35d28055dce21093a09e37058c78d5453a85e0e42193c58109be5dcca29832711ce600632f87a2afff2354444968caae31074ab84f279e4e16ac7955015875a4052ab4d56906495efebdf88eaaffb0ff41ef431f855e1cac18f52a98e824aa2b18c73b0f4507760ee96309077136441d57fb867e227221bc5870ab110be21b8655085d5fe634b96c6afef2374bfac99d28a95fce1a2883e8fa7177c3be82110fa5593639e858f0f450e6e311861f07365932111c2bb04460ce2bf8c08901515fbe7d781731e895fb6395834928fe042c46d881305a94fa69f49428afd73e440b99082afd3222490b85590aae197437c87a2afcf592c0e152a98d7a4aa29d0c41527415f96398810b05a55186088915b28c15f8e34b91faafc30214014431186d609f49da811d06220bf23cbc3570f2d5ede1b097b6afbf0c943808556831b155444987f103195f76bb08cbcafb705f40b654438d46510abecc4390dcd5f5e04b8450afab1b9c37480e9099515ee2bd8c80a287064c04f816c9e3b450c78e57d38b12163c64d57d18d8a1232be7c23b019a08d2b2cc1ef2cb15efe4ce9354af7b47b40bc8fa2a8af06540b845398a72515abdcc5872d5d5ede2c887a2ae03056ca4e821904b55aee2b285d2860f0c1c28956afa7524972b30c73f0f45580e26c83ad09f15526b9a9660a8d70eb4b5d9438a7771de41598da325494e2e2c1938a981f4d546c28788981b0dac602c70d0e0a5aba5fec04300825c025f9c6a12de12f9e2c093ba97b301ec03c864f0ee12f2634e9632977b151c3a5934c93171cd44c54ae78c62303c57397bf17f92b9e3188c0f17ce2fcc6068ae723f6237442a92e717b2126425a84bf17922ef4bde960295cf18c460786970d321a445de8ae7180a4e1e25f93738546304632086ee97e72f643188c0f0d161ecc8fd8c1111aa1d1c444938717925a5c5f94be78c62303c5ec86690d0e47ec46a888917ce30343d98c110e8e1ea4b758bf297cf2f64350869d0d462ef4bdb8c048c6318c439987910c624ffc6028bd90d561ab4bdc463197ce1aac9c88bd90c622ff45f99287af8e224c3f4819506764a1a5f3c6310ac1) (ReplayFast.packedGroup 6 0x99c6bd42f185e2364c17a8dc3025a39ec01687cf100e3a3c9628e5885e3364c1788e9105ea370c97a8e5904ce3a0297ac1ed2ace38c2750ce9f07ea3aa43b38ea0a58b035436f828c9d770e241c18e0f02ca39f2747c2070bce17ac0f0826505ea099c7488dc31d0305fc6bd4e7b808200fc72382f51b8539ae07285e50cd6179c384937f299a0e1c3c94e53859238c2724c7f710460c3a722c0832a2902a604180a89c830d6c7204e4383d20b840e64e418f6238a63d080ee9c4f03140688d749bf71adc35d8b3e9a5b0a7438886730cfa1c7c33587091bc61dac9738d2d06d60c04140839124ca0374ac99573033d378e1898d929bbf011402482849b8319cc33e85e50bce34b413e829d307d36d61a9879282a71c44384876b0eda0534c1040ef9b6a054c077835b27921c44339867d0e1209f4696876a81df4f242f280ef1746054c38887091b821dac3128de31bbe517c1a98ad730d22d6a6efc0ef1b82378c19d81530e221c243b6876b2792179c5d485e5174619cc3358baf0d221c9c6fd86ed1bbe2da471388a90f8a1e226efd3c90e221c240a9876b0bca2e8c5d787270d2218946ef4e278c4a25ac25784c316de533446c854d171537ee9e485e501de2e8c39386911b82378c19d87110e12054c3b5876d0c4a179c5d486730cf619ac2f48bad1bf61ee45cd854716fe57145c595c3181e2da422785bf0f12123446e96bf16dd37ee9e48dfb1c431ee45cd4dfba79217945d187270d2218942f38ba90cd617a42a385cb16fe57145c595c3181e2da497a8eaf078a2dba6f1c7110e12054c3b5876d081a4f244b585e5174619f433585e70f260e4c5d781511bf6378c3274dfb8ce619acc2e86ec9bc7081412b985115ad377e6078b7e9b8303bc6e0838706f2382c9e4896912d6054c38887090ed61db46cc86e504120aa474a8a2d0b762e6a6e0d3c912d225ac0a987110bca17ac384876b0eda3664104864b05460aa403f81bf029a389a077c0ef1b6b054c14e8d998e2217942f38709306e1daa69ec5e70bd607ec0f049fd9a7a390a077c67d0ce638ac0a993c90bce17ac077924313fa09fc0f08d2d00f249bc6cc8dfa93fb367c6f3827713f9367e01a85eb0bd2022c078802881df054c388870901de554c3b540ef81de054c6cf92d72ac136ce34586911a6136660a987110e1218943b54d95a472495a69ec2e11b7934b62f385eb11e707fc0f040ef91e634b40a993c90bce17ac0778e4503c249a403c8e2724de378a077c1531cd64f242f285eb05c23704077812100f205040e08d9881df054c73587110bca17ac38480ef1b32554c0e08e8f00fa183474098530edd34b638f96ed260a2a9e1a6833f182d2096412978f182d27f66ec8db505c2377a479c5e72dda34e44798aa70bce2d0c2f28d2d0bd6070c4fe4aa78bce054c7358aa5154e4f24339867d0cd617ac2f4829304ae096c9348e4504fe0b840418dc1005203dc6f148f38bce1c7c982834715cd07267358e0502ca5634a958d9482a70b940e481531d1e39ec47983891b663882479c1c902a60b9474787090cd61e4c33e871f0bca559c7208257260a61320a9c1531a7a1c7c172867d06fa0cc414387090cd61e4c18485e5294223cc7248d31182a0a4c1a09267168d34f60a987090cd60b943c993c91b260724339867d0bca17ac37492c506323aec0e08c1504ae0d042808e2882a71c2433582e50f2639ec0a993c91b2619f42f285eb1a7a0c640e08ebb283e095c41286db1ca5507e2f585e503821c2433587931a7a0a4c14d96cf104a38a436c81b91d06102499752c59a7a34ea75dc6730cfa1c7c9828367070609f273dc1c926a10b969e48d930ce619f41c182e49c9307249624e379c6e3aaa712ce251c2138de75d860d1c953896700860d1c41364e2f385eb2a2d34f62f285e72ce91eeeaaf8e2089ff1cb4c3041e59b26397a0e4c5e7279217ac10581e10ce619f40e481e505cb0ddc13e41e58392554c2f285e705ca222c205953b3086082ca9488b51c6e1d9c33e866b0e121e4c12b81e509fe394c7418e290dbe1406c1e8d3089ff1794c2688251c6a389436f8d3a83cb1c2433587930cf619f438f8331066e0dfc2ee95af30890726172953b3086082ca9488b52aa655fc2f285e711164fb420583e51c6e1d9c9e485eb03c21894184867d0e3e19ac384837d07120e0c19887930a0207247118e45052661320e4c7090cd61e4c38f867d06624f242f285e7008207245d18ba9175e2d6c3448727055e0d047148e8103ca13fa0e4c7090cd61e4c2f285e71a7a34b469981c90d161cac3dd4d3d8e5e1a24384866b0f2634f40e487ba9a7b179c69c82ad2eae0a4c5a147bb8e1219ac3c9871f0cfa0cc435a874311e61eec307941f115123ce2f28c170526613a3ddc71f0cfa0cc43dd829310491eee0208e7b05c613fa280c7090cd61e4c9e485e50bce34dc55a8d31175a0ab469d8c150e5e0d043488e451d02072427f42e59c6e169c3b385e7279217ac10581e10c4a19ac38486d52f665514172831b0552618cc2442e5a7921c44339867b0e3a17942f38047008a012c480896b152e2a9c248853113e628fc1e28d3d1d5639246be8ead1b8a0fd40e480c90a0258ac17288f30e4e1eeabd9ce370ce619ac37684c70bce4f242f5820b03c219f43848e2b04fa0c6c1bb98489c6f)) (q (ReplayFast.packedGroup 6 0x173c6e543c79c2e173c75e41cf85e20e8c33d866b08ae173c0e78e028763169c06680c30152015402c82f10bca179c1d88d6f1c0638447508267072a141c71283cb186a339c42183ad10fe14fa1d8c7110ce617242e787a901de3b146c182f12fa637cc2778d9f1b5507ae0a980c50186033c05486730cf6384c6bf8eb50b86123406093791bdd054e2f385e9073903160628d5902a607ac2f385e907620ffc2a383de87631c4438e85e70bd214bc1ced5c326a107ae0548d47018217246ad80c91a7e211c6a2419987fa552a0a9c0c51ab2179c2f481531ac207ac6e1819907c507ae0628d5902a63584aa380a91a8e179c2f492df07ba552c0ccc4871ab6032469f4153818a35640548d4701821c4438e856902a6586c29741538e221c7c38b85e70e124b7c1ce40c59a8603146a080eb02a635140cc81811a7d066628582f1072a02a46a3805500b203049bc845b078e060c4268d550fbe09dc08c8d4b05c20dfc6a74153818a02a46a38d6102a6356c06a8d4d03d606642e18d5e83d735040a794a11a9e0b246a441998152351c060819e82a735840a98d3f2c4e35120a9cd610152351c06480c71ab635340cc81531abd066675087110e12053c0a8876e82a702a46a380c12b4903166a180a91a8e052406284fd0a16141c6b08d5d0b8e054c69f80c91ce2356a0a9c4fd0152351c1d88d5b01aa3534753859e818b03146ad80c9033234fa062c0a91a8e03040cc8d3f018e35340628ea11aca34fc01a83c305e21c44339867b0e3a17942f3856908ce14d424b8c6f13b231c42f986272a5a31cc18481528333367c6a240c59ca63582054c0cb018a02a4aae8d3f0332350c0f58d448763375c6ac84fd0a16141c6b08d5d0b8a102468e41ebac4e05dc6b04199819602a4713955d1d4235940628d3f04ce352c6eb8d590c1a07ac0229595033107ae17885e50bce00dc54185f31a9106660658d450153389c0698199279202a40228e831bde17ac2f294931c6a54ac1658da68333066471381cf9d424d420ccc0c5039e37b46be82f11c4e3a846c485eb0bca524c6b885f3006603042f38409033235a47148d730c1a2a1499494a51aee0b845ce41998812066417880c5039e37b46be83951c4e3a846c485eb0bca524c6b885f30066016406087110bce011c0a3807f03f635cc3068c8903d621041d88427099a23dc971884b1b0e03bc2c583ca83d7016402b88950c5d066606281cf1bda389c2f585e5292635c401986730cf6125c0cc88f70066073c2f58e270bca524c0628d711bda06646bd845b1afa0bc47508d890cfa1c7c2f387f91b260e0c6b98d79066e07ac306884515ce1fcc19e96288ff3389c1d9cea12a99066622d80c51afa0bc47138ea11b1217cc388871d0bca35a41d98409096636042988507033233721d9c0c51ad20bc41ca8e271d4236242f98059018217942f387f91b02552c28383c719ce28bc422860d107a35cc1d98d3d03f613bca52807f0296359a3fcc0c51ad20bc42f98e2700ae03042f285e71c5235cc0f5860d10962a143fc9329296635da714c0491a7a4ca4a524ded818a073c3d884771bb2389c75083fd30a64d426eccd8702ee35a26ebc47b0f61073e0e78e270526588a63bc73f05660c9a0e7c0831c4e073c98047b18bce17a463b41cf9c4e3a84388867308fe37dc0e7826b0f6238a474e41cf8bd6389c2f2949308b611ec13382f11bb2375c6f681eb0342212c3fc81ce9d43102c7504e65872a0f1a713c0d11c4e50640698e5d2ac205dca53847f1cc955866de8d7b1bb5557e2f285eb03c607b40e08e3aaa9b1c44384876eaa8b130cc21553b841622d2a96cd492ace353aa66c72f2e49507e1fa84a5266e14faa0cc0d1019635329e4c0d32b1d4bd62f285eb276207026fecdfd1b1a1c7438f81012f4e0b2c7034ebb86a24c12758c6d91cd13ab63d98b989d57050c0cf4ea78e2219cc1c087aa9ca717247294ea38e2217942f38709097e1744445876c9d4317942f386e526fd364e17a8d929d233af42838dca9d03135c27c4dc9ac863a424a7c2e1129d15fe0c08dca8aeb15fc2ba8e1e9b8b3a0475c845f1d61140ea968dc90a0614146e24dc99d5a142c6e44e9f828651b26bdc04701ee35ea178c2f12c860bc4748d54d080e4d42747d2150a613a0623184671d5539f6023804b0a6139ee02294189ce310242a94e59888a159a729c1492c3d39261bb87aa9c870a8c4dd4e4182620b847248e429c631114b164da1803a52ba178c2f11b42383e38887091bd75504a48876c9b3f01146cf4dc38bce17a4bfe4d57888a1582178cd5705e238c41c88d571c1e059473e92d71bd5355e6ab82f10e221c247238ea29aaf370c6ab80df05e21c44384819f02a21db26e1c16302d2383c73e837b05e238c40b18e0f1ca6370c9d886730cfa179c2f581e11c820dacc1d4e539d46058c70782f10e221c24723c5cd0ed93906388871f033e050cafb4e3185e239c4a508e529af717ac2f480332fc10bc61788d7b1c1d0bc617880e706fe3a44ba787110ce617247208ea69af737ac17881631aae587475142f1805a0bc472380411af63aec72c81e71c62383c09a8e9f0dbe3a849414e319d760bc41bf8dc38ce619f413e4d7b9d3e17942f580d50192033c72c8d7b1aae02a4a498e7d059638c2178cea11d3e0bc406a80c91cb2) (q (ReplayFast.packedGroup 6 0x4e55d8a1f069a042c398806d00d600d40198013007201bc038822728fe237446d899d1026115c127932f2a221a9c4e780a10aca3b72127c1b928aa0b4c312824f055a11c44b44457807212e40308a950d421f1c4e743fb8e524c2a1f1c13b20190f1e85984ef1f710ece4c281cf13250ec64a981cf12c10e5ea9092e684f31cb49cf42738f423b62131c47103be1d9c17e424f9566189c552422ba8aa0cf4b9841eb86260e42054c293241d023e047807f0ad20dd4ad595ad015207ac1158589143e16242b483750b0e27c42b88a7b02b24bdc1278375006600e42b2841d095a114c35786a706b260b2127c0350072440c7e684ef0a8e4452115c56906ea023c03f80a903d616242b880ad14f507ae2c485831479073e39b96de815315a41ba8a5f0b1e16442be8a2713b6290c05480ad8a8e5122051c357014502a61ba8a5f0a8e29643d98a532ec212d4b5d40a3842e1ab4ac5408f8ad20dd401dc047009600ec53185830ae228fcb128a7e809f163c2c889d8809b16242c889dc807700ec2b4804b008e16242be9625148900ee2c78589145100860ff84010c2e193a003c03d1eb6001c77480d70041001e0038227007a3d6c020907d04ce420411681f920ed00860038227007a3d6c041926a800f073c047803d1eb6001c77480d70106094c0f580ac800f073c01e8f5b008241f41339081011e001c026804f051220143eb80a300423edc0b1906f070a42241649077049e07e2010d0990456109c020907d0152074c0ef81d9007a3d6c01d803504c6427406e847b00fe132c1ee83e10a9200843ac949484c708ac213842b2972425a115c3fd07f642742159096839f02a401e8f5b211e51640e78ee902d23edc82f80f12f81073e020907d007a3d6c1339081039e56d40f5c04120fa00f47ad82672102023c33886691ba2373c18286af0d42427436f8934839f023c01e8f5b008241f4113822b045e41dc77492810d4e1bca054c03d1eb6010483e8267011e19c40e7926903d602a412a80d701062392054c1eb007a3d6c04782531dd2098c837905f011602a41a8815684c7010483e81cf24d241dc1c29089059255bc7db41eb808241f40e7926920ee00f47ad8267210207ac11689bb1dd107ae01e8f5b008241f413b9095011e19a448283630f5e25020e7c04120fa00f47ad82672102023c33790991ba2373c30b90a1039e593c350869d25021bcc83b8ee9045a24a42f9909703cb0fec1cb41cfa132010483e8617214200f47ad827724f6425413390810db60792047c03d1eb6010483e90991ba2373c047807701b6037484e827304ee09e405d90950d0a569c9a990a10dd611c493d81cf03cb02d41b18ab4839f073c36e9080811f00f47ad804120fa42646e88dcf04e6023c13180be839f00f47ad804104ce41f2062c6dd07ee4a0a054c1631f6e03c482f407d8192574a02bc23f058501563d082828013015c02a80a9001217440f5400980120154062962d088a26ec03e8055018202a402b8ea12c365532062c0570182586c05480550e221c240628ea10edd031602b80c50cd619f497a8256818b01540cc8dc3018a0bc402b80090492398475e8eaf018e3a446c195b5084e073c277956f1b55073e17895d109110316a2f80551cb20022054c057015219f43358389070a55ea054c00900aa58b422289bb00ae0e2403ece61018e360a02ac057001203140e7807d01521c7433e871f00aa04040e8c37f070a0cc40ad41cf85e20e8c33d866b089e56d475a80c91b0501f602b87110e12391c03e41538e2219cc3d480ef05e20e8c74b87a12aea3b0203ec07d294a34f400480570ce619f40a98e4507020a120a9d45f0ac501f60628057001200cc38e871f00b201544dd810128be529c2b187110ce619ec33585e70bd217342e1815b2c2212341ef807d06a25622062d56f00ad02a61c48059ab0a35d40648e5c80af002405485e50bd6015c02c8e13019203546b78e0300aa367ca498dfc80b3002402b80a92c3a386202bc0a91ba5015601985eb0bd239ea004c0c5019a054c0e783b10332370c0048e5b1b7a033472f85070152380c0609733019a030c6ba80c105e20e8c0f2809f1bb6122422d93788013031406180a90766002416b8d3d071236e46b78e0105ce09ac70540098766031406180a90012099c1c48d6e80130ecc1d88ea1039e06646e180a900aa016402b82f1078e0e2470b8e011c4a38441ca850707961254425800903a10f1e1d980a9071236e21d9c3b1039e0eca0ccc7110e3a066429843b1839e031406680cf0152384c72e838903d71c44384876c839f031406680cf0152073c7098e5d07121c4438481eb07fe031406781cf019a39740618d7f008a02a470981511cd61daa0f5c0c50186033c0e78d7f008a02a47098151019a39741c481eb081a39aa0f5c0c5019a033c72e80c31afe099c71b80c5019e033472e80c31afe099c7258dc705e20e8c33d866b08a6179c73994a505c2027c5b141cf82a60304b0d8409018a033406180a901820bc41d185e50bce35bc70180451bae3a841338e25306a4ca401b87bb1505054e06280a902a6073c2e885cb1c31073e06680cf01521c443398e131cba171c75c87a901de1e841c08e9482a71c4438e85e70bd2054c298852f0b264fb41ee4153818a0334054815303d6073c1e383b11b72) (ReplayFast.packedGroup 6 0xe60f585bd001e057c01c824f24da223400981cf0e7e1ecc26c877901460ec615687de83d716f4007815f0072093c1a781ea849f004c00785bd02be00e40e7873f0f661ca43bc89c11c7a2434156834b243d073e01c815f001e16f400987b3039e25244ac81eb1c7a0d2c48141cf8072057c00785bd039e07ac4e08e3d2eaa24320f5c7290d2e4ea493641cf86260dac007833b28b20e2c1a0829d131d00e6007801300721ecc529415f801e004c3d9801302be1624529415f8026162401cc00f1c7a00e425c85bd00da01ac03780711356247452483ad0f9100460078785002102a614e836b03d5028e48287350f5101860308a8913821cd44a94061801e1e1401c84b900c21a844db4035801e1ecc00940118d420182007c0a30ede003c49c80a9151e06e41b385bd002600d401b8a590022042c7f88feb0ac65d8455587a11fe617047f786d928aa5374a1d40a98b7a028c007876f12721cd44a98011938e00d40198565108d003e0518353258600440078158814716f4009877901520ecc4c985df0e5a028c48481b902be251c39f82ad0692042c169880f0faa13644be415fa892028c48485bd00da01c40e787c70a1625bcb008552815316f401a8033006e00e4037807102be0ec44b080a90216116449c82171c7a093ca5d981715562a3c32786af127e271c1d6903488b300d40198037044e0d64b8d8ed7151e028439a8953138d0ec60af80a309da1b541d881cf12050ec60af84ed0daa16f40e783b108af1cb40858456839f1ccc0e7801100de01c4a24836b0eea193c908845904c513b639981cf0b7a13b419d890f12462a243988959055e1a543ba810b0c4a5c92491c4ed121e0cec2de806d00e21b1c14e976b0d3e1894bd589232892142c93f855292470ec439686952e4d142e14e806d00d60dac18980ad0a15243e051806d00d6240c499944906d60c4c363829d129a1a7c93f850b833e0e42276c0a30e66243c97d89231265057e4ba815f0a1613b449c94fb126513b62de890f0e5a177c009873f006a00dc1088923067a06e49dd898509da3fa2491c5bd006e00e4399879325f61aac4e0833d03720eb48be490f926a073c39992fb1511142e0af801312ea0acc2de877900da01ac03780710676243c41f88310a1624d40e78a89112a1cc4541940d09b22922285c33b002620fc41882b306be1cfc2de87790bbe1cb474584d90a162aac03086a1138e0eb44c2450b94a6142cbb5490f82be004c1af89750e7e16f401980391272249c499976b0c4a261c44d9355121a5b9c48790711239057e49185bd006a0044007815f02160cfc7e1492380260d7c4ba8923124e08443db8359067616f4036806b00de01c40e78a672c0226dc90c8a48924f24e40e7892692470cec009892f1346266449c96010f6e248a4ccc01306be26624e7c21130d21b6c9a549a386be24344ccc211107e61a436d88330ffe4d2a497c33b00260d7c2de83ad130a261c44d892e930f16f439685df0566004c39f877924721f5441f84d9123924be2de83ad006a00e491193550c4a189c085892f20461d241bb9380930b24e441f970f244525d62de80350066004400780370072085c0518293049e2a3c12c810b0d5e271c1d681571f8d254e01b80390d4e18224a6ce3d2f5a24e2489c7310ef21cfc15687d509da0b4a127c0370072093a3e4d4291b0a488a2dec5bd129a254c50687c9142e38f448989751436018435089a303720ab4393806d0066004401b80a12c920d64bab836702423c2416e8ee292eb1ccc3e48a170d3e1e4c71e891312a628342de894d00265dac1a9862512ea0d7cc3447c992a6283400985bd129a1cfc0368033002200dc35b87b30f6e286c50280a32c02244c4d180a103721f24b24836706f625d40908eff248205dc77147c9814200cc01b81b92c923c241a9835f12e916f6009806d00d601bc038808f12a628344c28a1b0e6616f450b87b7140a51241b580a30eea02b429b89130c4a193c4fb94552422098c39e889b0786045442485108b7b261450d873312a62834037806d00d601c40478e3d0d3e244c4c38a0528920dac1898775053a4b9c29b862507221264a2a818f0f9216f24c3c953141a38f448981b9130a286c34f97ab00de01b40358071011e00cc01b96011346028478685c125cd26164a98a0d00261ecc3da8a17140a38f414e836b06265d8448983911346591c3128969afea2374bf14953802600e40e784b914361ecc50b493f8c4a189c2388a9e81530ceca2c8993067a02a449c493580722a3c25c8aaa920b00dc01c87a909721824354893291ef1a7c97348958c6e5daa3d4c7a9124d213639f93ba909722344369462908f02840858edc908b0eb40dc9186908313bc8f9483d86ce0e42402c281252e09ea3fdd2f7056a4b740ef8757130d1fe6a9792228fe7077c9bf47df8bbe3a323ebc1b92c911eee26f8e0d0ff51ea671e8a888edf0d4405446eba6061994bef46dd8d2e4f62317c5bf0f51185e88f82cb2269004e93180128a7f15dca77450b8c4a61a224ad5250aad12268ab96bd1fbd004e0098489014624fa244ca1f0216073c54a873100de608c22b83531331115e1a4971e849f1cd446740139576287c3988035006600dc01c810b069a004c49f985f042e2acc345829304b21aa43578a95139e303c1d686db2001)))) (q (q (ReplayFast.packedGroup 6 0xe2a637c69118e62a8e43388db26592a763488c7310ce236c8fd4a0f805e00b41a0972e935300bc018802d28de2a744d48a0f1236291c929833b06a627ec91f897b0e62204cb974a0f953a26a4a378a0f005600c44888a0b0d360d24929947b06a621444b98889247208446db4a0f8e62278cb6b886893535804017802d135226d4929833b06a626844b682af141d2a76a379601153a1a4c34a890a953b51bc015802f153a2a8c48d894712212a8e54e8aa3067600bc018923f10ce24b2551ca9d29f62a8c3e389fa954700ac017803128f6251c4298a1510ce293254ed46f2c0226a44858a9d29f626fc4d08a4d0e5a4e6c4f14a9d805a0d4c3fd896c953300bc0168925120e1cbc15797231259293601780310c4e17e2218c43114991286250842e941f136439896c32d820b4a496c02f00621cbc2fd4431941e10c41a4892c886310c454e8a0f067e51cc5734a6b8fca136443696c2941f29ac3988a0e8deb1bdc37a802b005a05bcaab87e094d700ac016816f0fca21b450789e389b25b0a4aac86d10263224b6148fda56a5fe2218c43114d61ed447e443188622a643d988fda4c62a8a218cce712aa23f463789e308620d3c4968a818d8e59724dcc02b0062451247ecce718de278c429885110ce485c63988fd150125566738954886300ac0188499097e10c44dc4ce78d221a6434b8a81125a4e1c4dc495599ce237446a899d242e31cc5408c6f13c623f647e898b154658d44aa4ce78f121ca45074c6f941e31bc4dc8697069a00bc018802d0e521e2446d886d102613e4644c70105a531be5268c6f141d133e267823298df0d346378a990e521364b61886d11b64d6cb9a892c99071ca426c96c310de215401580310d2e51ea639c02f006231c639385fa98df1ee43d98a6b26362a8a4aad41b12a916f601780412a6616f2007c00f2655303e0078e8497cf003cc104311801e0c424c5c00f13152e7600793128de3003c37842b7801e0ada55dc00f2cf12ad600792609567003c71c43c9801e0f22555c00f2b512a96007924a953f003ca824a95801e53f2547c00f29292a26007935c9507003c9da4a7b801e4faa533c00f26bd0a7e007829e94bf003c9a24315801e0c52516c00f1459230e00788c294b3003c7364a53801e4c82524c00f25a9107e007841e948b003c95b4a43801e49da51ec00f24e500a6007802880ff003c03f4a2f8e2a1db2513c5470ba5166e2ef872f055a166a50fc71d0e261c643859742943756643c94a17801e10249884a0d8266141c22f941e940b0d349f449f78e965ea24f8c777243d20ee3bd883a8073084401c40138eee004a4edc1e91c810e6e3ab839a863f0d0418f43278e7a0c9a1fcc72107f1271e39497b893831cf45f349b78e5e5e6a4d5c7292d5d268e34a94cc8a1b1e0c286407d807a01f2115c2110455266619e926693271264758498f88163a8a4c3c6bf2f6d26163969602928f1a4ca3549398e62251a3fdc33d12711d46349968689db0f9c7324425884a13b2092c3ff024913961b887fa882f1d44c0143d389c2105a15cc4e507a5047e15c811e800f00fc003497d829605343b8497585460d44b2b496f8efa5a824b0c2172cdd2566369961892a71ddca0246b986865c6224fc6b9093d25363bc978092931cbc7264947855e5d4a49fc731290524e6397971e800304cc00049358eae4be2499c00f081a08246cd492f85ea4f02493c2472c45248e100838a923b1994331877b09b220ecb8949138e624fe2487c7b314f1243620e95f492131ee455f49058d8e4b9c14e86711c55240e382870b0a61227e0bc81751eb51f2e93694dd26a91f269758465095e107436285e90bce0bc4ae183a30922390cb7347a9801e4bac2328209095e1b1420e8e77091a581406d92730e121c74388854d24ca14ba3b7d2690c6e4b040fc448b8916120c34246fd8a3e4f5217bc14501f60bdc09081270a52530a333c00f24a1132e9ab80bf09a2132c04686c7190518c600795ba8b7b07b4aeb45178056030c3e144698c1e1bf4234420f801e1c4c3b495ff0416083a285c293288209ec94a961689e733141578211067a13cc27dd4552d6e226a279c4f319a250a419e8211055e5adc46a44f38efe189419e8cc503721a54399877516fe13cc27d87491996189cbb58cce89f70abc3be872f0bbe03bc92b87690e4613543ea87430e8a332c65386cd0a2e1872279c625067a33140dc86950e2a0aac38692570eea48e4b2d94ce8437031c0668ece814b1abc10d80a504b113b611080bd012912f639986250c4e1da43a4863088b313ec37a84f28853087c13e43df801e01fc99482090ed50ece366968103f2181a127c69d0c8252f20f5c00f008e358a092c521024a00941ef41cf8e524ea4b36415f8d421b0425e86390dcd028ea1e9685071d023e77580719dc205cc765406f8d06114a036d4cf03723652035c1631ddd01863bd866680730d0c0dc87cb299d00de7ff8f1302c644ba01ac6af08a500cebec97d480270d2c34b85df037200cc911942911ba1ffc009889e8067219c46d9428802710a411d40118d826072007c0390022003c009803500c200e40198037042e1abcc0b40618f6624ca01ac00f069600e400884270b7a004c036806b00de01c401a8a5300c2177c3e481b92852236c46a88131112244c4ac808f2875) (ReplayFast.packedGroup 6 0x133e54684a18e565f8cb6c8a0e85d726bc4e288fb12da1cac50787b50f7220544e689bf133a262c2c589b485a30cec015802f005a51bc1a982d105d61284bd697ab27fe1a1c54c84cf042208ec3fe880110ce1f9c42b81710c2215ac4d046118062488c532456b806200ac30844cf92da25fc4c680511305128619d878f005600bc0188a03134224444b9923f0d360844433892d244e282c4008857094210bc91b8a1509321fdc4ea42eba8de00bc01882eb12da241c39884f7247d0baea37802f006200b439882af09ee0b4c40b887108b2214c3f2802b006200b40b884cf12420bac48544cf805a00ac3f28171005e00c491f85b9135d0bae2db842e85a351bc399877f05a200ac017802d05d6133c2b58a15122225cc347821104765a9c0b7456b8e6213dc44697c6899f00ac017891b12f627ec528868f04221cc411d84f70ff90bae16885e11022133c4bd89fb05d628943be82af0e621ce448984d72d71133e3bd84cf12e627d437a82af0ad6137c3fa92e8899f00ac0178031005a136439884f909ee21cc3fe888d10325b7416982af12e2133c48342d192fe280c1688a4090231d2c175881112fe0b4450142eb805e00c4016891b12f627ec157873105a6205440b899d10e2488c22c82eb148d2046015802d102224444b98211055e55a2408c74b00620bc4017802d09b21cc427b84f9111a21ccb6e881905a60b5415582af055a0c243918971128a1db428a96352a91014602894db094300ac01884a08fef190444b46118b7610ba2c5c02f00621a44638450f8e8e1db227bc02f005a2552175c53726990b46015802d0dea29ac0b7426f857a2922028c6891499000e21889a900a2000c11bd2631571000e21889a90006014454688ff0e761aec1378a37046e15442a782d10c4a19243b38a2d033a0bac1ad8a8307210bae29b8a1909ae13dc17589e889ef1aec1e2858b1ca90bae47f8a190a9e154429b82eb1196071c27b42eb806200b4454886b08b10b4650c84d70a6e1cd43ba895f0b1e045c2878052846f10c44d4805100062a341378a370d761cec39a82370eea1dc44af830905a108de1378a370e6a189432386490c822aa4175876d0e2a1d344af86bb11fe00ac017836300a623ac47387ff261a20bc46588d9038e27a427b819b0c220a1c14989370d1e08cc11b833b260a08444c8461187220e4c1b3833b2f0e264227bc6d300fe2a0c25b80bb04fe1a0c73f42eb8d761cec184831312be0b461568363022e38fc029426f8d761cd42a3874b0eda0c24189895f04de23a4a0d924d13d215a4288426f855a00bc016881305a207c63988a1880a3000c028843103e2498c549873504de217451d426f8e6a1dd44b382ad0e86178450e84d70e521ddc018802d0faa203c4348611275a13da0f8c26f03e2498c54941f18c4a10c439a926305d627bc50e8729006200b43fb88a9261a21ac40881f112ce0c4c3a6876d0a6e151c27b84d7147507c639487770bc21d0c156884f0c22135c0f88a3a8fef236451d85470e961db41898967055a184440788892d2e2972175d2630c92191c31284310d6a1fdc17588a910d6206a175c2eb10d2206e50e872913c62972308c02f005a0c2439582d085d71b4c39a8431103648e4175876d0c221d2c3a687fd1476259c15696d314390bae369890108620c24189831b14f6199c4b38a83096e02ec15687430bb64f742c9835b05d628ea308c76d0e2a1ce43a6861112ce071c4119409132d208e015802f06ce087c982944f04fa0cecbd0893c8fef240432486470c4a1ad4018802d0a6e15442a38a2d1556287451d872909ae13dc3a0886f261a184430781c707861b4c54180bb05c75dc4afa426fa4c62a4c5e48ab080a3000c02882e30fee15a4411851104de1ecc2c78a328a231cd42a3874b0ed21db4323864906260c6c43a804b0a2228f243ac74b0a8e4daa411c8230b1e275c3a5934d10e9208e2a3858f13ad1fde001805105c61fdc41148758f662792411c7b3179227923fbc00300a20b8c3fb872904de1ecc52889e32dfe21a23fbc00300a20b8c13787b31429144653d93f284df190413742e393be282c52387291906278c3d989b510da2a1cb9a88db28522492028c00305c6282c394859100a2291a171c7b308620b8c2c583c50e6a1cec28886250c822364457887d0fee255c189874d0eda14dc9508a148fef236495688e906c65d9a288c7b308620b8c1e287350e761dd4ba289570e560ab42c5802f005a0d8cbb388e9022e204c43c851105a214dc284c3090ee10b8e17187b3179228ca171c7350a8e1d2c3b6934d06120c4c3d9802f005a255c39582ad05a2203c90b941a80a3278c9bd925c8007000c21880510d2631cc43388db2fc5073635d80538b1e4932028c9a9005600bc50c894714ad000e21889a9153a2714931976115722aa439d8689149a226c452887510324aec028805312be0dac0014053a4c62ae4bb08aa90c4e1a24526889b10ea22fc39d92bb114a206490b899d0d761de42f080530f460f0c017802d0e5e0ab442782d10a120c2451b85472bf9014e017802d05c60b6c39782d080a326a4bb08aa924c62ae439d8689149a226c43a92bb114a206490b86bb0ad21e8c1ad800306c6257a001c1c700060144029802f005a0b5c18981cd293e1fdc155872f10460c3c1684c898626)) (q (ReplayFast.packedGroup 6 0x2bdc5878b230e6245aa410c5892841206e58783610b122046a1d8893261e57a227dcd1b0c4a08eca378c03166a0844157833d09f52006313945484770d4c929823a8fef407c16491808e6f3f5c0b38ed884771cdca3788d304762cac1a98cb30e664e3c3e38c408b17162c1c5423b84761cdc469946f162e06e41a98733271e30bcb2983670fed1ff626c8aff0826042c4c2937b0ab508eea37835306ce544c0e184d90e6e1cbc3998795271e234c2b0823b15fe0eb4425968e8e6f0d4c399938f28de234c6838b3d18a61cdc66247f7a9ce070cb2447d389b2104c1d694392f921f4c45185a910ae10b23e9c3ad273a50e23cdc8690f2f2224be3423b91a60d4c11d9739245a314c39bc3492f991bd603d93328d6718940e388ca8c3311041dc461181125752300c02b019a4bca255c6df01aa12aa2b5c65d0cb25c52191c211037620cc191455f8bca1cd439144f7856a1ccc533946889cb00cc2b793b8899f00cc2b796f688631f2c97793d287fb07dcb2c40c583ea0312188c21f06ce0a020f2c73f00664afc2b7877909b2155432e86610f465ed447340338ade169c3cc8779106a208447684a10f6e1ed40f28a9b0e920c443d197690cbe196435996c9006632541fe8c13043e0d9c2728bab055a10c41cd8d2f0e5e22e426c8ccc88631d24184831b06320ba40e386230c3e0a1413e80db14790ff69b4833b07fa58f45d543fd8e9211c4189836b249e18fc31e8c0511860e2a019c8ed0ade00cc3db87b503ca1ccc3ca833b2f561aac35693ff1002228c1a983fd0c022efa1fec56f00661ccc2af879487371d2431987350ed50c462b788ed0f361cf439f87b70f6a07942d384a10f322a6c0198801106a228c1fe831117562dac39993ff2f5610543cb8795173e1aac569833b06a62d943e98600862320d42b788ed0f6e00cc3da81e50b4e12843cc8a9b0e7e1cf41fe87490d9a5b24451847103be4844afc863d07360f5c189836b06220bfc11082b6873711c43128cf1073633a4a2a8b1c87fb116c05a84e525ba133c6788797299e2c720f2c431006615bc3cc84f70ad61b0499286370022169c922829d10b61dbcbcb86ef2b7207941fe952106ce30248ca84770b410ff61fe847b2c1115ae27b8431006615bc47684a115ce087c3638367053a09f4adc928f1a5625d45a081b9230513de2b586c1264a18dc27b843111da15bc3b7824f0c221e8c39f8ba1053a2df4bcb898916cd18462b5879b264a075435f865f09ee1b043b7824f0c6e004421880330ade0a74bcb86ef03ca18445b68ba108ee4652308c0110c6e1bbc1fe9325038e1b043a496c9104220d415982e9254a0c2419d95f307260544073807e8ad713dc218856f11da128441a8ba70e7e1e8c32f963c89ef15bc189829d06d6157c1c54431af5a00ce019873309ee15bc3db84310ad6607c3558db517b518065748c070bf206e431292270eea197cb308b568bf32ba4a2a8c068b171ccc9c0876d12660e322b5c33f0ade10ba2afc33b085f23b441a842e886323b4250883529f60cec1a9889515ce10be1908701085d057e3808320806713dc3db84310ad600cc3a485a70f6a162c36086372d92157c6528b7d02be5e5c1898a530a9a57ca2c5c7b5199900ce27b856f11da1edc25085a72ece1ed4019456b89ee15bc47687b709421cfcbb487b50b4e00ce0198ccc88631ed427b856f11da128466440338abe1a842188019006513de27b856f09b25fa43f0886906761cc4085982480671b340088637264a057c81792eb0066098430c44f78b4e158c2d39230899f2f2c5ab92dd17d1128635d96308863157cb8e8c90885f125419186fb30010b46434880f0e62042c49c94d309e908ee1a9922083af075c31d88aa846f028442a87ff10c210ba0f8d46f163e0abc39b8211067a329c0858cdb09b25aa41928c39106220d44ad886d257e1f9c67284f5287616b40b5405d86d24b2a028c43100060b4419d802f005a01441a881f114ea24dc11b823b12be0ab402e8a8d125a1cbcb91423b806200ac017802d06261d3415a88bd06ca07e418092431fe23b547f6844b0acd01765e4805d155108de19d86570d0e1a3c11b8aa883e331bc0f8868b0d32248447c89251262262c3da893c83e307c439591fb11b613dc50141f183e21fa447091fa83e300ac016945680a310c4168833b00a208ec0f884a10e56133c8fd88db09ee25ca267c43100561a443458983099e2632250c43105a207c419d84a0899f5cd49b984b90c8210fc30844a1805600b40b787e5102612820f8c33b005600bc0168991055e05bc3f2881303e20b4a175c02b005a55a211dc2d106b108de42d802b005e00c43128641151a1a542fc8e33047501763db823680a310c416882eb00ba159c02844a18e56283a02eca75094225fa028c43105a20bac2c583590676017426780510ad62a8c554405d805600b439a86a900ba18141268edd12fa044a02ec6a90e6a00bc32486012a9e0934304953f231e16ec2da912500ba4642300c02b005e00c478586011e5d18463548735245e18143ba929124d209347988f0f0c1a3cea2c5c359067610c401582a30d46162c26784b9049e1904b1a95b924d209343628f0f1e764a443068f308b1700ac01886930ad6228c433885711b610bc4dc932d09325cec4f444cf899e260a2b5c6931259) (q (ReplayFast.packedGroup 6 0x524420d805122f2471c8e1901106f20dec8d2913d03da01f4092c1631e3101f622289bb239e3e4c2dd807d11ea1ef2028d76b0e660f843a5876d29f61814a48841b00a202642f6946f2ed65364a7d83530592056c8604051af5a53eca4880990bda51bca6c86252c02225c302889500a21a7c36a87850efe3fcc816903303de0de41bd90051fc203442ba830f05ae61a443a828f1ff6201c02082e10f9e3edc1f38125207515d6413882b101222c4c2a87bd045a16ec76f8445207d106e20d8137027640b41bd8fe08837470c808837b026a44f21f0c41b07c204ac0898575202204e48e94575826e04fc82143e18efe2254a7d869f2f5a5804bb5841b289221d4a3786050132192c1f085ed29b2014436a8575230a45e48c4918d22de0de41bd804307ce07a48b993b7224d15d6a7d86050aea0decab7902d0592470a2bad4fb0d3e5eb41a9857524864b9c22288af82b622ae7e790b702c63bf243ad2e7115210e445745758e66106c3b687112c025dac325869f0efe4b9c26184cb0ae9106ebb58875083515d6a7d835302b615d220dd6012f5a5dac325855302a2051c09594fb292222541f080990bda51bca6c860500a20d4c34f877f25ce22a421c815b115e22ac20d48af8d8e34b4ae648aba1ce0b247e74575a16e137682f81731ee5136ec348b2a8837001c8c291792312449c8c6916f20ee0de41f381e905c2612c8b941b18aea0a0a04cc69f2c6651bc00688970c0a53ec0d894cf106a4afc04c9639259615a41bc943b0ab2104c20a8c2708ca318a04cd46f001a225c30281b1299e20d43f392bf1066215404c821129f60cec399841b1a36256c62992191989106e2b68c8f0822314caa496eb19891046050869b284508a69318c52836302640b8d2631a0d026644a8605112e51bc0068099195632fca67930f11de53ec19d85e10d7612842b78061184e580465a406184221a6c0304099912e51bc00682110c0a53ec19d88950e6610444558d01112a53ec19d8605112e51bc00682110e66104445580510d761cec2f0877d055e533c398810b106620c441a930f261a204c74587e711de2ff416981b109b613742508cf70b6615e415881710132106c11446b981421ae2455c4d909ca34542f0873b055e214a208c21112b610446809219189910462f0873b0d76084415794cf0822214c419976f187a1ffcbc6441184221df415794cf10a620cc61e841118f5225ebb5864129f60d4c44b88af021651bc006889515ce181419d873312022fec4558907a4c6302a480c95b17765f2c5f848ab8afa128447384212f8e2fc244bc8ab2ed621d444b48ab915e1cb4bb586410c4a53ec1a9889515ce1784302946f0e860ab44808779120e136415087d5113651549aa88ab2e3a2b62483d4fb06a651bc57094fb055a5dac31288af0676241a480c2ad2ed6189445794fb06a62254573833b28de240457089078216268a480c2ad0e861cb42f0877b09b21f5444d945511ff498c57648fbb0122b82457c69f2c6622bcbb548f9855a2d2a457d4fb06a622bc43a88d291c70ab45a848d3855a2d32461c2ad16b506860d089da90eb193434f8875289122fe1568ac0915f22bca24946f0c4a53ec1a9889515ce1ccc93188bf06ee1db43a58bdf169a2b745eb8bd10d765154471805284eb09d49ab8684917f1a7c973829d0d8e512432594fb06a62254302946f0efe5d0402289bb01ba199c1c888231152582c56e8bd517660284793487586d621d2457c29d2f5a1a7c363927f24c61d6ca7d8353112a2b9c302833b28de1ccc5ef8add17ae2f5439d86bb0d2a06e492b92170afa1e8a455cadb28aa2f1a302c69f0e660d6c30294490eea26c443ac40d06264b9c05480e70792054417e804917cd1816302836110e922a632586c7053a4b9cba0971d098601143338dc1099521d643a869f10b6225ea7d8353169a51bc56086250c822d543e394551696226cb00888916a65f1c5a8487586c61812430c625134518161ad92cb29f60d4c19d946f0c0a2bb45ad8bdf02160ab4398886118161f1c4d181b917821894169960125d6203c6018bf92f062f3a430c731021653ec19d824f0c824f0c0d783a305a6205c438979f09f118161ad92cb29f60cec34f946f0e660d7456b8b7f0422042c157873110c2115c5d18605035e5592435d6b7101d2186312864113462e8a429c83b2f09206e41784210dd51ea63d487c92c09003640d8ae506ce003240dd26310362cf2006d263167a0034572881b90362c8a425c73d0b0224722c5d17b23760b24809400d801a498c59e892b0b162cec3da87b3165a2ce441180a88b170034495874d06260d4c2c545859e36404a006cacf24c62cf40068b390d6e1edc3d98b2d16760d8c2c2858916451616b008af724c62cf4567873f161e1614591400d959e498c59e892b001a2cec3da8b2d10460d8c4254823833a066c4118be70a9e1744378484ba64e2b3c5879263167a1cfc18482ad109655040858d9d30122c8a425cacf001a0d3459d4823833a066c54f8be7098a542205bc4c7098a199c05b8770801b498c59e873f124a24a444a94fb0e662cdc19d83530bc21aec1568ae506be208c5968b0f0216212c398800d0f45212e931857d16790036156873f0ef223a447388131d1620bc16782d309b61374952830b04260854006482392b6) (ReplayFast.packedGroup 6 0x24940dc912102c63c1a492c363162d248e491810b16ba1f5c56349239fd206e456b8ac715962b0c3d0898526f649b2488c35b112e5ca4399938f28de028c929800d12222ddc5b080a130312446a379253001a0d6c1c683090e665ca41e88287271e1e4c3349651055a24446cb8ffd0142314c6138c3d12431e74c04491182160d8c66248978e661e54a2485cd26f908a61148ac28ae7314c1af8b6089d30c74279835f112d0f46399835b0f2a0e2c1c7831b07a25434ae743d186b60f4439987930ce2056c19882bd02b2022ca9043d192220d6c1c5831306360c641c7873328de1e4c33486710cd61e54028877f066a5ebc49185cd0b860674490857304fa199c1e8860303c2009c01181ad09d21c8c3ae891506922ba2491c35b033e0364a90491186b60e2c189831b071e1ccc3c9866b0f2a1dfc18e89110b865ebc0ad833f124343d448dc18320a1245648a86df0db6444a48ad0d50db24372488c35b07160e3c39987932a420364ba748f58e664e3c47a48f78db646c21a1c35b24a651bc0e28319124501861a180608fa7301c5fa873117fe2ba45df81b90fa513ce58b84f317bd22a63db8bd4912f2d345bb8999158d209e11d965b17bd201e05a836306ba1eee11d8c148c0b18145cd46f78afa15dc2b88cda8c0b0d7460146038e965bbc3b445738ce219a46ef4509816a2d6c3db8b5285d307941af805105d2136c02885790a1112f6108833d0979142639985610f221a1c2848c4f08ae30aa284c74d04220cf430184bd83725adc92b42e985d22d9220dc68f0372495c400874915cd08a61af841a83cb0794473880703ca23a443682290e021bdc15582ad2e5a2d2ca24853724662eca114c05128de08a457a860515f508a60f28229097a15cc622850915cd15ce0f284bd11d62674400857304760d4c92986038f6e310a2b9c1e5097a2ee43db8826897b01445df8353097a1c5498244bda4a6313c90b8733069220aa114c1e511d2207c475899d00a21ccc3a484f7097a2efc627823b06a6516ca2a879316ca189433493810c3e0c240e3822889ef1d2439986a50c665d3225ec4bd188614245dd44bd8e920794474881f11d6267490b87331056515419d86250f261dd49c086690612187c0e3882704520ba63db8b5e84531cfc17441e580a251bc26d84f703ca08ec2b987490d961a7c1148bc1177e2eec98c8481262a177c3978569176e2ed41b6877b09be23e45a587450f76213c29b899d097a5152114d46f0d961a7c3a48733055e0cf4a679239105608a22b9c1e5104e0abc0f284db00a21ccc19e94cf247215cc62b8c550e8e1a3c9e88579189915ce0f280511152136c2b981e509ee498c485868f299e20c4409886d067a1ccc62986a5112e30e43a5860316d223dca24490b8c4e61a244bc913185d180ea678831103e204c4369239067a1ccc9e88c530d4a494c30188970eda23de29b8c2f02165f944418458912f274c3a1830906ee0e0c33382e9038e5bea2bcc56127fd15ce2bc81e589b601440f2833d299e20cc41887ff10da204c2b98c470d6e273c62188970e96593461948978d4a0abc3998897184920ae34a93d08d3f1d2434f457380a21edca678831102621b4615833d055e1ccc08589392fca244c18481af037230dc627874b0d4a20aa0f2c57300a21edc5df83530ae601443db8c3f177e1ccc3c9867128d22d940f28c2a91eb15843ca457380a21ccc6238bb90d6e0d4c3c9867128d22d7c39f87a30b1230ea27bc573183626cc2bc976718661d2c47a8bb909ee506c5af48f58ae6306c26d8579299e20d495f93a1187515e69318c4a8ae715cc2bc9263183d15e602887b7183915ce26d80510af2533c41a92bf0ae61edc2b68c3e8ae701442b988a9a4c631622b9d4cf1062204c4369239067a0abc399868f0ae61d2c9e8926318a61a946178897821624e4bf28875861206bc415c76d0c1214dc1d184588ae71a3ca678833261a48e419e82af0e6615cc3a6877527a2498c3128c3918a623643198c568ae71a3ca67883110f248e419e82af28de498c5b48c390e8a15cc4158c568ae715cc1e2923b185d20ae39986cd0e924f44629869f8c664ac22bcc69f0af2209e11d9263178115e602897670d7e15e43db87a313862efc61b87390e7e13dc5b2469f80a230742848bb089b751bc26d8af48c0b2b64284c7b70475136ea37805115f61edc20dd26315fd02663a392cb06ee1db2028c4db0836512404c85df112e1df430294fb06761a7c44a946f0e6601443fc82af0e5e142448a8b11158e2c2c3a184132bd220c441a8e8b257e137c2ac976b053a4b9c58485690c9a192cbb78ab30e9649943b94509aeb6226c4079355127218942844051883651240288099112e1814a7d833b112a51bc40487f9855e61a4a678625106620c43b8899d10260c243fc48098bbe1df45618af915de2bcc157872f0e8613646d195e888234afc3f38410900f20bcaf447cf8afa387a2bad13722460b247eb44db80a21584bd6441baf5a23dc2e5856100a35c743bf889529f65dac028831306ee1a7cb0088a880fb009401382be80a351bc302889701325804bb5862500a215a4b1c8c790afa15c426d405180fa01421f0c3e726d901f6b0093ce80a35eb434f8051087e4b9a028c0990bda51bcbb594d90c0a53ecbd686d50e661e141f0874b0eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c0858ffd2c5a1b7c80c47378e660c8c175860500aa494c2678cd51956135c39892c317e21df415794cf106248e43fa82d10e923402267c32305d60794302805524a651bc19ec0390f8e2f4ca5881c3123d0c8e17581e50c0a015439987930ce219ac929938f00a251bc3bf800d0e5e0c8c58583ad02160cf438a87390e8e1d2c3a68749066e2cac58c8b251bf625b43bc973d0f4511863db8431a4c62caa191c2eb28de014459387330f2619a42b4889916560c8c3db8b208823135cb5c8e80867b48a49468fc686470baca3787330f2619a42b48899165619ac92980510efe163c2c88b1916021d2c05685470e6e24ac3b642eb85d6181496142eba4a60c8c2678907099e10c40f284130c0a015439987930d0e494c02882af067a0844a678833106a21543ff92bf0fce02849f292272f4a104411c84331bc21564175957702de04d40da80d508c21b5c5458dac8e6f24a49a344cf8862079402a803903ca104c21881e50c0a0144a378736864710c40f284130c0a0144a378323099e1cde39b87c717b5133e218832303ca0154399925317ae133c5fd83490216240239bc0a1069206e439987930d0e1cdca2a88a3114a215c40184330dbe08ca39bc7330f2619a492986250c4e2b9c48f87492502187a191c055299e20d495f833d03ca1ccc929938f00a251bc01c83230b1249b2191c4131982028435b8d51064510c60f2841300aa1cdc2188589085f0cfcb2f842e88631cdca37805115d21adc0f284130b1210c45608795a84a4932218d46f24a60034399874d08622b7239bd46f24a600349318733271e1ff458b41e58efe1ccc02892530f2619ac0f2892328de23d43ca94490c0a0154338938f0e6e00345778ac30e5e1364156894512f62b6419f96cb05a125eea09823a928b1c543a4833710122b62491d28d2a82044c3a48bd88e6f0d2448f8737184d247e1a481b9217923d60e294d906321dc23cac1e50c0a015439987930ce2494c9c7946f187a2bcc3fc8bb7184652c4a30972a83cb181402a92530e664e3c3ca805128de23d461e8c3f15e607942e58c232922042c491971b2032536436c902091eb1ccc3c9866924a64e3c3ca946f11ea08ec48f85bf1132314c57f8bc108ae13ca48fc0550e664e3c0f248f580aa1ccc9c781e50e661e549c7946f0b9a151c2df8551022623d42c090b721ea05947e748f595e230841a4873782163f0a302c7330f2a4e3c2b0894512f61ccc3c9866911ea15a444c87950c0a543c929938f078251bc05786870b9a151c39b897f130a5a3c085891f20292616be98983847613ca4bfc00d0692028476b810b193e160466247378e6e1f5e1a480a130321f5a4a2c97b0e661e4c33488f50ad22264302950f28de4e3c9298945184630f49168af2928b16246178c53245a2bfa47ac7330f2a1814a87946f271e02bc4bd88f50b9a16fc4a2497ba4a651bcbf349738352070a4b8c7b717e925b615788e280db0abc19e806c92cf1edc5ed46058c0a23d24abcb271a0661a45fa4911961a1edc589473792220032302c7330f2a1cdc2e1946f0c0a04349c780af00aa255c0ad47d799561f5c611495786ce1612488caf3161624441d68f1c92ab137c26c8b08928f2c843db8b26928b0f4449e8f0d05963b7a49ec16902ce3f8239bc7330f261cdc49886690c0a1e549c786710cde158418d831902b612dc2ed849306fe022c1988937857a056225bc4b7096601fa498c66f0cd20114025849692570c6cbd749298e9614b4301876907b2222a492c5892df11cde39b8733271e51bc0578605021a015449092cd205924861b3815a9223248c58583ad12411cde399938f28de02bc9298605063207140ad823b0b12164460c8c7b0fae2c022c2c5851e0245040b48fd68b0b16140b287368ff30cf43fc48978b7616e490046058e661db438a95808bef1cb42fb42e9855e0ba2284d72117a901563998795271e01542b043d19e42407c0b1914686870d8430240a386c6142202ac35b2e520f44399938f0f2619a4b2886710cde494c3ca80a3071203942e685cf0b86066c3b687710e2a1d2c10494d7147a0cc4246815b00aa0d0c44b891109de3f3a488c15b2209225e0ad911686870f4405183890e661e542e6876d0e961e4c334835b2ca2173c2e1866f01ca066c3b88209147a123402a86710e2a0cc444b9729068651bc413862b06921fde3fb91be8c572b1c1af8adc81470d6c44b87330f2619a4b28946f0c56028c1a48925158d028e315835b112e1ccc3c986692ca2494c9c7946f014624442ef892306922b0c57f82ad0f3a1e8441d96e092470d24579491f875a223c446885510da51ec0b489848147247c315835b112e1ccc3c986692ca21a1ca3780a3067e0d245708ac115da104c15684d90ef61cb42ef879d0f3e1e8449540a3923e0eb4315835b0e665ca49c7946f01461e4c338925306621c54914892182163b6c0b38fd8923f18ac929946f12230d24006462b86b60e3418488970e66169cb9483d1050e0d0c9c7946f01461e4c334965100a224443978923055a24a47ea8fe91ffa0b3c065802f036e06e440788890c562c5c5858aef0f424dc2315c72f059e205c4388815133a177c3158aff12422bca315c985075a4d5448f8b2708b23a04315984692530d6c05197291246042c494492b923a5382494c35b0146) (ReplayFast.packedGroup 6 0x1a9436f8236843b062c04a84270e9601541a9946f0e661dfc05685470eda0c6c1c2815b1dea42ac6f386f32f5e3d9c0b9905283cb062c05c805506760144a378b1306462c340568417158e2c5c39f86b727ae2c2a0c5c0b928de0874175805506a602e404a821d03ca0d6c0c5819527c9062e02a8353017208740c581e4843b1d2c399805506ee1db42a380b906a60144a378911043a259c5ea421d80aa0d6c04a833b299e20d43f392130317015404a835b00721d2c39983770eda151c21380b90af232d204ac09501721d2c02a8353067651bc399818b015a21742a386250eda2ecc5778b5d06120ddc1578211064a0d744a48417261e309c6178c2311de13dc2c484a11851062e04a80b900aa0d4c5d982e9023f498c61740958172015419d80512c0214440c580950396047c2b7881b11ce1edc05a835f249a1974217411f99722dd435b873f27ad025602a83530e66056c3a58deb2c020144a379449023e15342a5877506260dac10e809504c61484908421d808e012417e409586d62a0c1c893b1033e036406f864f04f60ed40ec841f012a00a20e5ccaf0f6e32a20c5c511055e02e4399856d090232cc02a833b28de2c5c1088325106a1fbc3f392bf10664c341a984f3076a28740779601197a288c510841d08b61aacbd5874b0efe056c0ca857103524c0c0b683d30aae041432e8419012e135437c855f1d26332c36984250d0a0adc10e8b7f2cb654440c5843f0166020424887db07861f040e586128adb580405c856d0fa7498c65e456d8a220abc05c8055067651bc9318b17196631a410896370ad9144605c805506a6079405c805506a601445ed8461ac0222a219ec211102a203c40b87ff24721f9c11c94cf05620a1c1ad970a84e751bc0e294d906324e0205cc055067609cc19e82af0172084408581a8867b09cc2d3833d017201541a9805128de1ccc23085610f221a1c3e987b724c6302c3e38bc088c309cc2d3833d0af109ce19e805506a651bc23082730af25c82139c0b9067a02b402a810b06a60cec13988f92f96238a139c74b01720cf4399885d0c4a151c3b6830900aa0d4c19d8051129224fc40a885504e62edc5fa8bf125662f14167c5930a2109ce3a587330a8e1db418480550676217431280b912920cf41bb841706a609cc60584eb09ee2b9a139c05506761d2c39985470eda0c2405c833d015a21743128377070a24fc40788891292042caa0835328de0b3cb7a85690bb658b413980a1177614445d8446181721d2c02a833b0e6611842a3876d061224e4407923928c91ff606e95208f475e5411b46d781421a3c10884132d1e223c44988550ffe4c3c21982390dae25ba39bc4d913d5118619e80b90e96015419d87330ac24ffc26796fd18750cf63a5805506a60cec02887332c020cf42308cfb099e2ffa230c33d0e6601543a58deb2c020d4c3bf873717de1cc408584d90f4611840ad8d8b1f8a0ddc1bd876d1f7214dc17c84f51f4e498c43481772fd2300a230c05506a60cec399877508c21f5e1568b528f4701541a99601067a1cdc5f7810b24c61d3e02a835309b21cc40288c0301465cdca24888d0a6e5c0a39bc0b90d1e0cf435587332c021d2c02a833b0e6e1d3c1b0926319fd1d3e157810b0e62533c036883119ee21b4409893910ea0b4a39bc74b00aa0cec39984ce886301240ff807e867b015405c833b021610c439b833d0e9d1e6eaa0876c8f27220cbf2474f80aa0d4c0288970859f1ccc26784d902161cc423082cf0c4a203c4a488890aaa1984c04873f0e761d3c5aa4737a50e0152303c10b0c0910c6218810b00aa0d4c19d860524c62fe2302c1952f8e5ab444944eb8bc20c2418998090e862d6a230c10b0e621ccc9c08769061214dcb844431821602e402a833b067b0abc10881a9832a55ac19240b98e96015419d946f0e6602e40d484cf086251bc028873300aa0cec2678946835302e402a835328de23fc02a835328de2b8c02887b715d102e60d4946f017200343a5805506a60cec399895b10ba151c91486250eda0c241bb9541082e0cf45608ad9055a4d54450893e867b042c2ef87310efa0abc49c8815101e26749aa8aff158608a439f90292046088627587d483531ccca37805100aa0d4c05694490a6e11843988ae3021606a427a84d915c106a643488892f8e2b8205cd46f00aa0d4c19e810b0e620cec570877b09b206a41d184f910d221cc40c8221015a02e457142218e622b0415697e5035e181c57385e10e861f520d4c4d90ef651bc02a8353067a1a94398874b06761ccc3bf922f2a22182431981af034a06a4573855f0bc2088456082ad0e86136e9e297e484431d2ca2483130a320c0a05cc4d907461e6c27c4095844202e40ad8094867b1ccc19e960100aa0144a3784618e960cec2678b2708c22c82267c2af09b2555c168433d855e1d2c02a833b28de1ccc27b833d15f2178426d80ad0a8e2b0c3b68af30e8651c219ed3ff067a1d2ca3787330ac202b456584d92d1e2224168433d8e964ffc39985610a8e1db402a833b06120abcbc9893e86472c4c3db82eba4c62c5a0f2d26317bd05c63a4938080ab0bac92984cf02e2494c17584cf00a2340c02a87b719ed015619182eb03ca181402a87330f2619ac929938f00a251bc3bf87370e96217494694d9067a32ac68183490142)) (q (ReplayFast.packedGroup 6 0xabc65994970472072e1928c2f106a580495f980f197901b60518055062602541a9833b28de01b41af862b16e208441578b7303770c9498b88ba80db01b435b80a3012a1ccc1cc81cb1942533c3db85e1106632740dd895b1842104c64d41cb81460e64108806d00aa01f43c7833b00a21ccc0ae8cad299e072c485883312b632ac3ff87a318450e6604a80a300aa0ceca378399161101b60518313012a01541a9833b28de01b4584862b07330574585406d80aa51bc04a831300fa1e3c0d8879901460c2419d80510d1e10bca378055012a01f43c781b10e92028c19d8733073201b4655439982ba01b464f421d9f8a42ac0b18ef483631ccc1cc40a380aa01f43c78313012a0d4c19d805128de1ccc0d88bdb15ba498c5ef821d0e92028c5eb83998c661a7c278922f0d96126a051c68f17a21ccc05184df17a508765ed8bd1061213a45e98733038b07142308bb2838b137c2c09389111e21543ff81c48363498c0d841c581421a3c2c0902528f61b7c1d194d1046506c610e842703620c4c184809500aa0d4c19d80510e620e643bc81c5180e2d5c5f482ad09ee1cfc26b893f2e962b9a1ccc21d084e06c4189805506a60cec4618c0b09ee2b9c2758bf8838b087421381b106260c2404a805506a60cec0e28b4f17ca1cfc15684f715ce1784c048be0838b08740d8807d00aa55041c1837706260c241a9833b28de071411b82e98142042c1a9833b2d5625b210ec05100aa0d4c04a831303620c2419d8399043a2d5c5f482ad177e24fcb00881705d22ffa1cccbed11862f0449f9601102e300c174c8711225087604a805506a608745da82bfac021edc5f1421d80fa0154aa0838306ee0c4c18483530676071447c96010f6e08720e2c73d09ae1de40858731127e203c42487d50f6e17846ce8d9115ce1e8436f86211b5e36942e08bfa836351bc028805506760d4c04a830906260c642f681c50e5a177caa0838303622d5c3dd8be9055a1cfc3bc84d72d3506c639685df021606c40dc8fe505aa1b6cbfa881483632bb456f82370e7a23ea03ec41f00aa0ddc39987910cd2594418c946f27fe0714355954106260d4c03e8509036208a40d6857283632eec56c81ad821606e47f8407d883e4ffc39987910d5601f41cc871309aa01541bb86692ca20c64a3781c50d0e55041c18313012a0d4c19d81b105d20afc0d680a30c550ba62798aed108a302a0d8d3ff0e661e44355807d07321c4c26a805506ee19a4b28831928de0714aa0838507060c4c04a835300a206c427982e9075a46ac8c391572062140436f816323e258b479742e98e620abc3be8ceb1746042c16887451b521f520d8c41f27fe1ccc3c886ab00fa0e6438984d500aa0ddc33496510d0e55041c1831328de06c415fd805001a106442341b186be1df404a805506a60ceca378733035a18ac5b885df0e7a1cbc15787d527a106b602a835328de260c99c8bd681471de42ef88d317a24f44397873d0fa901f602a83770e661e4433483190ce219ac1c18313063602543bf80a30ebe1d9c39181b100aa1ccc3c8835306261dfc33580a30ebe1c8c03e83190ece0ddc334867107060c6c04a854f035a19a430f861d14860f6c05d95208443028478541b18aa60ffc30e81ad84fa062e0d681e081470c4c02a837707061ccc3c882210efe19ac3ae87230cd219c4051827d035a23ca051c05100aa0d4c04a831b06260ddc1c183850e661e44334965104421d743bf93ff05d2028c31e96c90cce19ac39186710cd2548413e81db01760afc2d194c50362062a051c77f0e661e4433587230ce219a49ff827d035a0afca6280a285d31d7433485dd0816222cb6487fd0c61088602a83770e661e4433496510d564ffc189830906a60cec028946f0ed21d241df82e9083e08842b682290a220abc62b8c59097a314a2b6cae7177e23e45dd84bd15b11446189830906be08a45b18b6516c2189c15789b68a1301541a9946f13062ecc1af8b5c8443107c39987690e9201541bb87910cd259449ff9541070a0c4c184835306760144a378221130618ac21784e995ce234c5eb8bdb097b189c4a4442f89d20d7c1578b7b16ee1b6c4a442218e661da439c842f0efa1cc408582af127240c48208da90442203a217c7330f221aac9ff850902161774818962d084b0eb4423800c883f1ccc02a83770f221aacaa08385070651bc9a184198de65482174c055070a0ddc17491510b7247a2174c3130e661e44334805507060ddc2d3965105d10efe02a93ff0e661e4435583bf0ce219a41c1837706320c4c0139536876b42d40b98f7086471b7c94142e9812a02e42cf805506a6056c0288807223a1b6c86d42b7a1ce3f3c16490c084c7178435a8060814702e405184fa847358dcb464237855e22fa10ec2af0fad028e2cf90ff0686028a0f2c59f0b3a1b3cb28418ba22e16e485b40b98dee2494672858319fd00e61af8038815b0abc25e4095812a109c05c805506a61ccc0c581e5015a2f7cb2884170ac219a43c840ad817201541a981e500a22f6c4548095017201541a9946f03ca2b7405080ad169a0d8c10e41e583ca084404a8055067608dc90987e12472227211bc09503ca02840c580b9046e1f4c0568417104e087211bc1e50422025405080b900aa0cec028873306c234a441987ff0472087465c8039196a) (q (ReplayFast.packedGroup 6 0x30c410882af099e1b5c0dd87390e9230d42f0885283631ccc0e2895b055e1df401c8731012a015419d946f03622bc458c84d9099e5a3c11c8739280106c60b882af0efa00e4085873100da015419d946f0e66135c39e81b1001a1a941cd81cb164a17843ea8411101e1e4a0e5c73d055e160448e81ba836300e4398810b0efa0abc0b8873d0362135c2ef87d50e6607144ad946f05a21d343a48229101106c62ef83ad082105c639981c512b60abc3be803902161cc4028806d012a51bc0b88b1f15fe135c34681b1001a177c1d6841109f21ce44379381133a4d920d8c4d70e66256c57f877d07362d0c59587f5111a5a3a0b8c733038a256c157803900a201b402a833b042207340b881b10d4a0e6c0e58c4118ae17843a0885283970abc3be810b0e621b5c19e8d0d2fca17843a081af039506c6399895b18a61b5c683417189ae0abc08587310f8e268c0d8862502e2315a0e6c733038a256c01c8731012a07c467587c71871071601c810b0e620254a3781c5039a2c7c0f887fb19d507360e2803900da015419d81cd044209e4690874104e509e63a4839b09f64e02139c211055e17844298cfe844307341088039055e042c02a833b0351073601c81c502161cc4a378b350a7221a4444978b16550716157877d00721cc4028806d28de1ccc35b81c509ae1cf43db81cd04e61f5474588e904420b42139c5df0bc200341cd8b2e84431d340298acc839b014435b807d0389072e30483a308210716157803900da025402a833b038a0e6c0e58211039a337c2f0873b10a6334a0e6c7b700a1072e028809528de0ffa0e2c051012a51bc1ff82af0072042c028806d012a015419d8733038a06e44d197e50c4a189c4078775270248e43a48e671709071602880950f6e33720d8c5df055e1df43a096891001028e14d839080c3135c13c4039a8de01842f689830072028a0aed5e9244a5932056d18323820b2481540a3812a51bc05189551615028ea37809516121cf402a835315ba0abc3bc87df10620d84af44039a8de015403085ed1306014403683530e6606e401c8977014651243a687750f6e10341398bd506d6256c2a88bb315060e44a1e85cd0441028e02a8353012a2f4435b833b0e662d34469805311d6485c4ce841a807351bc02a80610bda260c39785df00a2025419d821101461d3401c96010f6e2dd4654963b109900e6028806128de01542f6898301461d243a6821103720cec01c8801121622942848803244d00e65bc80391851028e344873301590186028809500aa0d4c19d946f0e6601845e88add17be2f5c35281c517a50186028809500aa0ceca37806116122c5c58586b70e7a4f5a030c2af00a201b404a805506a60ceca378211014613cc653839b1996178435a8cb3292e01840e540a380da02540518c9f073632842f08c9b0d6e018461096010f6e3272051c6b700fb1cf42c7924080a3025402a833b00a251bc0ae807d19462c4c66782af083101f60ae877d014601b404a805128de1ccc1578731036201f45698b47163a00343a6873d09ae0e6c1689691167d01f6028815d055e028c04a8055067608440e68bad00fa2e1a0e6c15d04221ccc02882af012a015419d874d099e335c26b96b705a106c60ae82af0efa028c04a805506760144a378733021607343ba8625134606c45a341cd8ff62b4a0d8c10b0bbe1cc44d18b1d09ae1cf442788b9133a21c49aa891315f65804598415d814601b404a805506a60144a3787330f762f6c5ab8be915d21dd4312815d0736301c2fc87c711462efc438960112262ffa0aec7330eea5124206853700a201541a9809517d21cf45ed84d70e62042c3bc946f15d22b9c2f0815d055606c460395270f8e154c4ad8bbe83631ccc3ba8625289214dc3a6806d0efe179427a886f261a232c0e3830305f2527a0aec7312681028e036809500aa0d4c19d805128de1ccc15680a30f762f6c5f48ae90ef21cfc085873109ae057457385e10faa203c43497e5035e06e460386a52d4a18220aec74907364e044308c068147015402882ad00da025419d946f0146057458e8cf307321cfc41888132fca06e4674839b19da178441d8cd682bb51bc02880550676025403682ad014605745a3982f036234dc3a4839b2702218469841b189ae1cc43be940d05d505763a2946f00a2015419d809500da0d4c15680a309ae1cc41af86ff11ce06c40e6835f02ba34220d8c35f0e920e6c9c0862502ba255a051c7331626333c41f930f247223bc0518cc70e920e6c4158cc081470734651406d812a015419d805128de0c2418980a300da498c0d883db014651bc028805506760254189806d24c606c41598ca31626333c20cc211037632ba1edc73105661df449c880f103248e41cc84d70e8a1c0c331832487332c7441f8cf283632eb45698b8704220abc03ec1bb171d01b6051805500fa1e3caa0837706260c2404a833b28de01b41cc9263055e0f6c20c81b1163e0d7c39f810b1b3a60220d8c4d9055e1cc40d84419855e2b5c564884b03750f6e56583db16310ffe3db8b1a87b70abc39884d703631d140d8880f127106c63be92390faa177c33185e1001a4a940d88b42877f135c3a294148733028c108806d00aa0c2419d8939055e21aa175c8312f0d01b6a37806d05d601b4051809500aa0cec1089263194e) (ReplayFast.packedGroup 6 0xed40ad89130656145427448f79bf205f46f448c18f16214a40cc2791bea5302274c9092c2a05f40bb9092899313243db8eac899338845d7436d8daa132447b854b229e23043a5854d09d21e0448892cf0f5a20641b68369122e243a48ec17702f63d6248bd7af25461cd4012958292231d2c28a851f12221d941da89139152056a488c51f07220da4487c15b076913a636a88f709d216847638e6f1c3513a62d086d5118223dc487876705de13a2487d4910daa23dc2a5914f07224b5c13c490b865609e2484d7bd22cd0bbe3b2854d13ee0bbcbd7490782f63dc21ffcc790afa0ffa480c18320b123fe3db87b9305523ee021803d1f3d234e4698eb6892f19d433f84968c931cd4324876a91f3464cadf853491ef102447ac0e709a1238e62487b31895234e36f8e6291830374c1848bf891e3a1c249c67b0ce6124a454c7832865229616e82db20f515ce2b9890914fd22868dc88f7240d22768da86df240509369018f39085647ca125c24b207106fe126927100ea06fa44bc5e90bce19ec33997c4910719a4338827c90eb07e472b82fe90e73f348798165216921be91a82c3067121aeb1186f290c3457c81e81631e6520b6016882c8357007c0d588e490af48d4161833490a742d488c817720b9119e23391f4909f44fc1648fe28f470cfc60044fb8f4645a2274c4fb0db613a47c1484d8f5a1ebc38a94668a73136424a407182c601c227dc4fb0a723d44840446788ce3e82425c7930dbe01aa3c9cfc90f2642c23bec77d2149212638495290ed50aee15d80288f1f1e3c8a646cfa62a4964367484586de090241fc05106fa0902035c06b214920ce2b187de90571ca44f84101808a53040418100904f40f436f900290371abc12d48198cd25df240ad0591eda05fc87c4809a1b21b7c88747418e8242d23fdc0e107bd1fbe241823c8fcb0e0c6cc47df8fde1f92319ce610dbe3ad2275c6332159014602887fb09d61f7a403c29f06b1200e12496848fdf1b7c3f747fd8072159a3fdc6df00a11fbe36c91b68fcb46bc36d92048d53463c354903c8fbf1b7c858427984f242d23edc63f00fd1f6673489930db639723ebc17502f23d523e9d3430f824d0c0ba872c8f8341b40bf8f7e8f1f3c940b1902689d313a43c78f5c80df19c403747bbac86113a3a0c74121e51e8e82381631e751e463c891308f27058c77b46d78dae3d223c8cf1502c6400a227c66b0cf6113a080c71f0e3a04021f6c3ed09251e3e0bb8fa4876b0ed482e477da09a05dc86d4279a67a3f32139c27904e65b8c7dc406b80d63efa3a7d8671a8e61946a2474182ce3bea396cee702c63ed20d8d5470361092e0b18f30847f08fc12586848e27577c0554703a2d2477c0b290468dff19bc9fd46f78cd25c12379c6f70de63f7a37bcf1f02ce059476e46f3ac7e3c0a36bc1631d9d023600f808d2a6d1b3e36893dc8d73420c8dd82e72331094612895d88c1318247e88fd3058a3f52354c2c923991a962ba8917030a37347ba469f805a00c40158eda8d1b07cc0f68fe68cc705d4816464f85ba0b9c8cd461d85ba0b9c894424184821872080c101148918ce7b4817320a918ae0bd8f4c8c3f44440bb90588c3b42ac7af817f2091185e16d90608a2f05d40bb90fe838725cc0e185eb0e45020628b87d90101184e02481fb00fd17f62fe90730596420a304c617058e0b2489045fd858e17e616490748b0300f47ac423189be08c22bdd0cf02fe41322bcc5b3112d0f8e0dd83e28ae71edc4874241848205e40ba8f4c8adb1eac2cf453982e605dc7c745119fb61b647f14509808a035c03f44fb9eee418c0c0913289f317f43584461826a118227bcf3f1f7205cc7d344eb9eda05cc82c44e982f605cc85044bd82f605cc7db449b82e63ba2230c139025a41aa217c12f027a3eca20fc5270251106e350979c88331aa439a922e88231e0c3bf87b50f6e006460943ff8ae215ea1fcc7810b3d0f6e335867b08a50e662d79044867b0cf48d181ed22ed0cf60f781f322e10bae16382cb22e90ba62928a1e85a3170422186f4857f0af41fc42ab89b2139213cc27302ce2302137c367260a1434a89826e84e73afc7e14241a0a642ac0b98f6684733d7c8248181216d08de39a8b9c816f02dc26284c714b2199c15383908453151c53b42218e62518a0f8c14f01ce18c20e6c4df0b06155a0e5c2170bca1aa434241c5a8764a6c9ad400f808a003a0d3c241034e06f20ddc139027a04fc7e941b18cf619cc248409181160244140417181b256742439668812b03a4372840b099901f6a6194f680db05442a940558d9a5a0201cd263007101467b090a502e6413201cc17100a201f401c810b00aa0d4c19d946f012a2b845db80a100da1f940b74095812a05c401c84d70b02155c446806d8ef2014401c809509ae01f4085873100da01541a9946f0e6621b427a853728921db43a48ae70fea08dc17488f882e3014401c807d021601541a9833b28de2bb45e097cb17f1014601c807d021601541a9833b2c020144601860517f10146b00809500fa00e4085805100aa0d4c35b87b717de1d3c4e0409580fa014404a805506a62fb415f946f00aa0d4c03e809515be00e4085833b176a0284b558be080fb01440b881b10d6e01f401c81710362042c35c873300aa0cec04a8051007207144ad81710362)))) (q (q (ReplayFast.packedGroup 6 0x1922158c0390ace0ac458b94291b0a0eaa158c64129b2189426187d328fe237c3f3810b035a06541588c5287571894320945519890a5605286a1052a216a1d3c10b037213d438097e4852b029405387670756586c41e41a9a9223344c158b49052a159c62d81a9108e58b460842959a4e334429b84651932554468941618d220032053c3a700720294a48854d0a960cec1ac86a3205e029c2b3816108b2288c12cc29517cd058635186ef30521ba4b0f86c5286a54d403a827904b205841dc84b90382147600f974888b31a8c8178459052b1a8c36392e72c3e02a414a44c3989613fc68d44598c8219343128be7265e13fc4e940a7814a00e41ac86a30a9a029c5118458814f029401c83590d46216c3a580a5292215343b080a7002a018c53f889d2c36042c47f445990b6029e351864117ce130c053965d08a219e4ad0825887571a8426192e6874f00e4668982b1a4e0cec3028d128353316c66883c1302a34ca068c74b2bc2146491540a584da14dc05281a907560344a1b835128220cec394878911b621b43da810b09ea136467d40d1875602940d4826d0a6e5244a1b803906b2089c19d851d0072159ca2887b514de29c462382af02165f8c34b836d20063f7c46d813b03e60344436936d074e11621d5c0a503520eaca488196875709b401c8ccd0ace524408588031fbe0dec1d54803832a348a0d4c03904da0cec29b8d3b199e316439486970f12236c4368d1109b260bc27a40a584da0cec29b81a9014a0d44a4881970f6a32e4598872b2852042c46d886d1026116427a83a30e025f940d7886128ed1eae156893e832f0d4401c874b04da348c6668b450216065c1bd8385276220cc2be87ab06c62eacaf088750a3e206480247aba0560e7c8164197807233340858d23032a15f47ef839f1fc102960d4826d067602940cb94370a3b063ca28810b102d065e0d480a504da50dc13681a9014a514419d82af032e0e4418483130f6a2e5c085893f06be0db440786572a05065e1bb835b04da06a405294510e960cec3da81970ed61cd468b850190064cb20cbc537067609b401c81a9014a51441ad87b502160abc1ac87612bd220c4987886d1026238422c97e5265a0e8c0d788cf1a2d029601c826d0676348c666819701490eae666810b0ac614748154197831e042cab5803918261474af440a58072333460982af06b2089ca48874b067614dc052819707220c24189893f0f56203c91c8320832f042c39882af00722aa4556833b06ee14043b588310e6a21b44098d2f08b20b4c1d581b70be6213c0cb9006814b00e4666810b0e620abc3a5833b0ec21d9c1c885011062204c16981af014a227447fc1951f7114061ad95e8835300e4136833b0a6e34ec667872903520d44c178b472852236c436881308b213d41d1870105a606bc28088618d4e512a0d4c26d0e96305466780391a760cecc1781a9031e205e157816b0fc21fa491c88e1288906a615780391a760cec29b81a910c20e441848765127e0db440b869110e234c422c83a32d89218601c8d3b06ee2184945876a83530abc01c8d3b1a4a1d9c1c888610cae06a2430c35b23f6200ebad88d48fa72bfc27f800c849f093c39a84b91cae4a9a3d5cc1306be2eaa28ec3611825127653982ef956e1ed4557426d85de09b436a87e488ab080472b43dfa69e08f2136c03907bd099613682650c450f7e177849d06f20e1c1ef8455100614742b3854d10c2147c3d587d290c3123c29086aa8f5b152c47f449d85de0e1c22a93930ace0bbc40183df292212723d5d26f048112763d6886f093a218222ac2ef08aa14762a5804511fd11562a582ef06f20e1c1ef891d0a3e147448b87ab048219dc33497a70ac6115248ec2ef06f2247248bc91705dd2476a78891690df21bc3dc87b7193121be64387b319091aaeb0a891d213e05cc7d143df87be21bc1a9815a87bf1b54177840925da0de41c39155083a0f7c437877f0d562482437c91f05dd0f7e45f82ef0daa10248aa93af05de051c023852308120a7c45f8379070e490c1ac80e908120f7c13c870d10dd248611e8240923f1b5420492ed0902245e2b988ff8a9a2a0a2bdc57b1ec123de336867f08a518ae8e490370592462a26ed0af1ed605cc82b4239847213740bb862a91c710749a742ef8072158c17748d39bf205ec6b648bf8072158a44ec8912ce1145647b8dd485df145417786329067037cb0d482781ee501a3d6c8e30f6e1ee462d45158e960bbc01c891710661d9c1c8854d033e0364469949110121d840ad8913065a14543d688bf104e227447f8c7890670bbc01c8832922f0bbc96b880892230d44af248c39ef25a62424c71110910f8e09a83e28dd70d7c63b42bf856a0afa249c2af11850dc61b891da836306c4249442f826a10ba30cc4030c31108e3a594748573108c15c409b98de026a35ec217302d11a635e846889d315c437540c581aa03121b6c72b29090bbe2a6854b05de587c36a85e50bce398436d8ec911160e4496b8df285df15342a584e9008e0bbc06e866706d920667f9822d1dbd0db6921961f0722248440c42ef89d2148428f836d0a9a125c177961f07220be496b90d90db6446a460c7b70f6632ea274c36d0e961534b0f84e908fe11ec29a84e7118113a62a6961f0e960ed4274815b0eca243e195839089d3) (ReplayFast.packedGroup 6 0x25d61fa8542887b406c164917e80af038402b843c92e7137c24a4971a082458c0b18f3692df0d444ba9653038125a61a4833f069a2baa4b3c7b70f6a33c24a0c34d1281255e3dc8cf292ab1cd432383b692a7403c89d81631e2d252677790d1085643524a3c27906564d0a4a2d429162522e646d88df10da1f9c110816f07465f5a3abd7ff2fc50ec63a283b08ca7515464644db91be1cac8fd865311710f16398834909b50dc63ab8370860f0f1446e830711b525061a48b48927f1b34140493d82160bba26dc5df0372136a1e7c6cb079e18f4b6641d583aa18fcb3f492b92fa0552183d30d10f20c1a494c6572751057e0af96b4860f0c1c95449258e8a254a330c72b069a1e244a988d50cc25a52491c72b0db924864798768907723a447396f3107511a61e28468864f0abc193491f8e921cd4a6a424b8496456248ec7832c19245e3d98bfe8ebf1d7c1c8490b9c3a36c40b18d6091ff3cd481f816322c10f461e8893d1e0a059476f4081807a020247ec2b327dd23de38a876a919f42ac0c19048913b10bc2308fdc8f830a8c98343db85e20e8c1ed4645a2763f7c164912489a301ec03984d0877743f41dd8f7088f31abc23c8dc908a515e62bc86448397072c10b8dfe8af315e43e046458af245942d7915c8c871914321807e8f5b1eb48594875808e051418a812690c33dbc87d817f20b5216642c80c701863bba42ccf61019a3b2a427c17921691f963f290b6908f1d343b6870d060520f62038430903304cc09c813f1f59200e87f81791ee51f9628b905f0fa705f482947238ec61d7439147c18b6a16ac8b047ada1f605e47b747a3897a3d2a396d55304ad126e782849b1da11ba67ce909502e6454a346c34d0d1909b613687c12dd11b5e1a687a28d574f84aff434386865d1c601469b8cce0e4a346c349166519de3a695e0860b091c9c142c381c658b416183048b7b3e2483b8173224d16ee2dd85bc8cc7038ca4e464995ae0d7457645bda81602d22ddc363016916e618987708b63087c1b395ec82c31a640b0451b86c20d8c5ac44ffab0e0214abe44cbab62230a261c4cb098616b42d891fe8997458c8b385a922bd12e625c85ab0b66458a261d2030b6e482225cd2090b72459a253cf8102fe41ba22cc6a325b10eae36284af07561192228c8f708a25a8a219c72d20d9109636b8f7e87e70c1437643e19e1e3fe40b1912c8783037426543bb82fe417214ac6c72e821ba20e1c1c3216909b6136817502e63e6a136d09302f23d620e1d05d02ea43f20cbc6631f6d026e01c94910136065c3a5870903861dacaa985631cea38ec1648daa83871d9c9984197852a026c38e87170bca1c243a5826d06a2070ca488197197251dc0858d8e832f026c14a867329e603bca4887e50f6a065a14ac09b0bca09b419d8537052a32e46918d1719f61ca434884d90f12236c43684f5021632e214ac359044e026c339826d0fca158ca488e611b56557c1dd8ec511320a5407743bb85e200c428f851b0012372caad8eaf025a0f8214ac7b50775026e04d829d05290eae11e8490874f011c02288ad04810e66022804b091d0a56136829514e61eb404d42958072158c14a809b0a9a152c1cc851f070e294c02288ad07690e6604d82950ac615342a5838714a60c8e02380450d550bbe26c9710852b00e4931809b0a9a152c13682ef150509660238240849f1a444e341ad855e14e20d4c66f0cee1bb2068c2ad1055029e21c86ec814b0abc41d409ba4c6029404d81a906a20a5405380d1035a1bbc24c87b5184a2c3465497e3014223f20d6c0d1014e152c3a580a503520d4414a824f013618943da8c25161a25a465a40d1814e0a542a5874b014a06a41a8824f078200e42b3809b29220cec29b872901a21bbcb1687b50562236c436810b206213d421284d91875034605382950a961d2c05281a906a2093c1e080390ace026c00c94910a9a0cec3b0876729b203443da825901825ebc0d6810b094e400c80790311f6a40f4346803f02620fbc19141ad86a258b4073890b0721029e14a854b0e9602940d48351049e0f0401c856729221534136833b014e1bbc24c81ad185a32ec58a8cb10d360284b6388590fd2484a0d6c03906a258b434f83990216400c807904720623b740fa83f3019a10946288afd074e06b40fc88bc874f27245b3830d25050e66b16838506320ddc007810b26863f7c0bc8f48814f152c3a580a503520d4414a824f0072159c00c854d0ec2536406880a7185a2c5466180a103723c2cbd7943d015e26ec1da40a783521d84068854b0e9602941a88295049e53643b386370c9a0f0401c856700325244053810b1fe2400c8188399207a58b476e822d001a0eb457e4399a01e3fc40f780d507de16ec1cc8fdf0a3e4a241bd8fb5031602b40988ff9114a16f2158d47f265a003214ac0a50d42216c05286a10352153432686c706ce4b9c00792ae8353029401c83592582029401c83590a9a06a212cc6410c9a18945f3933f09fe26ca0d4c6a3205e1b1c10b8e2b04b1029e62498051a31026e3a580a5292200e42a5833b0a6e029c1a881a9052a159c15886ef093258b4127809b162e30bc6628699285202840dc88dd10aa1ffcc09843281370e9c57f8941013600321d3c72928fe236c4368813108e0e9c629424f80321cd434e824f2b36)) (q (ReplayFast.packedGroup 6 0x1194aa280b0851f094402c82f1074619ec33584530ff909460cc809900b21c4438e85e70bd209446bd852f073a1c743888d7b0a5e3acc17883a30ce619ec62e848d0a06529c6368dc51bb1066602c88bf1be502661478153144a37cc6bd81990cc628ec38887090ed229a475082e505e20e8c2f287110e121da42f3876d1116106c04c82a485cb19f4335872c854b01642d1428f82a628946f98a3b05e20e8c042867b0e261c4433987090ed20a94c2142519cb2517c71841538072158c02cc15304a2543c02c82f1074619ec3358df30b96114c48842518f36054a0e8ce2d1ca1054e02c82e502a628940e885470ba2225c6f995ef1d8a3a7c2bf8d8283a301640a98a2505ca1c44339870911321db40778ec506fe1e8474d4153807201640a985cb05e20e8c33d866b3089054e0a9803905e20e8c02c867b0cd6173cc22415387b6016451982e50e22179433585e70e121da43b68a691d42082c445921d098e02c6afd87b103d6140c38487110eda0ddc333815313f10166058949100b202c40e88df305ca153c2a887110e12176407188ad0ff60944333876a84a3056c51d86730cf619ac12841d18cf60b9402c80b10a8e0bc41d180df0ba2113c38995b5003a360c76296730afd016605885470a9e154417287110ce619ec33587090b9a172c317889701de01646bd815b115a529c3fd927f03a21f64c2195e504a30d4412841d1a53e38746c381bf82e6373a02cc711016219cc31780ef0a8e0b942e588970b9a19ac3848a671bde0164373876b0706264c94f8df680b30b9405885470bce17a4be185cb0e2219cc31780ef0e12169c4888897294e074417885cd1bde0fbc2138a670a9e15442f2866b0bd61d9c38f804702461fec00e927f1bb601640df984313de12949358865044e202c36f828e8e3f02c42e682e50a8e172c44b8633a94e08e20e8cdc50b22361a058c0b1010a0bc41d187110cf61c240e8863301be5704389898f0ed118ce0e882e50bad074638880b10cfa1c7c384863303a21db2319c0b12c3a0f6e17285da8083010401f8dba81631c44339867d0e121db405883891bc60dfc13e40b185ca176c6f980e3088a02c42b242e5948218cc17285bf149a37ca172c7110e121db41ed814b24de0b921edc7110e1218cc52082f107461c743358a33144a1d3c2e083db122300e42b2463385e20e8c38886730bca19ac38489110b7e551c2a8854f0b8a113caa795b50ff606c43768eb51d5e360c319845f1915244648882e58cfa0b9438f83370e121c443b683770671244638487110eda0b9433e871f12220cc41be8a4114a2244404295190e221c243b48a43aaa629aa488ca4114a20214a8c87090e221da417286730cd65e9c376984312210b963848a430e2216fc3b6954105c929ae339867d0cd61bb4c2188e485cb056c52082e514cf55e46e940b1ac02517c05842e58e12290c38885bf05ca1db2532c1ed03ce388a528c7110ce617942f387090ed217743b6840b1d42198cbc8888a8f371c24388879a949b2894523c7110e122916a87810d0ed929062e387090e221db452085c31487056c6f94a418cfa1c7c1c2837f06610b8e36982e289a701a403184d289072894bd38df2825f04bc70281311b7104be097813b1b7d08f624186c508fe08f437640a78d42029c342469d8d3a1a84a5495430ddd26361fa898c94770bc41d180af2cee113a4f8c6df13e10fce36183f2946f28dc16e82db209528de82982e1218d13e622484f882eb413c0ba90a688e71b1434284730dd928ce6a98d471c0e05a46c64a25aa723862254c0e724e90ca619484a8941743a450590a8943f44dc170912a94335fac89a4a158e1a5474bcc4a0fa0a205cc7b24a0b82ea41421cbc0d9072d27de09f92f093eb2a041ac49f1a19a42940b28fbe93df07cc0f690ba87575b9c20e92fd075527a62bd86df1029279648a85ba93c7158c13c49df80e6044a4edc0df2e9d275e00e8110914b229486f484f909e3dfa107c74b0a5a2274297804b0c06083a4ead02d02c6454a431c3f510c5273e22f8974935f26bc86f477f8e96151ca2346b98e961ccc9c8809b0ed915ce3bf86b921160b848ce449d8ae612724e4d5fd147a1dc24ccc999216527163a595ff0a61270e2a39346937f460c8d4822d1e5126e63388e08936f12fc2b248a59de205a47e0477f8d720b7416d907881c31dfc070968528be6042327c64f114a421a4dad04502d23ce2308c0e30c2126ce3a5897693633eb47fa82e7201526be7e08165214d0496092901093531c84298497f8eaa0782128c78304a25952230c13f026e406a128d55304a111460f9897e87b70f6c4548450885f10bc23049a382c63ec24c8c99121452686296804b151d2276382870b0a5d210682288412411119e1fa83e923f11176233845d08c63e7a230c461113a04cc7d449999f96058c77c49919f7a058c776497f83ce430a1f1c97f21dd06ee1f181bb13210fb6b0b83ec932f00b40178fe8932344e409b813b1fb926361f583f123dd25d61fa84a5266e25d24c5c1f52da926262a6854b00fd1f6e31e87da8c2f185c8324983867e0d2456042eb9306513a162c2eb1fd60b14805498582ce3bda0d5c1a5035510f621e91bc93075e64b2a41bd840a06f24bfd0b102ca3f22092c125227925ee1fa87d092ef044c0889491298d) (q (ReplayFast.packedGroup 6 0x33646878bf70d6e026a097c12f054a1d34189876d0e0e0c7c22486b70d76303469a4449938232944088bea863f00241ad937d297e0d62152c2a50d6e33c460986eb016904be9848aa719ea33440d68c172876526c398874d06260abc446812f0a721fd41ad8c051a710a9628d89c1194a2fac39b8b888043176c2d28569261200841cf82a51a2632c466c8b910d6e135c39e8731055a014ca1888e91a1621e41d886211a090a960d686b7054a32945c484d90e7e0ab416ac83b24990a96a4d80090d6e107445d89c1111e22344498363133a21b440987e916fa258c4af810b0e6250ac28684f515aa1a9c29e853b06922e840b7945503720274316929305a906b69848cf519a22ebca4d82ad0e8a1cc4b32855710ee22341d887f51a66188469c4199801215942ed85a5083a06b40cc84490a1900863a68313284e00820d6c5a5083a06b41528d1119ae2fd404d83610cbe194418f42a5869a1a2c1b6874d06261dc43b686250e0e1c9439a87890f66237c3f388dd133a0d346598d072f12042ca2a816f11722cac04b8478835b15a415293cb0a9a15ac3a683130eda1c9439a856d19462fa41b081ac8adb4ecc92d869126d2301a2b5d3cb27e202d439f82ad13d6154e4158bda8a9b333c60a975524b65e1caf48b47175a0d6c29ac31306ef0a4c1c842a58ad21a2c152874d06261db439283770f662a9c5f68ca724b65fec33281ce86ef1a2c26f87b3154e4e8a152c2a50f662a9c5c5837717d90f7e95f88df23f506662b285db0b4a066439a802107be0db41cf43df8bb6169401083df073d008618988bd06ca1dc41c8802104ce09a4c0543df80121a2c2ed85a50ad21ecc1ef8ca7171614d4baa86cb25a22c7a1efc5db0ad20a9634584df273247ea0ccc56507be1c84aff819926de0a921b6c68b06d90a962ed839f00121e0c2ed82f7054a48d419c806f137620fa1efc5650bb60e7c00493970d160f7c1b6c7b31966336c5c99789069a042c8fd82ad124a236c1b696d30bbe0c24686891f1a0d14d66538cef09b21d0c33043df80121e0c2ed85a50ad21ecc1ef8ca72eaa52fc58f43df8d160f7c8fd451786fa1dc211ec0090d8a19c4341823d0921140e10f81c90671124e5d78c170926344c5538cf506ba25ca148c29108a913fe688858319e5133e13995b51ec9132ebb98986894b2bac56a83711681120e94c964c88ab33d42c18d1288a7163c635444f89960f421f7c99d261a232c695945516810f9e27b84ef09d50f8e16b811725b641ba1efd29b03990f6e85690b108563baa1dfcbf52a7a31f21cec39d1a122fd4250922528110e7647e8be915ce1aec4e0414b8012052c9e64377a4b65022178c7a31e810b9600480db07bd0a961be837713e20f8a148c5892ee90a3e05f8238837f06fc4554251a15205dc82842458fca233c28b87d2832f065c7f041d583aa09140be81851ebd091640190b683ab0754855817b1ecd07564019152837f56d40df823883a3275479541c98e1a28ba0dfc1272ac604a20d8c0090ec60bda0ccc0f50d5502de41180b6815f152c057415d8d9a07520a9c24508a904be19f84ce811b02349ee41018cb615aa077c0c91419038e441896081c321ac43940b18b1a0efa057c89d0c05026e1b0815c81331734b0d40778a8e026a02cc527024d01066588c671992068c652400980b201dc00481512c3e01dc004815100b24cd4339866b0dda002403b80590e2217942f387092762586cc1c80d90ed61dd41bf93dc801301dca488041001228cc533961d1d1238640b28daa801301dc02c80410812026c0a9981b144a038c6f993671476089c2418e6105e2179c2f497c31d5e0f9c2a981472ab6002409582f10062212436a8d2d01324db2020ce0f05e20e8c0578ea900ee016401887110e3a19f433585e70bd202c4070809b29be152c2a68a3314ce35ec004853507ba06c406b89bb0a120a4411381e324fa56bc0208203025e07249f189fd25250386058807700b219cc44b80e112161f3c44c80ee81c302c403b80590ce6226407080ee816301dc02c82f1074619ac058809b1466299c9c88563089e13fc51d40b180b21c443398101146602c43a741018e221c24057876b00ee0164080805902b64b1c2cf410194ce0e0c08081b103310406339867d0e2e04046c9949904f9066638886731c92168a057c07700b21d9c20680af029a154c02c866b0d72291c2b18df2815f01dc33980af113203bc02c81991466242c04d88970f9d066603b8673015e2264077840d00b21c4438e870901c2026ca6f854d14ce1fec0428a4281c3225ca5387cf1b0e38746fb8d7b037d02be707807700b21c4433980af14661d3c04d80b1a5ae15b2057c0772a8e1d9c02c871d0cd602bc28f86b9114e02c42b187ba816301dc20687110ce619ac384954f2b6a1fec3769843293a02ac00e95a31ad502beaa9807700b20bc41d186730cfa179433585e72bb660e437680b1089e37cc2419597015d02c633980b10f921672058c0e10acd01de388870900ee1db204cca6503a101deaa087110e121db404c80b100ee018c0738c0f26a102c602c87110e125d3c3b6409980b20bc4388871d013206640588a251d7a35ec2978dab1d8a38646e584ef0b5a141464e40b18072179438887090ed2179c3b6828f14d2222c1058ea104a228cc04c80590ace) (ReplayFast.packedGroup 6 0xd3404d873517ea340c1b288bd265a0c1c0ef8d0880af1dc431286bf09ae1ddc029805711d2342448f83b11a0504ee688868b037e1d3409d41bf86da34420d6c0dd26f100c64878392801b06fcad8905e800f00842e0800d0aca10fc25684c1097612fc22281ad000e056c01885891156490caa093468063056c64c8587136622aa003c15b051e0b5c18a82a518ea22ac85b9117220a3bf48739243027a00c41f880cb02ce001c87a938525ca436c0f781e921825ec486542a588aa22ac921836b04890a3e1528455092506b60108565097e12ec26084ad001a1704221843901a206b418a843f08860d94b3383912be222f4a8887f30ee106b60d68c75088a199c3b8853b1156490c088801d051d14ee222915b25b60f440aa832b065e10c4552800a835b11540d64009801252aa29cc0090c21029e00480a687e700241f94473801211ca288c009123914360048722847f002411f42c380120b0a22cc00908b1140600489128997002445444a5801256da24fc0092d15122e00487ee84df00241374275801209d203ec00900f90bde00482f688f30024245446f80121432235c00917e50f0600483c0889f0024bf8444980125eba217c00925190ff600496f087df0024b0943b3801225621cfc009297d0dc6004964e863f0024b03408980120222180c00929850be600494c085df0024a65424f80120be20dac009299106c6004922a81630024342400d804217042b284ad097e1114058800d02b606d4aa0815b036a490c4e181b0836b162445541b18f664a7c2b5874d0eda1cd4127400d816200842b28445088610e421f85c1097e12ec26084ad093203443d9929f001a0cec0d89358801b4a7c9f88557111e4afc42f88df11da4cb40da84150d7e11ac05982ef038a506c22780b506a20d9400696672a210bbea14844f06a22c4a0dad29f18ca5d54a158b02816300842b284bf0976130425685c1016212fc25d84c1095a199c55381b505061d2c3b687250e6a36cc3c488d5111248e42c38c69179e08a6b3686652ff506d6553831f0a9902c62228443087202c4068c0d100121e0c3338771268e57f40da861525c106d69df937681630a0c0da831f0162333caf89755168d06d619d894103630f4410c946081630a0c18f8ccf016a02c467941998d321a5c57f418d91a63752068c2b506ca0c543ac839105fe0c0408e861281631d140684057816221ec46c4021a4c600843a581b1033213f42d385db0452015c6588a5714b631fc0858731031a2fdc1b0833f055e57a4ab6953d106206440c986f910da204c11084f512725f940f796d0831b31fc35f8cb1021615a43c1809d172249344748813031a50ac594418d855a0d243d597e5061206e4aff81c90abe341204ec783062619dc45e8365056a57c4aff924303f20e44594855f1a0a06e47e88feb02f23eec9d58f4280af00840d881990aca176c11480570ad2027444992bf261e23b40c6941b036a1bec39d879d05de0c4c0e4924f06d624d419d8ae70a723322177d5e916b106d6a0d84cb2ed22d641ad8313300e4df20c6d3f71799015e2ed85690452169c04e92bf11da5d8402b409d886e50ec633405780120e7c35b87830ad21d2c27e8427249a0ff420a93a1111a224c40987f1013a1be437d873b0f3a06d41898677117a0d941c881152486149c134826700ae06340c4878f118a117c0b18f22836b0c745be8ba7285612941d98349174206e4bf2409da742224c3f4888d10da223c42f899d0d6e15a492687832ed2027418988bd056a57c43b895ff038e18942af837107dd027620a8b7d12c6257ca1584d902161cc456a822105de0d2434783f102de05ac04e819102f257742a1846f08d606d444083950db217dc31443fd8f06319c5b6943b06260ad4af8888f0ee257fc582899d0c4a157c32943bfb04e5b920d8c565004206643a582290362176c2b483bf06261db439a9761049e0d343d98bf51a060d84280424f8f664f2c92d936917962f6c1278c06877f176c2b49761061b0c341a6896d0f6602d439f83be86ef1ecc657430d8f664f2c05a925b0e7e502415685528363176c3d99761073d06660cc85651a260084984874b19a2136427e85a70bb608a4c15856919321cc420a969705de223c4468893133a217c436930f044206c45d783130ee21db431287351a6651545a495f1182e57a41ad83768363204c668873109b20ab4a068d39061a34ec0d88c17154e5e1a186c6a12a0106c63c183f1082a15a4c158abd19a206c42a1887f110a210c186849f1da650ac18589410f550c361ca83ca836304ac0c8830d02263f4c21781b10a210eaebb08564833300842ed822903320ac63a5813b0d161a446888bbd1a0d04ee659810b069a1ca45308a5d23f6237446d88d5133a204c91c82b10ee257fc0e4876d0c4a0eac39a8bf91a0e24e4a0488170bea04ec1fe81931c9d0eae3c1855f1a0e5154a158b2a85630c2418987ab172506662b483ab177a1cac0cc943b11264afc98788df056211245538789265a195cbfd8c0a85632504158444985460d444b78319072506660cc869119890eae2b4831f073e2a9c2a6431f8d1606641ef943a833331a41ef8436825f160c0974021801215942ed85a500421a8400c84650d8a540402b83aa825f50ec0e68ca6804315942ed85a50ad20664010812f1a26))))) (q (q (q (ReplayFast.packedGroup 6 0x7fe2c885871a25003e26986cb28ba4b4c0ff83172eda051c96e87610892003c24b83008893123433f8448862f517420692d303fe1d5436596c90a2201fc31b80770ece0c5c07484b12c1e0e4a288c5191421134ea2e840d25a607fc3aa86cb2d92152425b807f062f02ec24741dda8ba4b4c0ff8317023a12dc0ee4495808a012c1cc943f09a50ace1ec84f0847b546c11e423189be0acc1ae82310f0e12521b6c5c306d9142692189028a03249c37943118da60c4227fd0ff06f642da276c0d92e65059e2888e8e82031cc426c873f055a04020b2d0b721ea05940b38fcf1dfa490c17c8238899f003485490f52486133a180c3010a464f52267c17b099d0b4607b927880e7102c03988cd00121344168847d0161139e1fa813f0f99139603b923c890b18542429148888b11143c6856289831d2c3b6921b2bf901b603b806c897f1cd4a9841cb84aa1bdc37f81ca8977102c21844a581e21e2a236c15902b603f4236449f841628f2019c4e500661be438092bf0ab2199432e883687bb06740cd807e874f0ed4195967c80af151c3a5805710ba1c2c73e8771074e1bbc26284c70ccd0e9e1d3854700ae1dc4103874b10ba1c2c73e831b01362acc25243a78a8e015c3b883890a8e015c37785c90975015e01c8056831316240c442758d2e08fe395878880af5d842b2805704ea151c11f882300420d9c05b42758a8e0f7411f864b0c9a18dcbb08019104600841ac84c70dca1b8c3708ab3016e199c1d3811d093e09d4bb2876f0d79015ebb08565047e151c02b88230bb9015ebb08565097e151c11f85c900ad12fe2a383dd0c96193431b8a270bae0f243b943dd896a5dea1d3c9c502aa59ec1ee423faec22ef43128547062e15a4a7184bf008e1d2c02585310e4213542c98637047e267c4de89ad0e760a841ad8363116e252a11fc5472ec2538c5de8625062e15a425f80470e96012c29884d50c6e08fc1ad83a72712223c95f899d11da1284509935515090e9e5258a4f14025efc250423f874e151c18b8047009627142e1823e897f274c5118a630f962a5a11fc045008e0dfc45683ba81131a8420e86c508ca022411f951489770c5c4114021804217720d1cae717a22f4c0d18bc2894b1dc41c485dc8947208cbae42318e8a08c2180c3012545124e04d85d688ab49942524453813617521f4c3e90856548c27640078b8616fc0034451a5864c1414983670122603218bc047062d1116280874727f910feadf88f90a9614b221cc547046d0ff6180812887f747ecbf488d4846f00e465d834d0e56498c65e823717aa087c3c192ab195216248fd87b30dba235465c8c2511120c7c21b8c60846f498c21c823707fa32da11bd263197a08dc64e803919761b1c31b9325248a1f040e38b75161a500c99d97f2846f10fc1fe8cb707f632e4360875524c632f45048a03140e08dc31b920b196a1f046308b0d046a261a21fc3fd196e0fec65c9263197a1cfc9228b7487f7498c1fd443987f632e21fecca924c632f439d86bb27ae0d0401c8cba87f732f416ac0391181040608082d487c716c4973935707f90ece43b8512873b0d1c879436d8b7e026a160c6d327790a3e0fe800a85171e141d541c5838a13fa035c09b0a9e15440358313150660ca035c09b0b7e01ac2a8854f0a8e4f541b38a83071e1d7c1c88765050609120e2c5890b1e335a035c369038a026c2df85510a9e151c2e58a8302ba28b4160815d02b64f5411c80bb0a12524403541c5813615442a78a8324c60fec1b4809b0a9e151c2e585bf038a089c357949102b6151c9ea854f051e0a2c48a876707220ecc158cddd0dbe37c2145c45b084e169c122877d04720ecc05d82770cce1144145880d1072128c30f8e14851f056c319806a838b1e141b683e306b60714ab880bb0cce0d641c941c5837e071405a839d0a9a34420e2c68b0f660ac414781c513562c1a1fdc7850ac901ae455806b0f261b7c94f8c970b1a33ca1f1c359071d0db63c2896886ab1c3417f4283a6de14020dfc28306aa06fa1b4c09b0aa2153c2e58a530de21d9c1c88367013615442a78a530b961bc43b383930f0a27d21aac5890505009e01381e0861b1a5c3488c3c860f47ac8f184ef20590a961528a80856332cc5c98b2b07f62fe2152c37126ae4c7a147cbdf1d4a2c5a02bc0b7096a131c26280570d35077636593db29d60f640ee84e71491094639482af06821e240e788d50cca5ada100c2f70ed90346157810b2ad902761aa96530d5a0864a449597143601d41009700813700e4003409586d2213202bc0950a2d003612890f4800f00842e093a7004200342e0874b12ee0a3c02b80070aca12b42608439097612fc221844518fe03442c888ae801b0a3c02b800700423364148800d0e9a159465884ad021631fc04e86bf01362fda006ccd90b822e4408b8363054a003422288ab2486417a152c1172c3a4b6c1f18ee9212a059c96b908e851f015c0038d1283d307cc95c830e837f16442294057804226dc01085c1000e015c2b284390886111426084bb136612b40df83152bfa1dc44e1811d0fb60f7495e88ab05621ecc2c88c7c837f130425d84ad05621ecc0688c7d0b220c3209dc0f726ea4f049df4057800e00842b284ad098212ec09d87b30cce32bc66b8c7d253e072439e84d70d7e015c05a874d0eda) (ReplayFast.packedGroup 6 0xc4c1b280a302da0674072838b09ca0c4c0b6878303b21d3415a87712bfe157ca26984082db076433b80a30286063c45e81c706261d3415a95f10f060b5c92181f924c64c1497b81df03a60cec1c395e71d563a7c00d85a7008e13f446483e50ee21db44e4855f0c4a20f4392836d0b264de4226833d04fe09a410d828d2916203445887bd02c21e2446e88df261a1f9c465816d167e028462a427facc6468c2a091b284d31b7c35441d986ca19dc05182a11d560aa41cb40a386ca0c4c1c680a30b7201dc33b938d25ed028e13f831306ca0e3433b8783014601dc177812281470c4c1b28391117a57c413f831f0cee1d3401c82b50f0657fc010855f014620f497b826903b203dcaf28563089a1ac41f792bd0051028e189836501450c7e154815684ff22f41898365072219dc3a6807b028e49943b8873530ae1fca11ec14704fd03f614e92e70dde1acc441408986ce0a4c28582f9039501be18f84af011208f40374011802203f21b6c01106d90da600884a2866f0044229432b8022124a191c01107b9001e0088006862b00441b4409b8022026a035c01100d507c600881f0860700443ed430180222622171c0110c850b06008880684df004413742bb802212da05bc011016d0a860088822853f0044a9d427f8022285a131c01112650966008863082af00445f3410f8022578a077c011156902560088ab280ff00442cc407180222a92034c0111529019e00888b480cb0044544406380222a0a026c011053d012e0088a5e8093004418a4047802228b2022c01114b100ee0088a4880530044014401b802201fa00bc0110ccd005600a861d143d005630b90688023004403280630036067c0228047115a0d9c12040118036004400a80390939005600b801502ae011403280630036067c033401b915a006c025804d009200ec0328063002e005402280470576098ca44810f24d601c200dc04b009200ec0328063002e00540ab82630036177412c84ad0156025200dc0490096005c00a815700c6006c034855d01560ee4aaa80ee84c716fcaaa82792c02553a04ac10f002e005413c826302ad012e02684fd012a012401d804b002e0054022804702b216941da85c1121a011400a801702b201240238565076901c627b899900e2141c824404d812a22b40228049008e00ec1da827f0b7e09041ad8011009601342c9874b138a14c426a82c1156e279c18182a114a90b0645680450092011c01d83b50b8220fa13fc03b008a012402388ad076a16fc2e08063002a006c034855d01560ee4aaa899909ee0f9c03883db1349098e022804704f21bcc195826c84b300ec2e280950022018c025804700d213344ad89030b4902560248015002e05640228067808e2112024c03b0b8e170c2e48049002a005c0ac8045008e0dbc1dd4049802a005c0ac8045008e0eec01d804b00920114023837f0702271417185a4809b004451a84dd147d00ee026803b00ce0e640328063008a011c0cf82392aaa0c8cb0e8258809b0054033803b0732005c022804702b208e42e791188077019c498839900960114b108047009a14b40318017002a09fc16080ab00761b240ac82390b9e165c04a838106f6096c1e88011146a269c5188a2912f2098c48c427f80ce012c023804d0a5a004424a827f0b1e15dc53f427f945615f451f424da2221b7c86d40678096011c026852d00ce09342c1858d13b909364ec85871451019e0238045002a005c0ac8239009601342968049222e417c88590cb1ee6141c0bf90ff06fe0dac4a790e6809f0cdc1bf81c8809b01940318067033e17442e693a7002a005c0ac80450096123c88c804d009d019e0228047115a08e2027c30113e50046031804b002a006c022806900220f1cbb080ab04fe171c2e885cd248e0c041dc899f049a0f1c0338057009e27cc2c68a3e852f43fc7b9817f20bd09fe1e3801104fe173c482427f878e004413f8057002a005c022804702b20eec1bd829721e60f441a7891887a3012c02391152212141c82e43c780ca018c0cf8011915a004212cc017002a055c022804709360bc41e881630656542a047c1771ef900460338063002a0114023801104b202ac4e9829712860284047425980ce004412c976114fd004612c844900220f1c4a84011808a011c12c824106b608e42b4827f00960f1c0088a6d0942239c41794090b6226021e3c045008e0ed4022804704721704482425984b2117413f844900ce125c4b582bb032a0f1c30682972172250c3208a970e4e4c2c1b3899a892f1ed413f4259808a096222ec5a700ce09fc02580110e351126022804706d609021e3c049214503be2d38045008e08e415d84f709d617042df80710f260f6c85983c71ebe03bc824427f808a16c414b844904fe00e44ca4449807224ea13fc06704fe00e455f427f88920dac025827f0072004424b8a7915421cfc2be971684ff0a7402280490d8e09fc338921d041a11241ad803908ba27b226ec7b314710c5e3da8236852f085c14b86c71c550c0e02480470e721cfc39e895d146a0c4c1818547062d134e36f904c892f00e44b2445d8096004455085e12ec2015c4e58a39129a23acbb3444980920114b8343178096011c38a89a88577012c022804709b9019e3a986c30d920114033829d06de4f7207ec0fd0576055a180c45d23f9)) (q (ReplayFast.packedGroup 6 0x5f92076c77b00ba1cc426c806d005e02a4a1488db11ba267408282690c4a03b46908b9b28ba0ec467240ed80ba01b401780ed015104164009481175903b602e94290f2e2352054c21b0d0e1e0c1cf84d90e621dec5a38ad723f6236c1d89481163e2d0ca0b87b91669027e357809d86ce0d4414982eb071501a601c809d00ba115c5a380691691027602e8039013a34ec3488250813b017418e8039154e00bc357806930560abc04e87e1101e05bcbf28097035e1af204ec88924725accb3640698d12094202ec0a300d201745ef83410d2200bc8fd88d5111248e427497dc80d301745ef83410d2217b4279802f199e0a4c0ad91fb11aa222491c843709d231a465e839f095a0ac202ec02f00ba00e46688b170d2247ec13488d50c4a22240e68437194e31a4a2e8ccb0c4e4bac667405d807233443488783005e47ec46a8889086e0e7c634402f805e0274034862500ba4b04667405d805e01a402286250c4e332c02e88d511124e2c653945d086e31a202ec0392fc63342017c02f075a0174446886d01510176b47802f89b200bc04e80690c4a2f043c1821900ba17bc07696970ab6073460f840f18721164a2e809e81db4afc46f91fb054d027e62b862718b1017626c80a910d2222402e84d91c5e0a9a02ec6550ab500be034805d0be600bc434809f015230ba04fc02f11aa21a4428806900ba17cc2f881af013a09d404f80a989b2088204fc62519a251ec04b809f106a4afc9c5942d194e108c65e409f8d5a5fec106835704b900be0768a2100d2027402e809f247217cc0db81b30be200bc157872f0bbe1dec08287d509c2138c0548413055e0c743c2834104ea0c9446e821510aa1efc216843507ee52b409581070aca056c0898fcc820b222437c968c81db5b5c04fd239111208a4617405d80ba19940828889013e59b4617409f820a48e4444805d042608543328657055e0274034872f2dae288450e80a9068209d446e88db11be267440987e70bf60b4c16683a9074a04dc0fb80ed0f7e1f0c0af809f2fb6248a076c0ed0ab502a691c888919a20cfc0af86ad086e596c1ab80a918d1041602e8213042a195c15780690e5e226c3f0880f046617ec496943907520e94510833f05a60b34083810503ee1efc8a187c280bb0abc39785ed047a136426f8045194e05ac40788d504ea334419f97fb059a20d418492bf26e21dfc02e423d82d608f41194275868209d211ed68d262e5fea119c80f055e30bc19f97e482d748e4bfd409d8bda0274279816b15fe115c5e0416b8bda027427987c70bda027427983ad0d26136401c8232813b01a4397823b1282027461789d1139a2bfc62d84d902161a540dc860523f65d54bf681cf11ba236c46f858303ee19943ff886d0fce5f3c27a816b027a5b5204ec693013a13641d687c7046738bc5a4409d9442287458b8cd1014206e4bf18a0511ba064442a87ff2ff20314119406980d2027457f8269054d02760348c2f04fe1a2411e809d18b60d344e38c1f0da60a361a88450847b30bc5e08251054d01a611e827f00d2028e01c8cd080d31cbcbf1834d0eae237436e84d50df2137c98685690ae2161c6538cbd18d2028c66586b50c1e0f0c21c874b00d1028e05194ea84ff09fc6678045007233441348b170d461cbc15197e3069a235444486dd086e15c4634921d197909fe11e8c5904fe0a34153c03918b50a36348834d04d2271c57f82a32efe307a13fc23d18b2312c2b097ad0216316c1a6860484d35fdca14423d89b20eb49aa88a310e2088210dc41d08dd01be03785a0820316240804211936a47720efd4912ade026a0eec5890afa33ea08fc425030a278207ec7052bd502a6369836b052659aa034c5930a5501762b882371a361d4462540538ad202e43ac89a0808b047c02287b3007230b2022c039185601a40228c2900ae30840548bb300ba01b46178b5d0d76014c475930d06ce02dc07e40a9823e01a461582a103ba02a45ae41dd808a30a40348c2b00ae30842c783610942239c4179409185901a661682370f6a047a022cc2b023e01145d98895185a18dc034831683af0a8437785dd05520a9c023406986ce0a7405b86ee808b225461687b5046e0a8402b831518421cf40228b5d06be0772022c2a10c6e075c18985b900d201142ec41dd8542225461686c10c6e1f04577834504224c940e3924502ba0a745ae86ef05da02540228115063624aa0b6c03903be07740b69259196505b60ef803902da086c0eec1dd16e508d64dc81f13051077e0ef92631965077e11e8b73043e51a411a823704d2077c657423d847a32bc134c0390f6632c211ec363043e1b1c11e835306ce0d442d8829d161626ec13e81f919620a741b387b5046e0a8403589be847b08f415e9304847b1b1c1b392c3053a02440ac42358b4e05b210dccb106ee077e15080a883bb32c45e9834124c632cc0b687b3195e015c64d835f0e7e27ec4ff86c7179232acbe9811703ba2c2c108823530d20bb42508625038e59fc65641dd853a1b1c02b8c9b00321a8c3e0965d06e2487481786250932103c62f8469195907661ec859301460774296416d862e32c2051c593001f0f64007406d8cee22f4189874d06ca0ad43c180a328b201b41c881fb047a1dc4aff80710dca157c0ef952680db039c0a184bb0b7210242e8806c8147) (q (ReplayFast.packedGroup 6 0x171c0c1911880bf017c1fa94912229000622d85d108f6000488a405f819a169c01f802b27c6028402f81830366443a062c07b004a02fc8649243070e0e041c490f32d26040c17e8293130502fe13380d902925ccc921905d007e3bec01590d9019a02fc06591150b8e033c88c80c5026243941bf818321f9032e015924320ba03640a4973321b2033405f910f0b4e00fc09980c5086220f420091032212141c1f4845b0255031688790d9018a446a05fc5a7007e17242e884bb2232445488d81330a0a262a012c07b13ae0092000c0012211009603d811100f637d4921802501ea03cc0b8825f025e02fc88185dd038605a4089855f077902fe0b8825f221e42d409791150b6e01ec77d80cb248641740db89df017d06de22d84872212141c1f4417180f6490c42941698f4a4ff209ed4910bb904bea48807a825736844594119a33e040e327909305c24702075c74b00ee1db2067c40d086101ee03d8fcd1df605a4879808104f203641c3838521b2439407580cf22361034203840b222a440c226910f09de10ac02240cf84f23bec7e6808102d243cc1c390d9070a439409b80cd019d03ae09b80cd003603ac16490be81d7081488d80cf8db64bc203dcfcd1df605a4879808104f204ac0a1814f20ba439401f80eb019e04643ee807b070e04bc86c407b820609e40a8911500f637d41fa83eb221e442423d83c08207066c13c40cf84f2054488a814320ba01ec27e85050a0e44640b891088103033c7b880c30101033e081809702d243cc13c80d9070a0dec06790e521fa067c16e814320b9033e081809705ae09e40679115036e05a48798387070a0dec86c90e521fa033416d82dd039e432482e8043296e4424ae38770819f169c081809702d243cc13c802d0ba2171c8879119070e0e141bd80cf21b2439487e86df026e07cc0c1905d285e1484906910881030b5c081809702d243cc13c8f71010207ac88a85c72232061409e41eb8206025c0b490f305ae02047b8803d04f206dc0e7c1390b4e040c04b816921e609e40168387070a0dec0ce819b21b2439487e81f32daa0b6cb68911b219220f488140819ee209e49d892df06f643f41dd8185285e0f2488c80810a3e443c2da9114836f13f416b8117285e41720d9c5c9223104f61bd90fc81f711fc2e492df0781034e09e80d312e9016617b870d0e0a03ec17a81fd125e016428680232b9106be36a86f482df52d430c416b8b9e587a0afc0df013103a6103840301d207aa084c20900cd041e083810902ee05ec77282f91ead042637482f91e55041e8a990691e02060417c8f7c820b00e42b190fc81833d9c0c09052810303040408fb901db042c11b40818102498c06c974f1d56586c082850306850306040803901820be42b18df48183063c04ec03913c5020604082410a3e1eb404e80c1007203b40bc8f3f1ee208dc2b384ef08963da2076c0390482147c3d68fb9046e13bc4278567089642b2060c08121fa0274120851f0f5a14a47e28de901821ccc10040c1846e159c277844b21ed027e85381791ec50276040827324c6087401c82410a3e02741ac8535068502763c1821f06721c3417b81c881034ec496f874b0072027403b8385070e1db439a809f0a4e3aac1e480df018243647b89109222a443c872846708be07cc09f80811df5030611b926309fa159c21380c102163f2a060c2370182042409f8fc0818303040768f6121a6273c86a40ed8182041c0768ef702be150c1f5910682bf00ac06090e302be26341f595a10c55057e4438829110a07cc18792f306c629f2097c1f30c01041e87c80ed8dbe218a04fc039013a0e143a580770eda57fc1c384fd0776218429880fd0ace2064213809f088612a4af98294813f15ec40a89e901aa218a04ec09d24c6027cba7961b01da43a4082834303920cca082c1c929fd03b601c80ec813f00e493180e5013e03b636b92350d19027e8748c8925860d0a04eceab01be22fc8798efb02d23f32037c0470136012a026c76b0eda08142a88323009a0e4a02ec5cf013500be034802f0bda01740ad97610072158c00c806f22321ea41ff405d84761e0c034802f0bda5d8403785632a920ffc02e915b22310176ba8805c80d300e4034805d09b200bc04e8c15182e1a2404f86af154e042c8fd8e2f039e181446f83a3082a300c3f38bcf015312b41df409f982e1a2426c877b15da2094a148269039e236c3128627082a2b9c5e7847128ba2d6c1d88bec813b00bc04f86af0bda027204fc09f0d2202a402e810501da2c1a082c69103720d2ca148269039e237446d8625082a26744098c971002324c238810716dd03b61ef9696813f02a402e8d3b1932027caf88b49289a5a5c69c888f133a200204fcbaf055a0174017809f1a721b341468b4903720174398982b12820b4cb589696813f2ebc15684d90bda1cc42ef877b24be189c3ea889b28aa027c5a440a98f06017426c8731005e177c3bd839f00da02a469d8b49175e0ab40768d391002497cb4440ed8f060e7c5a484d90bbe1dec076888d020a1894a2a889b29ea33d4a0b97c71a4d04161568783073e2d2426c877b28ba33d43a283c481db219c1d894552db633d2054c06d00ba1364398802f0ef602a40dc834b2852237446d88d5133a222408280ed02be2ea4a0b812f1715057e4098107855a) (ReplayFast.packedGroup 6 0x130c00293b1116603641b3821f0da6002c3d781a70172014c4bf852e834f48242da9202834b169c45f414f819604ca057c0af002d051601c8ba1028a498c3da8ba2828b2e540a78b9f028a06920a7c14f034b498c5d141698a8e0caa0a7c7b3029d05160a2814f80722e820a2c0571706163cbb08b61171a137c9c492bf11be5f8a087c225005103be0ab86ee80b3051402c40e38ae24dc4a3c92128197053c00f40c1807205a2055c6d509a102561fa95dd0b1a36b2017cd11005e34c2046c0c1030606147a640879ee2060482e40419f7e435c27790d0803f0dfc1c2801f0082579c042846c809f1724b0f401f8082037c4ed83190072007c0f8829f093e013c17c80832b6a529c4718229000e1c4a027c00506fe09ec02080df003e0c6403f8385000a06ac189863d2a2d007e020831900fe001400f838506fe069c02781f9251e021c189850a810f0be4ada8707076d013e13d951f04f9007e0028041009e0c641bf838513b6007c04380df10ae00e4046842700fe0f942d390ef217a43340f680250955021e02080df06fe0e14002943d2b6a02acb0b80870501023648a93ca803f01fc06f800501de100ca1e95b5294602ac00f808d2a42095a046c4190381013e02089db070a001402786ef2ebe0254a1e82032ef1013e02089db000a08d406f838506fe082c0f882e3053e127c0d4804f0b865f44a53931c809f037c389810f003e50f40e0977880830c641898385009e4b0c002837f034a023402086cf01c600e40b5896925ce032a027c37f000a056c10f81bf0082013c13d41bf80ea0a3a020c00506fe036402081bf0016087c0ad41bf81b2067c150800506fe069493180392586038c4b4816b0197433487480cb21dd010606c819f000a0dfc0d29263007207e4027896902b6038c2e190cd1de642f48748041045a1922046c37f000a220ca90804f01b2006c046851d2bde0f3c0f0408d800a0dfca9080d9033e0a8401c81a51106013c4b4866f0cd2498c071816b0b86072c459808d060606fa0e5c19f0542013c1bf8005091a28f40dfc9e521d1069610b825b0cda072a071c0e3042e0a4c0df837f0a1603640cf801b0a9e08cc12a86f7034a09f2119c083294e547c47283cf2e7d06feaa0887281c700e496180f2809f00141bf951303c2087c961893f2bde03641e7801a809b038c10c804d009e037cad795c106ce544c099953112aa005a027c04f0669057e1b38132809b4c1407180df043201343b3801706fe1014a478a152b5d013638a870d0a66038c06f82190f06057c11985470a9e174402682f92b5e0fb40df9118846720cc071415f82be038e12a94e904324a3c40d836701c508be7a084bd1e7a05dc178422b99e633c43da8ce0834b4a3c0d284bf24d2186c278410fad06043a0c6c18d02c908a633f867505761232110d645021a00c210dc03f0b0108560458010842700e41d5420d81361772104c06b0bb10196032853084030d0c08241cf80da0c4c01c836b039e00641b582a483fb07f40638f1083fb3e2c0668ecc83ef07dc8f385ab23c907de2da85af23d507ae19f80d0839f0d6409941c38e1a23da069c5b701a501ce2e08072836f1d2c21f41b3930a43ba0d1c9470de505c60008f70806715bc019416986da158a0aec5c90951003e00794ea80bb172c02e4133871600141c6412f8602272208cc77709b5039619f8816800b0a7400240bf8f6a2e8c1348ad6800b0e041c48005262a04bc39a811902a22f62002c0bf000a03941c48381007205740cf814329fe042626480b4817f02fc0a48118817f0e240ae8387260a00e40728005033e050c1498109070e0e241c089690ae6044405f4131826234843d98d1e82631edc3dc8d38825f1d1c099850e821304c416b838707120e04084835d02d2420c168942f258604ba0b4c11502fe15cc1338f90821304c4084836305960a4c16b838707120d740b49253047604bca1793830bfa0b9c0bf916d04ce3e120b4c293070e0e249318825260a05760e4870d0e2a04ce131876a8263042416382d7070e04c4168942f25860d740974131870e042416e8389070215cc08885f8825f001414e9393068616ec095c7b90f6e00e460b41098212050c08cc0052669044614981f882130e041c483870212040c01c800501ca586c130838707120e0408881c90661044614989688213402480982dd1f5d040e4d881031fee0b847d8410385ba0b6c7d540f58c9e0462079c96921e502fe162858a80f71c141aa4041a1d21e8487a4005807255bc05f80e50532066c03d80710212098c3128293053a018c1c3838907020a1c0028597082e4e9c98a837306da056c8ec8041073a068a002c00523b20724982862501e6191c07a87b317b6330458983610ff103d66618bdd04562c52079c64709e500161b6819b147a0724982815b21ea437c8778fc321e243ac876846109de0e5400240c5a1ea246c87440bf80f6098c1498387071225a40e4930480f70a6407280472a0d017e0ae8303008e1dc2012d41d258900060008df505f1000677d807b2486417401280bf2192031486c80cd03ce00041bf837b21ca43cc09882e1045e4b24144400180f600940a49559018a436403d8025017e432487e924320ba0b9c0f38efb019a0364b9988b308b6000402f910e81971b7c2dd405fa486417402f8133222a)))) (q (q (ReplayFast.packedGroup 6 0x228405a82dd213d03be2e685c702a200142e8819d02be03bc3b0875b050508ee2e385cd02a200142e8819d02be0dec077832f258e08ec2068431001508ee37787df038903be963911901de20240e2415f8196057a014c0bd0051070e09980cb071d02ee14d80bb062106de191832a815f072420681c28127283c854405b80b61d2c921889d1489016e11b82d300b64e941ff874b09820c4c18d93e726d602bc0db951b09621a9c049823a85a71d2c484808b047507fe06c820e80b707fc02d400f817231e4007852b079a4dfa043c08722310b3685a890722310b2e0ad90a8858f1b44b2842c5855e2fd2160c7710eda102c9b142bba7ce5e8c9e042b98f06164c3d441d38246049c43a80f903a6527a158cd110ae2349209ec13d033a48f209ed61b1cf204f2041c8e3089a020caef41659bf2059212bc66d0d02095a047c181011d0aa69c1864483ff05f42444039807207fa098c039026108ae01c822a81e700e4079410980720422148c03905210a9e01c851a854700e427c429f80722a9a14ac03912d10a3e01c8940851b00e44b34287807221ba140c039099109fe01c82c084fb00e436b427b80724f2a13ac0392691098e01c8b9084bb00e4691424b807233f210dc03917ed080e01c8b9883eb00e469341ef807230020f3c03919c5078e01c8cf483c300e467841d780722eaa0d2c0391a5d064601c8c94831300e469d416f80722d2209cc039182503a601c8d1281bf00e468740cf807234d2064c03906b1030e01c8b66816f00e435840818072333202dd1e923c213bc8154059a1d205f4854405782a2033a010c0070a8e1d2c0b4819b033a032c9b5820f025e1dc420081210c7e4f1a00fc3a704d9001e01c8593000e016404b803900b2001402d85c9000e202401c805b000e007c10d8059033a00140cd80570b8e17242c984fd0b4e044c06589c500be0eec010929106f602049e591d8812f57bc00040598072001c02d800100b1016e2a3802102b5016601c801f000e0ed2021c0010769008601c8007003e0d9cb338043004202dc136404386ce087c33b8005033a032c4e287710392571c0058338803f490c01c85270a3e001c00f910923f240e441380f7005a04e412592790f16032c2e482d711f63e7c8e591f5000a032423393852359007e01c851f0b26001c021805b012e01642ee910f23fe40f40a1882705a20fac0168139000a3ccc16b91af003e030c9c291cc80b300e42c9851f00b6025c02c80070b92037c13c91151f9a05b40b784ef2205037e01c85c900b2147c2948525000e22440ad92bd104e1bcc19681a30abe06940b687712b8a05e424440978072001c04b85c9016e3dc44138424816f589c00040978bba443caf78fa080b700e402c805b0a3e164c003849908be1774002809710121b7caf78f8c812f00e402c809700ae343a04bc039000e147c2ee818f00b204542b4816d030e1fb41a6810b0fc5016e01c85950b2631fc64087b300ae31f202cc0390a4e147c2c980070b4e0164a53882700b617240a180df000a025c88a8f7122123f3488790d9101200b409c925503c607d4033911a812f00e402d80050b9201644138593294e149c28f800709fa169c88a8f712212443c404910307d6032422f820280b700e4003859300b2529c29388fb104e025c28f856909fa169c0108499216a44548848fcd0322064c1f5802d02de440c27783950fa20ebc02d841326e21a4c94e4081a22a3dc47e6910f21ca436409f80c9005a07cc4bd4079882a06243f687f1084223bc2aa86f92ed1016601c85270a3e14a429285952612001c2b485a70102008412582790de6056cb2584cb034601644a981bb0e4a09e427e897107d6150c443887f1052210c05b937500f203a416d82d905be0f840f0860b0796178c27093f507a503a6b20830f09f607bc2ff8ff11e16058c89240b785ae0474b20830f09f607bc0f980710bfe45c202cc039000e020413c815b0346164c28f8021035a109437992d71122149c12580430a5213f402c897107c20fac074869f02f202dc78184890272030c0eb40e981d209ea0ebc6f30b4e1f440f383830f210206065803903ae1724293851f000e43940028001221e23ec86c8efb1f9a216423381f3010220b20ebc15b00da0b4205bce1b1fbe1424217406180722b549318ad700c21ecc569406184ba2b349318ad700c21afc56284b50d762b4414e86370ddd018601c926315ae09745668ad504c62b245e4814500c2131426380b7002e0d6c1b4833b09064cb2030cbc9028a097456682a104265d8456182631592075c1068ac70c4a14dc030426384ba015c566425d80722b543da926315ad096e01c825b1a4e15dc67a425b807215f4942423da3ba3e5c0c0908c8477592c0ac80f71341043e111810f067108d614e86c52b71077e1578361064104f60ef956f0279080e1ca82028467077c09e4231ad3e4712116cba52e6d076ebb194e503b62aea0ffc1ff18fe162464c422986c20c9a014c2b9005101361a8804c839b4ea40e64225a5b609b2026c32b000a0132105c5830461080e19495bc83e305dc4d141eda10a44dc0bb91c28397060c21941c185a2567c19541bf8816039c00d41aba23244542d4910e813f027c870417582ea43820d3c0470bad069618993e680a7022c2d3815b2c96056407b80ff034a) (q (ReplayFast.packedGroup 6 0x78407c818900aa075c06f822900da04e207cc05524b2075a02ac05501ef498c0c4405583c2020415683630b1e1de408b874509ae1cc4a1880cf0d9a01540e392ff103a207cbda88e90cb2598202ac7490e8a015431181a50786166c1d940a381ee028c7cc817923ad03de8a08f7b030a451a023c31b040e008c002829b27be018c02580470e1a1c542058768815f01ac14840a382fa3e5204fc2d5014501c6057809e804701c407b80f906f20df400280fd248609cc4d7810300460dac0934103a17a0b247e140fd80e203e41bc8005020501c607b80f906de0de4002826b00e203f42cf88c281fb03dc07e407181ee01c407ec36b25b501c6002837d22b601c42a8854f00c501c63b8815500e2083207bc0f906f20df400280f7020609ac8ad88c30182140407e410384d6024a07bc37d0e960a741bc8005248603dc0818547041a0cac160852704c9040e45f887281ef03dc1b2815a81ef03dc135837d0e9613f407c829d06de0de4002813b020604240b4841f04c904269218997254606ec0848609087a064c0ca8237021640247a2830b007a05ecaee87f707d6107c80b410386fa1d2c07b92a30eda1dc41bc85ff2ca6147207ec60914325fbc16485fd02e63e1a011c29d06fa091cb17830506d6008c1cd93bf025103e61498367052903be0fd80f70e2a0bec0c5841f1d3103ae07581e70f6e078a075c7b30f72339206dc0db026501a608482ad01421cac00980eb0eee03bc6928cff0d1601a411b8d1b09b2271c3c4828711b60acca06813081df004c05087b91a221ee430380fc81d70284009926301d6255c67240eb817207940848117117e427a050d2630141038ea769452818701dc1c292df27624d8407540a1802607d407486070145004e061836106c61e7c06a829d0032073c1018b5317920a941f1814502c201843508b5f00261994bf180a104d2237431288552e19030e1b084110f6a0d8c06180d58f32042403680ae81870d8c0e782a5054e01841f186a10186038c131407f81f201fc45f80ef25be4ec41e492c321e606ac13e407f80fe03e40a1819f01b24b7c9d883c901aa1484247926307fd01fe07c92df2762050c03f924301de22fc10840f9917e000404340ef86f622fc0b89119030a43f2012c0252486032c1bd84ed0b9e036404c810301f2060c82c904f20b603bc82640f989da173c06c809901f1040e27685cf01b2026488b911121b603bc87340f9a1f2433c87d80ef21c1009607c924302060314006837f21be173c06c8099295e0074ae590f1004a43ba081c0f9248613b400640f9aade0cec17c80f9094a1d0207cd56f01eb524404d88be81df3684012c1f31166116c01288d081b7003c1c8405b8e1a0e440e480eb01a9003e007805a813f300c0958c1480f71c1c07583f8801f498c007838306f200143c1932700da027c133810900f619c406d80c102be03d206dc78306721c3438a80eb07fa28dc0ba409f86a21e0c931800f07060de4002932700da042406d809f0482490c37e81c9067219c433c8261089e264416d821c81b7036c060826c81b70cb4bd3878324860ba496d84450a52068c212855f02f20aa2057c10f0f6e1ed409c407b89160b9202dc2930191003e9d3829d001e0e0c1bc8005015e016c03d938d01b651b203dc74d03aa145422a826700f5016e00780af00b600149ea88bf097102be02d800f07060de40028245015e0bf4a7f81c902a6543c1338f53045e1a9416485b30b7902be08480ef032a41bc29f825b0f7208aa02dc29d00b6003c1c18379000a02bc091812728da03e4ac881d4815f016c1bc8005048a5e9c448810324de02bc08381d103e241a4133808e815f016c0028379048a49bc0818383022201b4a7f80af04fd04461c18379000a04441a1835104ce08bc352817d0235040e0028379048a5e9c02d838324de0bf40848015023a040c0e8812502c60b74774405b87060de4002805b028e053414e82370282047408581968283016c0a3814d000a08dc133810b045d0476122889105fa0424081801502fa058c083411b84ce07e47a982c90b79043e48b81ee80b70e0c0e48005001e016c8fb80db87061dc40028379264e5eec39a8c052a4d016e002837907060754ac8800506f207544638200801f0e0c1bc80050342016c03b80db048a050408e811b264e1d2c07588c909821dc40e495fd277e1cd411b800f07ae0c1c087834281b701dc00281a106f2016c0ea80db0706452c09741a1917e001403b84b880b70de40028077117e016a0afc0f70f15054603b80d4827b077415840fd999e0c5c04040ef8212045c115828d0f72078a06ac0572919025e13e829f0f6e09ea03ed05105c2431202bc05702a20a842e680ef0a8e04f42e385d1019609ec03e81c52406475482291dd01aa04dc1bd80c923da089c2dd82d703d101f6163837526360deca1780970479015e0a882a101de151c2e385cd000a032c8da8057038a0dd43a3942f000a1dac13d91a706f60b1c07e85bb2351015e00285cd0a8e171c8da80cb234605440ce82a12646015c3ad8761232e01f483f82e1016a0dd40e24151833a011c2e680ef0a8e4c8c2e8800501961f7c02b875b0ec2081403e815102b643620a8c6df2136463c8d081a1239903be2a3806d02be0dec2e385cd0ba20014065942f047647b48ea80ef0dde) (ReplayFast.packedGroup 6 0x7cc09b84ef07e20334510854480ab1c1c02a4021800200841bd8087812e43ca024c04f00ae01fa010c0cb0266054402780c3010e032c0e48771009e050c03f85d3033a12ec2058049004250ba061c005019604ccbbb80c8809f030c064837b000a0b1c0729777009e0db400040c3809e025c2e48005016e04c203dc0a50141013e0659263009e03241bd815100f6040406180d91d56044c24389c503c9030e10b837b24c60014bbb893f0186168a027d2df2762032c04b804f01e6054c73c8141079211fc07590e920a205fc7b240eba4c60dac4e2828101d6045c82840f3809e001404b80b7a19a1b7c877404f809e498c00c8101016e1ff4079404fa762498c04b80190202032c099810325be0014092811501f639e402782c3079243340a490f303fa43c4452807313ee09c403e4101800a085c0808144812f0cec14a8097020200640aa81290206085c29c4113a4c603962d080070b49025e07281190676034418d9263053e025c2c4816506da044c43940e581ca498c04b40e5a4c6039208cc34d067e086a072c0e5053e04642e787b301960cec099835b000a063c126858902da07ac10d411981960cec02b877101ca066c0ce8005052a174c0df84bb040a095cb0b825505f25d92072c00506da172440440a581fa029407292630f6a2fe2072c0a501fa0654072810b02d903f6931811904fa02945f78cff06c2077c3d9930f11c223bcbf184a1187633e405b80fc8233498c0b383ff24c609f40528cff03be1ecc987814702ea238408c830d047d059e0528bee81f323c411b40a5a4c603e43da80f9104216243d9816716a60d0c05283fa81f303e414f8c030c0e2f7a07cc29f0e5603e42b8925b2ff624a427440f981f208da0a2c1450b41025e36a809681871b5406140698daa01a2017c2b9005d03f607e802e82eb08d40174173842600ba0b8d327005d059e0e7802e82c70f8c0174161851600ba0aec2a5005d055e46b802e82ab2a0401741538daa05720a6c69d005d0026004802e82971b5415140a7814e00ba040c081005d051e14e802e828b11cc01741418daa23d209ec5b1005d04ee0d4802e8273106c0174131854200ba097c46b005d04ae0ab802e8253510c0174127aec200ba092d2e7005d048eadc802e823b57cc017411ba41600ba08cc465005d006600c802e822b216c0174111a63e00ba087c63b005d042631c802e82071b1c01741018d4600ba05bc6a1005d02d6326802e80f3192c01740718daa02da026c6ef005d00ce15a9758805f0134017939300f100be02680710066496405a820b258e00ba054c763015102063c08080811f060c04740fd853a40ba06fc05d1aad01263a6804905fd03560d88166819f0db422240a98eba052a040c6a107e50136040807100662084026802f805e2f6a026c06d009902962c486510caa1e52026c0b506c601c42c4802f00661ed4bf4823711aa23f45ed804d055a0292026c033005e151c003804d12890296019807127e21caca094089800e05a2040c02f199d01e60178ca280e305b4017c07900e2498c019802f305e0654072407180e2498c01785a7027a01e4688878301aa00ca038d263005e169c038407980f200be05280a9016a498c040873d09ae00bc0e280330e52040415694311a12046443e86210112340a054c0a524c6020401980a9069a01b45fa82c506c24922054c03324c6020405284d7005e0714394806d04f6073411686550d2224f4603853701bd0296017803319ae029405a806d01f22fa2052c02f24c602040808cd68113177c3488924810300cc68880f9182a042c019834d005e071467984d701021ca403680b50e8a0ab408c887109ea14dc0448b4704320d44026946106da4072044c03309ae0ab43a2811910fa1ddc34c83c5124a34c42f09486805f0294017858901121d640408007021625dc7e7806d02b500be0528089019e13640198081005e60bc1a680f90eae305462c95f10d4e2d1c34c947f1c5e271c46f83a3192e1f9c05440a5810202240368bf50216029207cc25106820abc32b8655064a4c5cb3640df8e6a5eea068c393004604ca044c081016a033c01980df1a220d8c003808917ea05a41a3818f01a1022606f878301f20224019947f11b6204c1a78081016a0ab4bf281b9059e340a07cc78301be02d40678d1100661ca463e941b11ce1f14a07808981122c9a06fc033016a033c06f96970b0e224c95f930f11da506cbaa9409168e305407bc7830111037e26c8033010202d4067872901be0b3c1569413005d037e0678101192d0356baa8089168d033e9ca8080814b00cc2a380070656063c0724081810233ec45f84d9264633ec052808917fd02960198347045a498c6924089abe20d44044408180662cc467d975524c604f203cc7b500650156387876c806703dc02a825d01be00cc1b18078806700cc02a80d48067015412e80df06c200ca03cc2ab0101015607e80f901be01549ca818900f2033c2f0873b02061284474806d0102029409c410380aa4e540c480fd00da0d8409c407980aa151c07e807906b60c4c60297ba80f303f402a81d9032201549ca81890a8e03e406f80070656063c0658079022a270a07ec055000e01542a3874b01f20cac0ce819b041e032c4bb812f26ea1dc410282b681f3037c02a85870b120624240819080ab))) (q (ReplayFast.packedGroup 6 0x9e423f8232803b0134036821f06b6007401e8338803b01b4008804d06b64b6c016836d04d90046026806d06b64b1c014801d00224b6c027401d80220d6c036804d0052022c02892c70072167c0ac80f100390146026835b00da00a4a1595e5043e01d414d80d72cce2012008c35b00da013401492c701ee4af4028834900220164007804100a9016698282150145015602692c700720d6c0368029002222fc8ad89e0803b22fc4f04011a58e01b407b805106920d6c0268029257a599c10f878301ca1b4c01d930504de0af4008866f0f16024400e8285242a03bc090841f01c201cc248403b8da61d2c0078077062202440af848700c900a610f92c70f06000491a822325860ce4072859f001e1c3438a8721057a1b4c188803b08de00a403b842905f202f4243892101aa076c08d814b04f100e613a803880a301841b1816e809b032c1ad966702660cec0a880430141006e41e88f30862020c31a8071003500361ad800c80830d6c4dd8827001b0034963831101ca0102022c3910632012a021c36700da087c0cd8005019606743b881c900be0ce4479800a807b5d641204017802e00c2011c03d25ae00f42e48023008625f493740438b9200f401188910152034201ec0072c4e17241b680590449008e01192d72c4e17141b686f30cc6049c01e87030ee21b6c179969c807b0db437996770086198c21d8891088e02c4003808526de56cc24283a1002214340684033a12205dc8a6402fa3a208c4022401b821e042400d402d801a0132012c151029d0006012800500fa04c4000824d00ba4462000c07d004a00b403f805102620014000805d005e1b7c48090f8805f433c0c1904c805b01fc012800300b2087c024402580f600943c0803d00f90096001802506ce0752012c02d004a01f2016c00305f201f4016805d04f100b6019807d005a0cdc290836700a900b601982f9048a01f4299802304f222ac488884b005e00b2019c003043e00cc03fc367000500ce1228033067101f603f88bf00f700041664079a6ae04ea033c135025a41a202cc06d0005015615f947c801b00340478f5702f641a2028c08d052d013e05c859f009b0104374404985a25e8c93c40438432000a020c89f094d00d61a880028043037412c401d8fae53e48334019823e4d0a001c15b00050036047817d030a3d3a001c021000622fc0434003804222fc001801d01920924404800c8007008400e8d570002000c00e80190042355c166400d8042000c00c801d028e00346ab80870192090c01a95b5059900d66ab8081088204e41ff9118801b000c026800d006a0342006c021000600643b3857901fa092c006803582aa0322006c0030032025c00690ef0596133c87885830b0e109c06940218006008401a809b00ba010c020876700990106021802100ba010448a4043800600d404b8383004601640064041806a00840018767013500d60018019004200d43c0803d82d202bc6fc40358006008406880c900ba0554001802101a2032400e824900ba0be400c82390722026c12789148043000c00c801d26460be4166401980320db4991801d0ad20034064824304a6498c0108569001a03240aa801906da15a400680c9003a09244044019803a15a400680c900060064921803524c6092401e82f900a2055201ec5690e1e1c641fc80e500ee14c42438a90806b00649218569001a00740648253048600d401e870f0e320fe4072807708ee14c201ec01d0ad20034064824304a600d4010c53908fa039200cc569001a007406482530486008400c80358f020b1c3d38538803300742b4800d0192090c12482530042006400e80df014a027c0858fcc8033498c00c8144804315a400680c902aa15a400680c9003a092445f8808803b000c0108279003a000c0108279115600d445f403983ea15c407440358ad209e402e816924c60824148402d82c200e200ec36d0039008600180212486010a012d4910655008600180f4803b000c04e400d8006025c85480870006025c0ca800d04e600740c6836d01da3f0a00ecde505f100360018097248600340498a0b01a2008c9f08de5219a007417c80a904be06cc36f804c8007001404b8035004a00840658003007a060486f90cd20a207cc063924302863f0c0b5802d026e43bc23185af0dbe36b41fa804921e1000e04b803500063d9201ac0250006008402780cb01920dec0028151011a490c0a1816b006a3db47b086df022100d601e818521c2433c87d81f71f8a43e40f980c7027e00b436f8094804b000c010804f0196063c04b90e721ea3dcc064803d044e00140a884ff21b6445c0bf81f3018e417c14492430286202c7e7816b005a139c88840038006008406c8099009e032c04b80190ee204ac03c80b5028607fc01280c521e243d486f905104ee16ac282884700fa06dc5c0402581920dec0ae40038042036404c804f0196025c02a800321ea032401280050499000e0018021009e025c03f85cf000a0dec05b40038042032c06c809900aa04cc0648025000a000c86786df21f100960b5805d01560e7c0d740038042032c06c809900aa013c00280250266032417c80970f42060c03d8005058e1dc406c85a70b9e066c1818003006a1304203806703a6134c82c4035818601044a4804511c600d2061c6df21c63f2488691011dee) (q (ReplayFast.packedGroup 5 0x4036800b0676003c000800d04421e0c17c8011001a001c01b81a30182041c0e8802b019a07c41ea90691fae00fc033801303da4e1400a81f90ae9004e18d86df0db600cc0108ec280230024006800100da001c3c1817127ce04341c7801100f20be409787fd0345004619d800f805a030400f400d8012003c00080070526087cb1194610b09002e9f3803080130034004800100da4b1c3c1821f002200d40118013002e066c02b819d0196002c3b880e52cce0c4400d8478802f003496380170176039200bc001002200240098035000e5794110934280270a6414d80188023070c004804702650036000806d007a00340e0802c801b00f400480010bb206b406e84b3034e0a6400b4009807a0004036836d0382001c9638783065600b4a8782f903a205a40574001801200341b68000801b001c87e4009820a001e036800905360a640028011043e0d6c00682bb0082036c0098019000e0002006c00905360a64002801106b6003400980190002090400380388033001400c802300dd006600281a680270014035400d80120a4c0a38011258e0d6c3d9828f00d1002610f835b001a006402480092c8a5ccc27680e713d204f2004c01d00320544065800d27620d6c10f80090026055c0b1811d004e0532009c21f06b6007400c833b001a012496380688013004c10f835b003a0064065805b067205443b8800d00920cec9638783005257bc23a8069001100a600e801906b6087c024800d06764b1c0174013843e0d6c00e80190196016c19c81510092003419d92c7002600a4017c069027900a606592c7043e01249a380b9117e014c42082368027007401a8019043e0d6c065805b0672579c00681510ee21894aff8049031e0cec00892c70ad2033c226802f002601a40cc8103027a048c059823f11aa237c3f587e7030e03e416e80be8033003400c92c70b420074006801906b64b1c2cf9667007600a2020d2db1e59006600e8001001a00d410f835b01b6088415d802d137600640e589e08033007419d800d06b6087c06d82bb258e1e0c0348103014e1ff2006c011008601ac00e8035008a010c0008041065a0034045815f02b203fc07881cb009d003600e8035008a010c000804106b6003490a8018808b0db4003804306b6038c1ad92c701ca003405d847f0089010e1ad803d80ae599c021401d86b6070a008c01d00220134044401d802201341ad92c70522007401c808b007a3aec4dd815901fe03c4027962706da169405d804b05320112027c78313c2026c02e88ff02e606d47a3854f00c646e201ec01d06b601340088039011624da01cd2c7000248d44dd836d0b4a) (ReplayFast.packedGroup 1 0x306ce599c000800b019600240028007004a04cc1108771006a06f445f80ac801700341c78035001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36870 : (runProg 6 (evenMask 217) (s36870,get4 s36870 0) p36870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h14 h15 h26 h46 h64 h78 h79 h87 h90 h96 h106 h109 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36870 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,Z7110,(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R (R Z4560 u106 106) u109 109),Z7834,(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z5570,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2602,Z6298,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z176 1),Z3726,Z7235,(R u1 Z176 1)⟩,⟨(R u87 Z1179 87),Z4673,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2016,(R Z5731 u109 109),Z2016,Z2016⟩,⟨(R u117 Z2750 117),Z6542,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z436,Z3970,(R Z7371 u13 13),Z436⟩,⟨Z1390,(R Z5140 u109 109),Z1390,Z1390⟩,⟨Z2193,(R Z5823 u109 109),Z2193,Z2193⟩,⟨(R u57 Z2928 57),Z6784,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4396,Z7528,(R u15 Z723 15)⟩,⟨(R u96 Z1640 96),Z5474,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2413,Z6082,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6943,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z7135,(R u65 Z30 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4587 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1907 117),(R Z5663 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2663,Z6342,Z2663,Z2663⟩⟩,⟨⟨(R u14 Z248 14),Z3780,Z7290,(R u14 Z248 14)⟩,⟨(R u96 Z1222 96),Z4704,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2044,(R Z5756 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2782 117),Z6610,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4161,Z7401,(R Z540 u79 79)⟩,⟨(R Z1470 u13 13),(R Z5165 u109 109),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2224,Z5846,Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z6845,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4473 u106 106),(R Z7619 u46 46),(R u1 Z814 1)⟩,⟨Z1706,Z5497,Z1706,Z1706⟩,⟨(R (R Z2451 u79 79) u109 109),Z6138,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R u64 Z3221 64),(R Z7023 u46 46),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3639,(R Z7163 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z4621 u109 109),Z1108,Z1108⟩,⟨Z1963,(R Z5686 u109 109),Z1963,Z1963⟩,⟨(R u124 Z2703 124),Z6394,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z334,Z3833,(R Z7317 u13 13),Z334⟩,⟨(R u26 Z1293 26),Z5088,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2071,(R Z5775 u106 106),Z2071,Z2071⟩,⟨(R u117 Z2833 117),Z6678,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4187,Z7444,(R u68 Z574 68)⟩,⟨(R u26 Z1507 26),Z5185,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2266 u60 60),Z5958,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3013 57),Z6886,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z914 u90 90),Z4498,(R Z7701 u46 46),(R Z914 u90 90)⟩,⟨(R Z1764 u106 106),Z5531,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2482,Z6194,Z2482,Z2482⟩,⟨Z3321,(R Z7057 u13 13),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3686,Z7189,(R u68 Z159 68)⟩,⟨(R u87 Z1156 87),(R Z4647 u109 109),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1985,(R Z5710 u106 106),Z1985,Z1985⟩,⟨(R u53 Z2731 53),(R Z6478 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R Z7344 u13 13),(R u68 Z372 68)⟩,⟨Z1349,(R Z5107 u109 109),Z1349,Z1349⟩,⟨(R u57 Z2100 57),Z5798,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2891,(R Z6748 u13 13),Z2891,Z2891⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4362,Z7476,(R (R Z651 u79 79) u109 109)⟩,⟨(R u15 Z1569 15),Z5448,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6018,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u124 Z3092 124),(R Z6920 u13 13),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z967,Z4530,(R Z7772 u46 46),Z967⟩,⟨Z1816,(R Z5551 u109 109),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6253 u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3451,Z7079,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,Z7118,(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z4564 u106 106),(R Z7843 u46 46),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),Z5575,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2611,Z6312,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z208 65),Z3733,Z7245,(R u65 Z208 65)⟩,⟨(R (R Z1203 u23 23) u32 32),Z4678,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2022,Z5738,Z2022,Z2022⟩,⟨(R u53 Z2754 53),(R Z6554 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z453 14),Z4134,(R (R Z7379 u13 13) u46 46),(R u14 Z453 14)⟩,⟨Z1394,(R Z5148 u106 106),Z1394,Z1394⟩,⟨Z2200,(R Z5828 u109 109),Z2200,Z2200⟩,⟨(R u121 Z2932 121),Z6797,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),Z4401,Z7543,(R u15 (R Z728 u13 13) 15)⟩,⟨(R u96 Z1649 96),Z5479,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2417 15),Z6094,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3183 u46 46),Z6956,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,Z7140,(R u65 Z34 65)⟩,⟨Z1082,(R Z4592 u109 109),Z1082,Z1082⟩,⟨Z1931,(R Z5667 u106 106),Z1931,Z1931⟩,⟨Z2670,Z6362,Z2670,Z2670⟩⟩,⟨⟨(R Z275 u78 78),Z3786,(R Z7297 u13 13),(R Z275 u78 78)⟩,⟨(R u96 Z1228 96),Z4713,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2055,(R (R Z5761 u106 106) u109 109),Z2055,Z2055⟩,⟨(R u117 Z2786 117),Z6622,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4167,Z7412,(R Z545 u79 79)⟩,⟨Z1475,(R Z5170 u109 109),Z1475,Z1475⟩,⟨Z2234,Z5853,Z2234,Z2234⟩,⟨(R u57 Z2952 57),(R Z6852 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4481 u109 109),(R Z7656 u46 46),(R u65 Z845 65)⟩,⟨Z1724,Z5502,Z1724,Z1724⟩,⟨Z2459,(R Z6153 u46 46),Z2459,Z2459⟩,⟨(R Z3258 u128 128),Z7038,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,(R Z7173 u13 13),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,(R Z4626 u109 109),Z1116,Z1116⟩,⟨Z1967,Z5691,Z1967,Z1967⟩,⟨(R u124 Z2707 124),Z6422,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3840,(R (R Z7328 u13 13) u46 46),(R u4 Z341 4)⟩,⟨(R u26 Z1302 26),Z5093,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2077,(R Z5781 u106 106),Z2077,Z2077⟩,⟨(R u117 Z2843 117),(R Z6694 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4322,Z7453,(R u68 Z583 68)⟩,⟨(R u26 (R u14 Z1517 14) 26),Z5192,(R u26 (R u14 Z1517 14) 26),(R u26 (R u14 Z1517 14) 26)⟩,⟨Z2275,Z5974,Z2275,Z2275⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6897 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z926,Z4507,Z7712,Z926⟩,⟨Z1788,Z5537,Z1788,Z1788⟩,⟨Z2489,Z6214,Z2489,Z2489⟩,⟨Z3337,(R Z7062 u13 13),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3707,Z7193,(R u68 Z163 68)⟩,⟨(R u87 Z1162 87),Z4652,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1998,(R Z5716 u106 106),Z1998,Z1998⟩,⟨(R u117 Z2737 117),Z6486,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3883,(R Z7353 u13 13),(R u68 Z379 68)⟩,⟨Z1363,Z5111,Z1363,Z1363⟩,⟨(R (R Z2131 u106 106) u109 109),Z5803,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R Z2907 u128 128),Z6761,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4366,(R Z7484 u46 46),(R u14 Z669 14)⟩,⟨(R u96 Z1583 96),Z5453,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6924 u13 13),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u4 Z978 4),Z4545,(R Z7787 u46 46),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5555,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6260 u13 13),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,Z7085,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7125,(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z4570 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),Z5580,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2635,Z6322,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z218 65),Z3739,Z7259,(R u65 Z218 65)⟩,⟨(R u87 Z1209 87),Z4688,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2026,Z5745,Z2026,Z2026⟩,⟨(R u53 Z2758 53),Z6570,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4149 u106 106),(R Z7385 u13 13),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1426 96),(R Z5152 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2214,(R Z5834 u109 109),Z2214,Z2214⟩,⟨(R u121 Z2936 121),Z6819,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4413,(R Z7557 u46 46),(R u15 (R u14 Z759 14) 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5486 u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u15 Z2421 15),Z6121,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3205 u128 128),Z6982,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,(R Z7148 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨Z1947,(R Z5672 u109 109),Z1947,Z1947⟩,⟨(R Z2691 u60 60),Z6370,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z280 u78 78),Z3799,(R Z7301 u13 13),(R Z280 u78 78)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4717,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2060,(R (R Z5766 u106 106) u109 109),Z2060,Z2060⟩,⟨Z2805,Z6642,Z2805,Z2805⟩⟩,⟨⟨(R u4 Z554 4),Z4173,(R Z7430 u46 46),(R u4 Z554 4)⟩,⟨Z1495,Z5174,Z1495,Z1495⟩,⟨Z2239,Z5859,Z2239,Z2239⟩,⟨(R u57 (R u26 Z2956 26) 57),(R Z6865 u46 46),(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u26 Z869 26),Z4486,Z7675,(R u26 Z869 26)⟩,⟨Z1735,Z5521,Z1735,Z1735⟩,⟨Z2463,Z6158,Z2463,Z2463⟩,⟨Z3263,Z7044,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3671,(R Z7178 u13 13),(R u4 Z149 4)⟩,⟨Z1121,(R Z4633 u109 109),Z1121,Z1121⟩,⟨Z1972,Z5696,Z1972,Z1972⟩,⟨(R u53 Z2721 53),Z6450,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3866,(R Z7335 u13 13),(R u4 Z351 4)⟩,⟨(R u26 Z1312 26),Z5097,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2081,(R Z5788 u106 106),Z2081,Z2081⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6728,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4344,(R Z7457 u46 46),(R u68 Z590 68)⟩,⟨(R u96 Z1528 96),(R Z5423 u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u124 Z2287 124),Z5989,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3037 121),Z6905,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z941,Z4511,(R Z7723 u46 46),Z941⟩,⟨Z1799,(R Z5542 u106 106),Z1799,Z1799⟩,⟨Z2498,Z6224,Z2498,Z2498⟩,⟨Z3355,Z7068,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3713,Z7200,(R u68 Z167 68)⟩,⟨(R u87 Z1166 87),Z4659,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2004,Z5720,Z2004,Z2004⟩,⟨(R u117 Z2741 117),Z6502,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3887,(R Z7357 u13 13),(R u65 Z418 65)⟩,⟨Z1372,Z5129,Z1372,Z1372⟩,⟨(R Z2157 u46 46),Z5812,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2911 u128 128),(R Z6768 u13 13),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4377,(R Z7508 u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u87 Z1590 87),(R Z5464 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u15 Z2405 15),Z6046,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z6928 u13 13) u46 46),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u4 Z986 4),Z4550,(R Z7804 u46 46),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R Z5560 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2573,(R Z6272 u13 13),Z2573,Z2573⟩,⟨Z3467,(R Z7091 u46 46),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,Z7131,(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),(R Z4581 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),(R Z5655 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2658,(R Z6334 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u14 Z236 14),Z3763,Z7275,(R u14 Z236 14)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z4693,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨(R u53 Z2762 53),Z6584,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z517,Z4156,(R (R Z7392 u13 13) u46 46),Z517⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5157 u109 109),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2219,Z5841,Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z6836,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z773 14),Z4418,Z7578,(R u14 Z773 14)⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z6130,Z2444,Z2444⟩,⟨Z3211,Z6998,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R Z7154 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,Z4616,Z1100,Z1100⟩,⟨Z1952,Z5679,Z1952,Z1952⟩,⟨Z2698,Z6384,Z2698,Z2698⟩⟩,⟨⟨(R u87 Z310 87),Z3808,(R Z7305 u13 13),(R u87 Z310 87)⟩,⟨(R u121 Z1277 121),Z4729,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2066,(R Z5770 u106 106),Z2066,Z2066⟩,⟨(R u53 Z2809 53),Z6662,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4182,Z7439,(R u4 Z561 4)⟩,⟨Z1499,Z5179,Z1499,Z1499⟩,⟨Z2243,Z5868,Z2243,Z2243⟩,⟨Z2999,(R Z6878 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u26 Z882 26),Z4493,Z7685,(R u26 Z882 26)⟩,⟨(R Z1760 u106 106),Z5525,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2473 64),Z6174,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨(R u64 Z3278 64),(R Z7053 u13 13),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3679,(R Z7182 u13 13),(R u4 Z154 4)⟩,⟨Z1125,(R Z4642 u109 109),Z1125,Z1125⟩,⟨Z1976,Z5704,Z1976,Z1976⟩,⟨(R u53 Z2726 53),Z6462,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3875,(R (R Z7339 u13 13) u46 46),(R u68 Z365 68)⟩,⟨Z1342,Z5103,Z1342,Z1342⟩,⟨(R u57 Z2089 57),(R Z5794 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2876 64),Z6739,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4354,(R Z7470 u46 46),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5429,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R (R Z2319 u13 13) u46 46),Z6002,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨(R u121 Z3041 121),(R Z6913 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u87 Z954 87),Z4520,(R Z7744 u46 46),(R u87 Z954 87)⟩,⟨Z1808,(R Z5546 u106 106),Z1808,Z1808⟩,⟨(R Z2504 u128 128),(R Z6242 u13 13),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3382,Z7074,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3719,Z7217,(R u68 Z171 68)⟩,⟨(R u87 Z1174 87),Z4668,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2009,(R Z5725 u109 109),Z2009,Z2009⟩,⟨(R u117 Z2745 117),Z6524,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3902,(R Z7364 u13 13),(R u65 Z427 65)⟩,⟨Z1379,Z5133,Z1379,Z1379⟩,⟨(R Z2161 u46 46),(R Z5818 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),(R Z6774 u13 13),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4388,Z7519,(R u15 Z713 15)⟩,⟨(R u96 Z1634 96),(R Z5468 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2409,Z6062,Z2409,Z2409⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6935,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4556 u106 106),(R Z7823 u46 46),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z5565 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2583,(R Z6284 u13 13),Z2583,Z2583⟩,⟨Z3505,(R Z7103 u46 46),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R Z7114 u46 46),(R u1 Z6 1)⟩,⟨(R u68 Z1010 68),(R Z4561 u106 106),(R Z7837 u46 46),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z5571,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2607,Z6302,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z202 65),Z3727,Z7238,(R u65 Z202 65)⟩,⟨(R u87 Z1180 87),Z4674,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2018,Z5732,Z2018,Z2018⟩,⟨(R u117 Z2751 117),Z6546,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z440,Z4130,(R (R Z7373 u13 13) u46 46),Z440⟩,⟨Z1391,Z5144,Z1391,Z1391⟩,⟨Z2194,(R Z5824 u109 109),Z2194,Z2194⟩,⟨(R u57 Z2929 57),(R Z6789 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4397,(R Z7535 u46 46),(R u15 Z724 15)⟩,⟨(R u96 Z1643 96),Z5475,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2414 15),(R Z6086 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6944,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,Z7137,(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z4588 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R (R Z5664 u106 106) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2665,Z6350,Z2665,Z2665⟩⟩,⟨⟨Z251,Z3782,(R Z7294 u13 13),Z251⟩,⟨(R u96 Z1223 96),Z4705,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2051,(R Z5757 u106 106),Z2051,Z2051⟩,⟨(R u117 Z2783 117),(R Z6614 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4162,Z7402,(R Z541 u79 79)⟩,⟨(R Z1471 u13 13),(R Z5166 u109 109),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2225,Z5848,Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z6849,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4474 u106 106),(R Z7639 u46 46),(R u1 Z825 1)⟩,⟨Z1712,Z5498,Z1712,Z1712⟩,⟨(R Z2452 u79 79),Z6140,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3237,(R Z7031 u46 46),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,Z7164,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R Z4622 u109 109),Z1110,Z1110⟩,⟨Z1964,Z5687,Z1964,Z1964⟩,⟨Z2704,Z6402,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z335 4),Z3835,(R Z7321 u13 13),(R u4 Z335 4)⟩,⟨(R u26 Z1294 26),Z5090,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2072,(R Z5777 u106 106),Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z6680,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4188,Z7445,(R u68 Z577 68)⟩,⟨(R u14 Z1508 14),Z5186,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2267 u60 60),Z5962,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3014 57),Z6887,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z915 u90 90),Z4500,Z7702,(R Z915 u90 90)⟩,⟨Z1765,(R Z5532 u106 106),Z1765,Z1765⟩,⟨Z2484,Z6202,Z2484,Z2484⟩,⟨Z3325,(R Z7058 u13 13),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,Z7190,(R u68 Z160 68)⟩,⟨(R u87 Z1158 87),(R Z4648 u109 109),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1986,(R Z5711 u106 106),Z1986,Z1986⟩,⟨(R u53 Z2732 53),(R Z6480 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3880,(R Z7347 u13 13),(R u68 Z373 68)⟩,⟨Z1352,Z5108,Z1352,Z1352⟩,⟨(R u57 Z2102 57),Z5800,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2897,Z6750,Z2897,Z2897⟩⟩,⟨⟨(R u14 Z663 14),Z4363,(R Z7479 u46 46),(R u14 Z663 14)⟩,⟨(R u15 Z1572 15),Z5449,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6020,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u124 Z3093 124),(R Z6921 u13 13),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z970,Z4533,Z7773,Z970⟩,⟨Z1817,Z5552,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6254 u13 13),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3452,Z7080,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z7119,(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),(R Z4565 u106 106),(R Z7849 u46 46),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),Z5576,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,Z6314,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z212 65),Z3735,Z7248,(R u65 Z212 65)⟩,⟨(R (R Z1204 u23 23) u32 32),Z4679,(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2023,Z5739,Z2023,Z2023⟩,⟨(R u53 Z2755 53),(R Z6556 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4141,(R Z7380 u13 13),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u26 Z1396 26),(R (R Z5149 u106 106) u109 109),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2207,(R Z5830 u109 109),Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R Z6802 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),Z4403,Z7546,(R u15 (R Z729 u13 13) 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5480,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2418,(R Z6106 u13 13),Z2418,Z2418⟩,⟨Z3201,Z6972,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3587,(R Z7141 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,Z4596,Z1087,Z1087⟩,⟨Z1937,(R Z5668 u106 106),Z1937,Z1937⟩,⟨Z2678,Z6364,Z2678,Z2678⟩⟩,⟨⟨(R Z276 u78 78),Z3787,(R Z7298 u13 13),(R Z276 u78 78)⟩,⟨Z1235,Z4714,Z1235,Z1235⟩,⟨Z2056,(R (R Z5762 u106 106) u109 109),Z2056,Z2056⟩,⟨(R u117 Z2787 117),Z6630,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,Z4168,Z7414,Z546⟩,⟨Z1476,(R Z5171 u109 109),Z1476,Z1476⟩,⟨Z2236,Z5855,Z2236,Z2236⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6853,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4482 u109 109),(R Z7663 u46 46),(R u65 Z849 65)⟩,⟨Z1726,Z5504,Z1726,Z1726⟩,⟨(R u64 Z2460 64),(R Z6154 u46 46),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R Z3259 u128 128),Z7040,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3649,(R Z7175 u13 13),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,(R Z4628 u109 109),Z1118,Z1118⟩,⟨Z1968,Z5692,Z1968,Z1968⟩,⟨(R u124 Z2709 124),Z6426,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3841,(R Z7329 u13 13),(R u4 Z345 4)⟩,⟨(R u26 Z1305 26),(R Z5094 u109 109),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2078,(R Z5782 u106 106),Z2078,Z2078⟩,⟨(R u117 Z2844 117),(R Z6715 u13 13),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4324,Z7454,(R u68 Z586 68)⟩,⟨(R u26 Z1518 26),Z5419,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u124 Z2276 124),Z5978,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6898,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z932,Z4508,(R Z7714 u46 46),Z932⟩,⟨Z1789,Z5538,Z1789,Z1789⟩,⟨Z2491,(R Z6218 u46 46),Z2491,Z2491⟩,⟨Z3341,(R Z7063 u13 13),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3708,Z7197,(R u68 Z164 68)⟩,⟨(R u87 Z1163 87),Z4653,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2001,(R Z5717 u109 109),Z2001,Z2001⟩,⟨(R u117 Z2738 117),Z6494,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R Z7354 u13 13),(R u1 Z389 1)⟩,⟨Z1364,Z5113,Z1364,Z1364⟩,⟨Z2138,Z5806,Z2138,Z2138⟩,⟨Z2908,(R Z6764 u13 13),Z2908,Z2908⟩⟩,⟨⟨(R (R u14 (R Z675 u13 13) 14) u46 46),Z4368,Z7486,(R (R u14 (R Z675 u13 13) 14) u46 46)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5460,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2402,(R Z6038 u13 13),Z2402,Z2402⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6925 u13 13),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u4 Z980 4),Z4546,Z7788,(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5557,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6262 u13 13),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3460,Z7086,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7128,(R u65 Z22 65)⟩,⟨(R u53 Z1041 53),(R Z4572 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),Z5582,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z6326,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z219 65),Z3741,(R Z7261 u46 46),(R u65 Z219 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z4689,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2027,Z5746,Z2027,Z2027⟩,⟨(R u53 Z2759 53),Z6576,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4150 u106 106),(R Z7386 u13 13),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u124 (R u96 Z1427 96) 124),(R Z5153 u106 106),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2215,(R Z5837 u109 109),Z2215,Z2215⟩,⟨(R u121 Z2937 121),Z6820,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4414,Z7558,(R u15 (R u14 Z760 14) 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5487 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2432,Z6122,Z2432,Z2432⟩,⟨(R Z3206 u128 128),Z6989,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,Z7149,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1097,Z4605,Z1097,Z1097⟩,⟨(R Z1948 u46 46),Z5673,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 Z2694 124),Z6372,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z281,Z3801,(R Z7302 u13 13),Z281⟩,⟨(R u57 Z1248 57),Z4718,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,(R (R Z5767 u106 106) u109 109),Z2061,Z2061⟩,⟨Z2806,Z6654,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z555 4),Z4174,Z7431,(R u4 Z555 4)⟩,⟨Z1496,Z5176,Z1496,Z1496⟩,⟨Z2240,Z5862,Z2240,Z2240⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6870 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u26 Z873 26),Z4488,(R Z7678 u46 46),(R u26 Z873 26)⟩,⟨Z1736,(R Z5522 u106 106),Z1736,Z1736⟩,⟨(R u64 Z2464 64),Z6162,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u64 Z3266 64),Z7048,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3674,(R Z7179 u13 13),(R u4 Z150 4)⟩,⟨Z1122,(R Z4634 u109 109),Z1122,Z1122⟩,⟨Z1973,Z5697,Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z6454,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R Z7336 u13 13),(R u4 Z352 4)⟩,⟨(R u26 Z1313 26),Z5098,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2082,(R Z5789 u109 109),Z2082,Z2082⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6732 u13 13),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4346,Z7458,(R u68 Z592 68)⟩,⟨(R u96 Z1530 96),Z5424,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2290 u106 106),Z5990,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3038 121),Z6906,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u87 Z948 87),Z4512,Z7724,(R u87 Z948 87)⟩,⟨Z1802,(R (R Z5543 u106 106) u109 109),Z1802,Z1802⟩,⟨(R Z2501 u128 128),(R Z6234 u13 13),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3357,Z7071,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3715,Z7204,(R u68 Z168 68)⟩,⟨(R u87 Z1167 87),Z4660,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2005,Z5721,Z2005,Z2005⟩,⟨(R u117 Z2742 117),Z6510,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3889,(R (R Z7358 u13 13) u46 46),(R u65 Z421 65)⟩,⟨Z1373,(R Z5130 u109 109),Z1373,Z1373⟩,⟨(R Z2158 u46 46),Z5813,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2914 57),(R Z6769 u13 13),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4381 u106 106),Z7509,(R u15 Z710 15)⟩,⟨(R u87 Z1594 87),(R (R Z5465 u106 106) u109 109),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2406,Z6050,Z2406,Z2406⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z6929 u13 13),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u4 Z987 4),Z4552,(R Z7812 u46 46),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),(R Z5561 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,(R (R Z6278 u13 13) u46 46),Z2576,Z2576⟩,⟨Z3489,Z7092,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7132,(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),(R Z4582 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1893,Z5656,Z1893,Z1893⟩,⟨Z2659,(R Z6336 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u14 Z237 14),Z3775,(R Z7279 u46 46),(R u14 Z237 14)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z4694,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2032,(R (R Z5753 u106 106) u109 109),Z2032,Z2032⟩,⟨(R u53 Z2763 53),(R Z6586 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z523,(R Z4157 u109 109),(R (R Z7393 u13 13) u46 46),Z523⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5158,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2220,Z5842,Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z6839,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4420,(R Z7584 u46 46),(R u96 Z803 96)⟩,⟨(R u65 Z1698 65),Z5493,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u109 109),Z6132,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R u64 Z3216 64),(R Z7005 u46 46),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7155,Z88⟩,⟨Z1101,Z4617,Z1101,Z1101⟩,⟨Z1954,(R Z5680 u109 109),Z1954,Z1954⟩,⟨Z2699,(R Z6386 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u87 Z317 87),Z3809,(R Z7309 u13 13),(R u87 Z317 87)⟩,⟨(R u121 Z1279 121),Z4730,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,(R Z5772 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2817 53),Z6666,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4184,(R Z7440 u46 46),(R u4 Z563 4)⟩,⟨Z1500,Z5181,Z1500,Z1500⟩,⟨Z2244,Z5871,Z2244,Z2244⟩,⟨(R u57 Z3010 57),(R Z6879 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z887,Z4494,Z7688,Z887⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨(R u64 Z2474 64),Z6182,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨(R u64 (R Z3285 u60 60) 64),(R Z7054 u13 13),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3682,(R Z7183 u13 13),(R u4 Z155 4)⟩,⟨Z1126,(R Z4643 u109 109),Z1126,Z1126⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u53 Z2727 53),Z6466,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R Z7340 u13 13),(R u68 Z366 68)⟩,⟨Z1346,Z5104,Z1346,Z1346⟩,⟨(R u57 Z2091 57),(R Z5795 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 Z2877 64),Z6740,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4355,Z7471,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1553,Z5430,Z1553,Z1553⟩,⟨(R (R Z2320 u13 13) u46 46),Z6006,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R u124 Z3086 124),Z6914,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u87 Z956 87),(R Z4522 u109 109),(R Z7759 u46 46),(R u87 Z956 87)⟩,⟨Z1813,(R Z5547 u106 106),Z1813,Z1813⟩,⟨(R Z2505 u128 128),(R Z6246 u13 13),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3385,Z7076,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3721,(R Z7223 u46 46),(R u68 Z172 68)⟩,⟨(R u87 Z1176 87),Z4670,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2010,(R Z5726 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2747 117),Z6534,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3926,(R Z7365 u13 13),(R u65 Z428 65)⟩,⟨Z1381,Z5134,Z1381,Z1381⟩,⟨(R Z2162 u46 46),(R Z5819 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2922 57),(R (R Z6775 u13 13) u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4389 u109 109),Z7522,(R u15 Z714 15)⟩,⟨(R u96 Z1635 96),(R Z5469 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u15 Z2410 15),Z6070,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6936,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4557 u106 106) u109 109),Z7824,(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5566,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,(R Z6286 u13 13),Z2585,Z2585⟩,⟨Z3527,Z7104,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7115,(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R Z4562 u106 106),(R Z7838 u46 46),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),Z5572,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2608,Z6306,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z206 65),Z3729,Z7239,(R u65 Z206 65)⟩,⟨(R u87 Z1181 87),Z4676,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2020,Z5736,Z2020,Z2020⟩,⟨(R u117 Z2752 117),Z6550,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4131,(R Z7374 u13 13),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1392,Z5146,Z1392,Z1392⟩,⟨Z2196,(R Z5826 u109 109),Z2196,Z2196⟩,⟨(R u121 Z2930 121),Z6790,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4398,Z7536,(R u15 Z725 15)⟩,⟨(R u96 Z1644 96),Z5476,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2415,(R Z6088 u46 46),Z2415,Z2415⟩,⟨Z3158,Z6948,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,Z7138,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z4589 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),(R Z5665 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,Z6354,Z2666,Z2666⟩⟩,⟨⟨Z264,Z3783,(R Z7295 u13 13),Z264⟩,⟨Z1224,Z4706,Z1224,Z1224⟩,⟨Z2052,(R Z5759 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2784 117),(R Z6616 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z543,Z4165,(R Z7407 u46 46),Z543⟩,⟨(R Z1472 u13 13),(R Z5167 u109 109),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2228,Z5849,Z2228,Z2228⟩,⟨Z2946,Z6850,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z840 65),(R Z4476 u106 106),Z7640,(R u65 Z840 65)⟩,⟨Z1718,Z5499,Z1718,Z1718⟩,⟨(R (R Z2453 u79 79) u109 109),Z6145,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3256,Z7034,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,(R Z7167 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R Z4624 u109 109),Z1113,Z1113⟩,⟨Z1965,Z5688,Z1965,Z1965⟩,⟨Z2705,Z6410,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z339 4),Z3837,(R Z7322 u13 13),(R u4 Z339 4)⟩,⟨(R u26 Z1299 26),Z5091,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2073,(R Z5778 u106 106),Z2073,Z2073⟩,⟨(R u117 Z2835 117),(R Z6690 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4313,(R Z7449 u46 46),(R u68 Z580 68)⟩,⟨Z1509,Z5188,Z1509,Z1509⟩,⟨(R Z2268 u60 60),(R Z5966 u13 13),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3015 57),Z6891,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z916 u90 90),Z4505,(R Z7708 u46 46),(R Z916 u90 90)⟩,⟨Z1782,(R Z5534 u109 109),Z1782,Z1782⟩,⟨Z2485,Z6206,Z2485,Z2485⟩,⟨Z3331,(R Z7059 u13 13),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3694,Z7191,(R u68 Z161 68)⟩,⟨(R u87 Z1160 87),Z4649,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1988,(R Z5713 u106 106),Z1988,Z1988⟩,⟨(R u53 Z2735 53),Z6482,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3881,(R (R Z7349 u13 13) u46 46),(R u68 Z377 68)⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨(R u121 Z2123 121),Z5801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,Z6755,Z2904,Z2904⟩⟩,⟨⟨(R u14 Z664 14),Z4364,Z7480,(R u14 Z664 14)⟩,⟨(R u96 Z1580 96),Z5450,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6022,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u124 Z3094 124),(R Z6922 u13 13),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z973 4),Z4537,Z7782,(R u4 Z973 4)⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6256 u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3454,Z7083,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,Z7123,(R u1 Z18 1)⟩,⟨Z1023,(R Z4566 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1864 68),Z5577,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,Z6316,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R Z7253 u46 46),(R u65 Z213 65)⟩,⟨(R (R Z1207 u23 23) u32 32),Z4685,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2024,Z5741,Z2024,Z2024⟩,⟨(R u53 Z2756 53),Z6560,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4142,(R Z7383 u13 13),(R (R Z487 u78 78) u90 90)⟩,⟨(R u26 Z1397 26),(R Z5150 u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2210,(R Z5831 u109 109),Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z6803,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),Z4405,Z7549,(R u15 (R Z731 u13 13) 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5482 u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u15 Z2419 15),Z6110,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3203,(R Z6978 u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,Z7142,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z4598,Z1088,Z1088⟩,⟨(R Z1945 u46 46),(R Z5670 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2679,Z6366,Z2679,Z2679⟩⟩,⟨⟨Z277,Z3789,(R Z7299 u13 13),Z277⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4715,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2058,(R (R Z5763 u106 106) u109 109),Z2058,Z2058⟩,⟨(R u117 Z2788 117),Z6634,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4169,(R Z7419 u46 46),(R u4 Z548 4)⟩,⟨Z1479,Z5172,Z1479,Z1479⟩,⟨Z2237,Z5856,Z2237,Z2237⟩,⟨(R u57 Z2954 57),Z6854,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4484 u109 109),(R Z7669 u46 46),(R u65 Z851 65)⟩,⟨Z1729,Z5505,Z1729,Z1729⟩,⟨Z2461,(R Z6156 u46 46),Z2461,Z2461⟩,⟨(R Z3260 u128 128),Z7042,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3651,(R Z7176 u13 13),(R u4 Z144 4)⟩,⟨Z1119,(R Z4629 u109 109),Z1119,Z1119⟩,⟨Z1970,Z5693,Z1970,Z1970⟩,⟨(R u124 Z2710 124),(R Z6436 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3854,(R Z7333 u13 13),(R u4 Z346 4)⟩,⟨(R u26 Z1310 26),Z5095,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2079,(R Z5784 u106 106),Z2079,Z2079⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6721,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4330 u106 106),Z7455,(R u68 Z587 68)⟩,⟨(R u26 (R u14 Z1519 14) 26),(R Z5421 u106 106),(R u26 (R u14 Z1519 14) 26),(R u26 (R u14 Z1519 14) 26)⟩,⟨(R u124 Z2278 124),Z5982,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6901 u13 13),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z938 u23 23),Z4509,(R Z7719 u46 46),(R Z938 u23 23)⟩,⟨Z1796,Z5540,Z1796,Z1796⟩,⟨Z2493,(R Z6220 u46 46),Z2493,Z2493⟩,⟨Z3351,(R (R Z7064 u13 13) u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3710,(R Z7198 u46 46),(R u68 Z165 68)⟩,⟨(R u87 Z1164 87),Z4656,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2002,Z5718,Z2002,Z2002⟩,⟨(R u117 Z2739 117),Z6496,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3885,(R Z7355 u13 13),(R u1 Z396 1)⟩,⟨Z1367,Z5114,Z1367,Z1367⟩,⟨Z2145,Z5807,Z2145,Z2145⟩,⟨(R Z2909 u128 128),(R Z6766 u13 13),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z676 u13 13) 14) u46 46),Z4373,Z7490,(R (R u14 (R Z676 u13 13) 14) u46 46)⟩,⟨(R u96 Z1586 96),Z5462,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2403,(R Z6040 u13 13),Z2403,Z2403⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6926 u13 13),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u4 Z982 4),Z4548,(R Z7791 u46 46),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5558,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2560,(R Z6266 u13 13),Z2560,Z2560⟩,⟨Z3462,Z7087,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,Z7129,(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R Z4573 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),Z5583,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2645,Z6328,Z2645,Z2645⟩⟩,⟨⟨Z225,Z3756,Z7262,Z225⟩,⟨(R u87 Z1211 87),Z4690,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2028,Z5748,Z2028,Z2028⟩,⟨(R u53 Z2760 53),Z6578,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z493,(R Z4152 u106 106),(R (R Z7388 u13 13) u46 46),Z493⟩,⟨(R u124 Z1429 124),(R Z5155 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2216,Z5838,Z2216,Z2216⟩,⟨(R u121 Z2938 121),(R Z6825 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4416,(R Z7561 u46 46),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u1 Z1663 1),Z5488,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2433,Z6126,Z2433,Z2433⟩,⟨(R Z3207 u128 128),Z6992,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,Z7150,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,Z4608,Z1098,Z1098⟩,⟨(R Z1949 u46 46),Z5675,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2695,Z6378,Z2695,Z2695⟩⟩,⟨⟨(R u15 Z290 15),Z3803,(R (R Z7303 u13 13) u46 46),(R u15 Z290 15)⟩,⟨(R u121 Z1274 121),Z4719,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2064,(R Z5768 u106 106),Z2064,Z2064⟩,⟨(R u53 Z2807 53),(R Z6658 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4175,Z7434,(R u4 Z557 4)⟩,⟨Z1497,Z5177,Z1497,Z1497⟩,⟨Z2241,Z5864,Z2241,Z2241⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6871,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u26 Z875 26),Z4489,(R Z7682 u46 46),(R u26 Z875 26)⟩,⟨Z1744,Z5523,Z1744,Z1744⟩,⟨(R u64 Z2471 64),(R Z6170 u13 13),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R u64 Z3267 64),(R Z7049 u46 46),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3675,(R Z7180 u13 13),(R u4 Z152 4)⟩,⟨Z1123,(R Z4636 u109 109),Z1123,Z1123⟩,⟨Z1974,Z5698,Z1974,Z1974⟩,⟨(R u53 Z2724 53),Z6456,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R Z7337 u13 13),(R u4 Z353 4)⟩,⟨(R u26 Z1314 26),Z5100,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2083,(R Z5790 u109 109),Z2083,Z2083⟩,⟨Z2859,Z6734,Z2859,Z2859⟩⟩,⟨⟨Z595,Z4349,Z7459,Z595⟩,⟨Z1535,Z5425,Z1535,Z1535⟩,⟨(R Z2316 u46 46),Z5994,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3039 121),Z6907,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u87 Z950 87),(R Z4513 u106 106),(R Z7727 u46 46),(R u87 Z950 87)⟩,⟨Z1803,(R Z5544 u106 106),Z1803,Z1803⟩,⟨Z2502,(R Z6236 u13 13),Z2502,Z2502⟩,⟨Z3359,Z7072,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3716,Z7205,(R u68 Z169 68)⟩,⟨(R u87 Z1169 87),Z4665,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2007,Z5723,Z2007,Z2007⟩,⟨(R u117 Z2743 117),(R Z6518 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3890,(R Z7359 u13 13),(R u65 Z422 65)⟩,⟨Z1375,Z5131,Z1375,Z1375⟩,⟨(R Z2159 u46 46),Z5816,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2917 57),(R Z6770 u13 13),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4382 u106 106),Z7513,(R u15 Z711 15)⟩,⟨(R u87 Z1597 87),(R Z5466 u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2407,Z6054,Z2407,Z2407⟩,⟨Z3105,Z6932,Z3105,Z3105⟩⟩,⟨⟨(R u4 Z989 4),(R Z4553 u106 106),(R Z7819 u46 46),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z5562 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2581,(R (R Z6280 u13 13) u46 46),Z2581,Z2581⟩,⟨Z3495,Z7096,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R Z7133 u46 46),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4585 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1900 117),Z5659,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2660,Z6338,Z2660,Z2660⟩⟩,⟨⟨(R u14 Z242 14),Z3776,Z7280,(R u14 Z242 14)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z4701,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2033,(R Z5754 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2780 117),Z6594,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z529,(R Z4158 u109 109),(R Z7395 u13 13),Z529⟩,⟨Z1447,Z5161,Z1447,Z1447⟩,⟨Z2221,Z5843,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z6840,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4470,Z7588,(R u96 Z804 96)⟩,⟨(R u65 Z1700 65),Z5494,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6133,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R u64 Z3218 64),Z7006,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3633,(R Z7159 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1102,Z4618,Z1102,Z1102⟩,⟨Z1959,(R Z5681 u109 109),Z1959,Z1959⟩,⟨(R u124 Z2700 124),(R Z6388 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u87 Z323 87),Z3823,(R Z7310 u13 13),(R u87 Z323 87)⟩,⟨(R u121 Z1280 121),Z4731,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2068,(R Z5773 u106 106),Z2068,Z2068⟩,⟨(R u53 Z2818 53),(R Z6674 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4185,Z7441,(R u4 Z564 4)⟩,⟨(R u26 Z1505 26),Z5182,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2246,Z5927,Z2246,Z2246⟩,⟨(R u57 Z3011 57),Z6884,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z911 u90 90),Z4496,Z7692,(R Z911 u90 90)⟩,⟨(R Z1762 u106 106),Z5527,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2476 u46 46),Z6186,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u64 (R (R Z3290 u32 32) u60 60) 64),(R Z7055 u13 13),(R u64 (R (R Z3290 u32 32) u60 60) 64),(R u64 (R (R Z3290 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3683,(R (R Z7184 u13 13) u46 46),(R u4 Z157 4)⟩,⟨Z1127,(R Z4645 u109 109),Z1127,Z1127⟩,⟨Z1982,(R Z5708 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2728 53),Z6470,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3877,(R Z7341 u13 13),(R u68 Z367 68)⟩,⟨Z1347,(R Z5105 u106 106),Z1347,Z1347⟩,⟨(R u57 Z2093 57),Z5796,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2878,(R Z6744 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4356,Z7474,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u15 Z1565 15),(R Z5444 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2388,Z6010,Z2388,Z2388⟩,⟨(R u124 Z3087 124),Z6915,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z958,(R Z4524 u109 109),(R Z7763 u46 46),Z958⟩,⟨Z1814,(R Z5549 u106 106),Z1814,Z1814⟩,⟨(R Z2506 u128 128),(R Z6248 u13 13),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3427,Z7077,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3722,Z7224,(R u68 Z173 68)⟩,⟨(R u87 Z1177 87),Z4671,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2011,(R Z5728 u109 109),Z2011,Z2011⟩,⟨(R u117 Z2748 117),Z6538,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3954,(R (R Z7366 u13 13) u46 46),(R u65 Z430 65)⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨Z2189,(R Z5821 u109 109),Z2189,Z2189⟩,⟨(R u57 Z2926 57),(R Z6776 u13 13),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4390 u109 109),Z7523,(R u15 Z715 15)⟩,⟨(R u96 Z1637 96),(R Z5471 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2411 15),Z6074,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6937,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4558 u106 106) u109 109),(R Z7827 u46 46),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z5567,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2598,Z6294,Z2598,Z2598⟩,⟨Z3530,Z7108,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z7116,(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),(R Z4563 u106 106),Z7840,(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),Z5573,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2610,Z6310,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z207 65),Z3730,(R Z7244 u46 46),(R u65 Z207 65)⟩,⟨Z1182,Z4677,Z1182,Z1182⟩,⟨Z2021,Z5737,Z2021,Z2021⟩,⟨Z2753,Z6552,Z2753,Z2753⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4133,(R Z7377 u13 13),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1393,Z5147,Z1393,Z1393⟩,⟨Z2198,(R Z5827 u109 109),Z2198,Z2198⟩,⟨(R u121 Z2931 121),Z6796,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 (R Z727 u13 13) 15),Z4400,(R Z7542 u46 46),(R u15 (R Z727 u13 13) 15)⟩,⟨(R u96 Z1646 96),Z5477,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u15 Z2416 15),Z6090,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3171 64),Z6949,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,Z7139,(R u65 Z33 65)⟩,⟨Z1076,(R Z4590 u109 109),Z1076,Z1076⟩,⟨Z1924,(R Z5666 u106 106),Z1924,Z1924⟩,⟨Z2667,Z6358,Z2667,Z2667⟩⟩,⟨⟨Z270,Z3784,(R Z7296 u13 13),Z270⟩,⟨(R u96 Z1226 96),Z4708,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2054,(R Z5760 u106 106),Z2054,Z2054⟩,⟨(R u117 Z2785 117),Z6618,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4166,Z7408,(R Z544 u79 79)⟩,⟨(R Z1473 u13 13),(R Z5168 u109 109),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2233,Z5852,Z2233,Z2233⟩,⟨(R u57 Z2951 57),Z6851,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4480,(R Z7648 u46 46),(R u65 Z843 65)⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨Z2454,Z6146,Z2454,Z2454⟩,⟨Z3257,(R Z7037 u13 13),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,(R Z7168 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z4625 u109 109),Z1114,Z1114⟩,⟨Z1966,Z5689,Z1966,Z1966⟩,⟨(R u124 Z2706 124),Z6418,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3839,(R Z7323 u13 13),(R u4 Z340 4)⟩,⟨(R u26 Z1300 26),(R Z5092 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2076,(R Z5779 u106 106),Z2076,Z2076⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6692 u46 46),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4314,Z7450,(R u68 Z581 68)⟩,⟨(R u14 Z1510 14),Z5189,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u124 Z2274 124),Z5970,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6892,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z917,Z4506,Z7709,Z917⟩,⟨Z1787,Z5536,Z1787,Z1787⟩,⟨Z2487,Z6210,Z2487,Z2487⟩,⟨Z3333,(R Z7060 u13 13),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,Z7192,(R u68 Z162 68)⟩,⟨(R u87 Z1161 87),Z4650,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1995,(R Z5715 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2736 53),Z6484,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3882,(R Z7350 u13 13),(R u68 Z378 68)⟩,⟨Z1358,Z5110,Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z5802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2906 u128 128),(R Z6760 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z666 14),Z4365,(R Z7483 u46 46),(R u14 Z666 14)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5452,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6030,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u124 Z3098 124),(R Z6923 u13 13),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z976 4),Z4540,Z7784,(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5554,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6258 u13 13),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,Z7084,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7124 u46 46),(R u65 Z20 65)⟩,⟨(R u53 Z1030 53),(R Z4569 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨Z2634,Z6318,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z214 65),Z3738,Z7254,(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),Z4686,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2025,Z5742,Z2025,Z2025⟩,⟨(R u53 Z2757 53),Z6562,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4146,(R (R Z7384 u13 13) u46 46),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5151 u106 106),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2212,(R Z5833 u109 109),Z2212,Z2212⟩,⟨(R u121 Z2935 121),(R Z6814 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z758,Z4406,(R Z7553 u46 46),Z758⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5484 u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u15 Z2420 15),Z6114,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3204,Z6979,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,Z7143,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z4600,Z1090,Z1090⟩,⟨(R Z1946 u46 46),(R Z5671 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2690 u60 60),Z6368,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z279 u78 78),Z3791,(R Z7300 u13 13),(R Z279 u78 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4716,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2059,(R (R Z5764 u106 106) u109 109),Z2059,Z2059⟩,⟨(R u117 Z2789 117),(R Z6638 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4170,Z7425,(R u4 Z551 4)⟩,⟨Z1481,Z5173,Z1481,Z1481⟩,⟨Z2238,Z5858,Z2238,Z2238⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z6859 u46 46),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨Z864,Z4485,(R Z7674 u46 46),Z864⟩,⟨Z1734,Z5508,Z1734,Z1734⟩,⟨(R u64 Z2462 64),Z6157,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R Z3261 u128 128),Z7043,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3665,(R Z7177 u13 13),(R u4 Z146 4)⟩,⟨Z1120,(R Z4632 u109 109),Z1120,Z1120⟩,⟨Z1971,Z5694,Z1971,Z1971⟩,⟨Z2715,Z6440,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z347 4),Z3861,(R Z7334 u13 13),(R u4 Z347 4)⟩,⟨(R u26 Z1311 26),Z5096,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2080,(R Z5785 u106 106),Z2080,Z2080⟩,⟨(R u117 Z2846 117),(R Z6727 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4336,Z7456,(R u68 Z589 68)⟩,⟨(R u14 Z1520 14),Z5422,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u124 Z2285 124),Z5986,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3036 121),Z6902,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z940 u23 23),Z4510,Z7720,(R Z940 u23 23)⟩,⟨Z1797,Z5541,Z1797,Z1797⟩,⟨Z2495,Z6222,Z2495,Z2495⟩,⟨Z3353,(R Z7065 u13 13),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3712,Z7199,(R u68 Z166 68)⟩,⟨(R u87 Z1165 87),Z4657,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2003,Z5719,Z2003,Z2003⟩,⟨(R u117 Z2740 117),Z6498,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3886,(R Z7356 u13 13),(R u65 Z415 65)⟩,⟨Z1370,(R Z5128 u106 106),Z1370,Z1370⟩,⟨Z2151,Z5810,Z2151,Z2151⟩,⟨(R Z2910 u128 128),(R Z6767 u13 13),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z677 u13 13) 14) u46 46),Z4374,Z7498,(R (R u14 (R Z677 u13 13) 14) u46 46)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5463,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2404,Z6042,Z2404,Z2404⟩,⟨(R u124 Z3102 124),(R Z6927 u13 13),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z984 4),Z4549,Z7797,(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z5559 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2572,(R Z6270 u13 13),Z2572,Z2572⟩,⟨Z3465,Z7089,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,Z7130,(R u65 Z25 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4574 u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1888 53),Z5586,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2649,Z6330,Z2649,Z2649⟩⟩,⟨⟨Z228,Z3762,Z7269,Z228⟩,⟨(R u87 Z1212 87),Z4692,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨(R u53 Z2761 53),Z6582,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4154,(R Z7389 u13 13),(R u15 Z512 15)⟩,⟨(R u124 Z1430 124),(R Z5156 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2217,Z5839,Z2217,Z2217⟩,⟨(R u121 Z2939 121),(R Z6835 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z771 14),Z4417,(R Z7574 u46 46),(R u14 Z771 14)⟩,⟨(R u65 Z1689 65),Z5490,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,Z6129,Z2435,Z2435⟩,⟨(R Z3208 u128 128),(R Z6997 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,Z7152,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,Z4613,Z1099,Z1099⟩,⟨(R Z1950 u46 46),Z5676,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 Z2697 124),Z6382,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z304 u23 23),Z3806,(R Z7304 u13 13),(R Z304 u23 23)⟩,⟨(R u121 Z1276 121),Z4720,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2065,(R Z5769 u106 106),Z2065,Z2065⟩,⟨(R u53 Z2808 53),(R Z6660 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4181,Z7435,(R u4 Z560 4)⟩,⟨Z1498,Z5178,Z1498,Z1498⟩,⟨Z2242,Z5865,Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R Z6874 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u26 Z879 26),Z4490,(R Z7683 u46 46),(R u26 Z879 26)⟩,⟨Z1750,(R Z5524 u109 109),Z1750,Z1750⟩,⟨Z2472,(R Z6172 u13 13),Z2472,Z2472⟩,⟨(R u64 Z3272 64),Z7050,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3677,(R Z7181 u13 13),(R u4 Z153 4)⟩,⟨Z1124,(R Z4641 u109 109),Z1124,Z1124⟩,⟨Z1975,Z5701,Z1975,Z1975⟩,⟨(R u53 Z2725 53),Z6460,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R Z7338 u13 13),(R u68 Z361 68)⟩,⟨Z1341,Z5101,Z1341,Z1341⟩,⟨(R u57 Z2086 57),(R Z5792 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2869,Z6738,Z2869,Z2869⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4353,(R Z7464 u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1541 96),Z5427,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2318 u13 13) u46 46),Z5998,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨(R u121 Z3040 121),Z6908,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z952,Z4517,Z7738,Z952⟩,⟨Z1805,(R Z5545 u106 106),Z1805,Z1805⟩,⟨(R Z2503 u128 128),(R Z6238 u13 13),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3373,Z7073,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3718,Z7212,(R u68 Z170 68)⟩,⟨(R u87 Z1172 87),Z4666,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2008,Z5724,Z2008,Z2008⟩,⟨(R u117 Z2744 117),(R Z6520 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3892,(R Z7362 u13 13),(R u65 Z424 65)⟩,⟨Z1377,Z5132,Z1377,Z1377⟩,⟨Z2160,(R Z5817 u109 109),Z2160,Z2160⟩,⟨(R u57 Z2918 57),(R Z6773 u13 13),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4384 u106 106),(R Z7518 u46 46),(R u15 Z712 15)⟩,⟨(R u96 Z1633 96),(R Z5467 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u15 Z2408 15),Z6058,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6934,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4554 u106 106),Z7820,(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z5564 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2582,(R Z6282 u13 13),Z2582,Z2582⟩,⟨Z3498,Z7098,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,Z7134,(R u65 Z29 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4586 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1903 117),Z5662,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,Z6340,Z2661,Z2661⟩⟩,⟨⟨(R u14 Z243 14),Z3778,(R Z7287 u46 46),(R u14 Z243 14)⟩,⟨(R u96 Z1219 96),Z4702,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2040,(R Z5755 u106 106),Z2040,Z2040⟩,⟨(R u117 Z2781 117),Z6606,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z535,(R Z4159 u109 109),Z7400,Z535⟩,⟨Z1469,Z5164,Z1469,Z1469⟩,⟨Z2222,Z5845,Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z6844 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4472,(R Z7601 u46 46),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1703 65),Z5495,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6134,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R u64 Z3220 64),(R Z7018 u46 46),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3637,Z7160,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,Z4620,Z1105,Z1105⟩,⟨Z1961,(R Z5683 u109 109),Z1961,Z1961⟩,⟨(R u124 Z2701 124),Z6392,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z329 u79 79),Z3830,(R (R Z7316 u13 13) u46 46),(R Z329 u79 79)⟩,⟨(R Z1282 u90 90),Z4732,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2070,(R Z5774 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2820 53),(R Z6676 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4186,Z7442,(R u4 Z566 4)⟩,⟨(R u26 (R u14 Z1506 14) 26),Z5183,(R u26 (R u14 Z1506 14) 26),(R u26 (R u14 Z1506 14) 26)⟩,⟨Z2264,Z5954,Z2264,Z2264⟩,⟨(R u57 Z3012 57),(R Z6885 u13 13),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z913,Z4497,Z7694,Z913⟩,⟨(R Z1763 u106 106),Z5528,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2481,Z6190,Z2481,Z2481⟩,⟨Z3317,(R Z7056 u13 13),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3684,(R Z7185 u13 13),(R u4 Z158 4)⟩,⟨Z1128,(R Z4646 u109 109),Z1128,Z1128⟩,⟨Z1984,(R (R Z5709 u106 106) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2729 53),Z6474,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R Z7343 u13 13),(R u68 Z371 68)⟩,⟨Z1348,Z5106,Z1348,Z1348⟩,⟨(R u57 Z2095 57),Z5797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2879 64),Z6745,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4361,(R Z7475 u46 46),(R (R Z650 u78 78) u109 109)⟩,⟨Z1566,Z5447,Z1566,Z1566⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6014 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u124 Z3088 124),(R Z6917 u13 13),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u87 Z961 87),Z4529,(R Z7764 u46 46),(R u87 Z961 87)⟩,⟨Z1815,(R Z5550 u106 106),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6250 u13 13),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z7078 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3725,(R Z7234 u46 46),(R u68 Z174 68)⟩,⟨(R u87 Z1178 87),Z4672,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2012,(R Z5730 u109 109),Z2012,Z2012⟩,⟨(R u117 Z2749 117),Z6540,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3966,(R Z7367 u13 13),(R u65 Z431 65)⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨Z2191,(R Z5822 u109 109),Z2191,Z2191⟩,⟨(R u57 Z2927 57),Z6779,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4393,Z7526,(R u15 Z722 15)⟩,⟨(R u96 Z1638 96),(R Z5472 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2412,Z6078,Z2412,Z2412⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6942 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4559 u106 106) u109 109),(R Z7833 u46 46),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z5568,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2601,Z6296,Z2601,Z2601⟩,⟨Z3531,Z7109,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36870 ok36870)
