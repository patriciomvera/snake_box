import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36402 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293529) (lf 140752253911108) (lf 90117)) (node (lf 7046766629) (lf 927837185984806940) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 113257214640206) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 990895281510252556) (lf 1958059) (lf 1958059))) (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 8053800988) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 1022431474018287628) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056403) (lf 1153022669609173012) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 125354929586183) (lf 1812111379) (lf 1812111379)) (node (lf 11437512781245633052694) (lf 10604183642) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 103367511432038939215151174) (lf 1044959918455324698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9335178535360133824700) (lf 8560145018799807512602) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1946378261) (lf 113258624057422) (lf 1946378261) (lf 1946378261)) (node (lf 140200551866543) (lf 1135006070466150452) (lf 140200551866543) (lf 140200551866543)) (node (lf 8707908163813707907236) (lf 124807858077766) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178789) (lf 1153035865627951152) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138823) (lf 3375461) (lf 140752254009424) (lf 1138823)) (node (lf 3154468899) (lf 1026919677798285340) (lf 3154468899) (lf 3154468899)) (node (lf 6107537483) (lf 8486529212276024311894) (lf 6107537483) (lf 6107537483)) (node (lf 1941733) (lf 6124994650483552600078) (lf 1941733) (lf 1941733))) (node (node (lf 13624254603) (lf 98959536390149) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 1135033558256893980) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843418129) (lf 1022431474152505358) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007269) (lf 972858889681436692) (lf 2007269) (lf 2007269))) (node (node (lf 83417800140907063963435012) (lf 95663954444295) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 138549069316208) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769431) (lf 1022425978204897318) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249059068) (lf 1153022670682914852) (lf 17249059068) (lf 17249059068))) (node (node (lf 104464276177038) (lf 138547391594586) (lf 104464276177038) (lf 104464276177038)) (node (lf 466993) (lf 9298077849736501100602) (lf 466993) (lf 466993)) (node (lf 135805189808295) (lf 15235514462) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391797) (lf 990896383974686776) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155205) (lf 3375473) (lf 1155205) (lf 1155205)) (node (lf 12684976269) (lf 1144016568389681180) (lf 12684976269) (lf 12684976269)) (node (lf 114912724082885) (lf 1035953265466703968) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 1153029266276384782) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961448974183116652550) (lf 9060483100) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 98966650486836) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 1022435872601735188) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 990893083158052886) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191877664902) (lf 98964972961844) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9224227824150620029082) (lf 1135002771931217966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244364) (lf 140754334122032) (lf 16913244364) (lf 16913244364)) (node (lf 3211529) (lf 8560118003799113007142) (lf 3211529) (lf 3211529))) (node (node (lf 8338730055520019054755) (lf 125353252028516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512800755716) (lf 8486529196882861523002) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454227497) (lf 6493920523659648335884) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408193) (lf 140752253812792) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598023) (lf 3449251) (lf 598023) (lf 598023)) (node (lf 1062952877964951692) (lf 113257214492700) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8707854109071898132620) (lf 9371981942711529554020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 990876590349172756) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 139646432673797) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 1026933975342153806) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832672917) (lf 1044959918186889238) (lf 14832672917) (lf 14832672917)) (node (lf 2072701) (lf 6936768489915630878746) (lf 2072701) (lf 2072701))) (node (node (lf 14563877013) (lf 1135009369739460666) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 918833287546896436) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315920) (lf 124809335242812) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227925) (lf 8560118009296671146032) (lf 3227925) (lf 3227925))) (node (node (lf 56628003266595) (lf 98966650126364) (lf 56628003266595) (lf 56628003266595)) (node (lf 118211393151171) (lf 1144026463994642508) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 990876589812301836) (lf 892971) (lf 892971)) (node (lf 3375437) (lf 1153049060572987452) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 90119) (lf 3440987) (lf 8560226107782356140102) (lf 90119)) (node (lf 11342766245) (lf 1026916379263352860) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1035941171509903438) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 1153029266142167052) (lf 2056363) (lf 2056363))) (node (node (lf 1646761) (lf 102263507337223) (lf 1646761) (lf 1646761)) (node (lf 131404458745999) (lf 126450683084828) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416656526) (lf 1044959917515800588) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1728691) (lf 846758100114833428) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 10604290168) (lf 5570224147) (lf 5570224147)) (node (lf 466997) (lf 126454441230432) (lf 466997) (lf 466997)) (node (lf 135804250415303) (lf 1022418281489170468) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902398014) (lf 936833391197290522) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 33537051025429) (lf 1135020364855738446) (lf 33537051025429) (lf 33537051025429)) (node (lf 139650796044462) (lf 1026919679140855860) (lf 139650796044462) (lf 139650796044462)) (node (lf 61029942616103) (lf 124809335406672) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309861) (lf 120958090985520) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3359079) (lf 120960775340120) (lf 1204363)) (node (lf 1433771) (lf 1135006070465789980) (lf 1433771) (lf 1433771)) (node (lf 13893214411) (lf 126450683084890) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 1153011674090078222) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 102263507337244) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 139646433361948) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 140752723230734) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523817079) (lf 1044916484390502420) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876947) (lf 1035923578652311559) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 837765194645454894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601495359512) (lf 124805710594086) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2105598) (lf 1153035864822644772) (lf 2105598) (lf 2105598))) (node (node (lf 794653) (lf 126452763508832) (lf 794653) (lf 794653)) (node (lf 5033730115) (lf 963872580879171642) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 17181728988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 1153029269094957112) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 12685025421) (lf 112156629106716) (lf 12685025421) (lf 12685025421)) (node (lf 121509793849485) (lf 1144039658134208608) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 1153040261392826382) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198713999) (lf 126450682527751) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661720085) (lf 102265185501242) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 140752723279892) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 990896381692985366) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410071) (lf 918836587491065914) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 1135002771931267118) (lf 1548349) (lf 1548349)) (node (lf 53332690001999) (lf 1022431476971077688) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 990896382766727206) (lf 3326217) (lf 3326217))) (node (node (lf 10773132748219717271556) (lf 1144039658738401380) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758963909) (lf 1144016568390123578) (lf 13758963909) (lf 13758963909)) (node (lf 108807751456828358694338600) (lf 7231790286609372577804) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 1153025970828460092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335897) (lf 3187075) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 117653784674332) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139599) (lf 1144040757646000230) (lf 44535523139599) (lf 44535523139599)) (node (lf 811059) (lf 7231862348601457147924) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 95668115922990) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 1144027565653999694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691476) (lf 1022408385213284378) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1711436586065690684) (lf 6936804518712649908250) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 50031738707987) (lf 112159112249420) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 963869282344288308) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 140754334220348) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 1153024870511509552) (lf 3211543) (lf 3211543))) (node (node (lf 783718705347707014) (lf 117658348077084) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7896134315035445444742) (lf 1144026463994773580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811083) (lf 7231862344203410636812) (lf 811083) (lf 811083)) (node (lf 3440975) (lf 1153035866567475262) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 140752253927494) (lf 286731)) (node (lf 11879653541) (lf 1135002771930857500) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 117655261102166) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 1153035863212032012) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812045835) (lf 9060614149) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 139646433230876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 1022399588314824718) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131109) (lf 990896381558767636) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 138549069406332) (lf 14161191059) (lf 14161191059)) (node (lf 991289) (lf 139648580960352) (lf 991289) (lf 991289)) (node (lf 135804116066455) (lf 1022431475628900388) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953151) (lf 1044956070164627482) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 87421577519247) (lf 117656670568534) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228358193) (lf 1135006070466281524) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563297027211302) (lf 140751447810128) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 140749300285488) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3506535) (lf 127558113624158) (lf 1597587)) (node (lf 12550791339) (lf 963872580610506780) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 139646433230938) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 7674638246268285353998) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 113254932381701) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 417827) (lf 837765198806204462) (lf 417827) (lf 417827)) (node (lf 941365585509941392) (lf 1022408384810631188) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 1153011674626949142) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1144009971790233646) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 918829987938271278) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311374549144) (lf 1022425978875985968) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260675) (lf 140748494979108) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 8926462048) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 102262098313274) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 17181925470) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359035) (lf 936849883871707192) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 15906349221) (lf 112158239719452) (lf 15906349221) (lf 15906349221)) (node (lf 121510062301325) (lf 1144040757645852768) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992432) (lf 6789077440436839301140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6420178585566483398790) (lf 7516422151) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025196665124454420) (lf 963882481047224396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352149) (lf 1022408384944848918) (lf 14564352149) (lf 14564352149)) (node (lf 13872496542763149099064) (lf 1153035863883120662) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5972893717) (lf 102263641817146) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504349) (lf 1135002771931463726) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451415) (lf 1044959920468590648) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 1153040263003439142) (lf 3260685) (lf 3260685))) (node (node (lf 12148056227) (lf 126451891093511) (lf 12148056227) (lf 12148056227)) (node (lf 56630151012419) (lf 9371873843126332932172) (lf 56630151012419) (lf 56630151012419)) (node (lf 1049465172316979368) (lf 8559955859918876213260) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293509) (lf 7969930291925018607676) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122137102) (lf 117655261069340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104501263) (lf 1022401787203895308) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056437) (lf 7010555462912068419604) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 113260301967438) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 1035945572643422294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1022421579353014298) (lf 1761367) (lf 1761367)) (node (lf 141304224653533) (lf 1153022670011826202) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 102815008776339) (lf 112159112495180) (lf 102815008776339) (lf 102815008776339)) (node (lf 516143) (lf 9371909858729212428340) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 140754334236734) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 1153025970023153712) (lf 3326231) (lf 3326231))) (node (node (lf 1035923583015338118) (lf 126454441230364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 963883577471844430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 1153018271025725452) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 140750239809598) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 972891875030270032) (lf 1138821)) (node (lf 15637815465) (lf 927840484519739420) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 117655261151318) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 140752253452300) (lf 7315693645) (lf 7315693645))) (node (node (lf 2885902347) (lf 10603429895) (lf 2885902347) (lf 2885902347)) (node (lf 3288719377) (lf 1135032458745249820) (lf 3288719377) (lf 3288719377)) (node (lf 62128917192783) (lf 1022413881966198798) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852564533) (lf 990906277163565076) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013756563) (lf 837765197128482862) (lf 12013756563) (lf 12013756563)) (node (lf 12416614568) (lf 1144039660281905252) (lf 12416614568) (lf 12416614568)) (node (lf 9076770979996205891734) (lf 1022413883576811558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 6789194542823244169252) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 855771350710796430) (lf 125353251864666) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516145) (lf 918836585008037946) (lf 516145) (lf 516145)) (node (lf 135805324288199) (lf 118753900347480) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457327) (lf 846777891324133432) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3359083) (lf 106501) (lf 106501)) (node (lf 12685025451) (lf 1035930175722176540) (lf 12685025451) (lf 12685025451)) (node (lf 42336231399437) (lf 1135032458745249882) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 990893082621181966) (lf 8523735119) (lf 8523735119))) (node (node (lf 13758472331) (lf 117656804573212) (lf 13758472331) (lf 13758472331)) (node (lf 12148170899) (lf 1026916383156109358) (lf 12148170899) (lf 12148170899)) (node (lf 114912656949392) (lf 1022424877485293588) (lf 114912656949392) (lf 114912656949392)) (node (lf 974951) (lf 8560036930209727168534) (lf 974951) (lf 974951))) (node (node (lf 118208171532435) (lf 1026919677798285319) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916399648923) (lf 8486466139891008454702) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844702937114) (lf 1044959919931719728) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3514795) (lf 1153018272770555942) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 1035953267547095140) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 102262098362426) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 7674485122781442850828) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 972878680890736696) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 1062952877965000868) (lf 113255738097692) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 130306960629901) (lf 138546787582048) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 6789095454835348815892) (lf 974965) (lf 974965))) (node (node (lf 7600842271574514024582) (lf 8053293063) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915996995749) (lf 1144026466142371916) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832836757) (lf 1022431474689376278) (lf 14832836757) (lf 14832836757)) (node (lf 1007675) (lf 140747555454998) (lf 1007675) (lf 1007675))) (node (node (lf 10268893333) (lf 102263641997370) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 837768494254080052) (lf 8389107765) (lf 8389107765)) (node (lf 53332690018385) (lf 1022424880169648188) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 6936804530807277813808) (lf 3260687) (lf 3260687))) (node (node (lf 15369412773) (lf 138547391594616) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 1026932871938179148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 6789095450437302304780) (lf 909421) (lf 909421)) (node (lf 3227975) (lf 1153040264479834172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 6443188252) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 1022418279878557708) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056439) (lf 6936804515414115024916) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 10603986951) (lf 14027202705) (lf 14027202705)) (node (lf 3825524759) (lf 1144031963700510806) (lf 3825524759) (lf 3825524759)) (node (lf 52232775720983) (lf 1022435873004388378) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445872513900345131228) (lf 990895282449776666) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 102265185853586) (lf 113258623877198) (lf 102265185853586) (lf 102265185853586)) (node (lf 8523341883) (lf 1144013269855060020) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 140754334285892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 1153030368069730352) (lf 3211553) (lf 3211553))) (node (node (lf 3825541159) (lf 139648580960284) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1135020364117262414) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 1153022669072302092) (lf 1941675) (lf 1941675)) (node (lf 3178841) (lf 1153030369411907652) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 140750642462788) (lf 155653)) (node (lf 3825606697) (lf 963865983540641820) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 113257751511118) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 846753702068322316) (lf 1859787) (lf 1859787))) (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 105015105904807) (lf 138546787336220) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071971074416656582) (lf 1022435872064864268) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056371) (lf 7010609506107596963860) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 126454441500774) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544570589206) (lf 138549069316186) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 103367511432038939215151126) (lf 140754333941786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 8560181047596826542106) (lf 2089087) (lf 2089087))) (node (node (lf 1946378253) (lf 113258758275150) (lf 1946378253) (lf 1946378253)) (node (lf 140200551866527) (lf 1144013269855109172) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003056068993060733092) (lf 1044959921408114758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 972874282844225584) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3391845) (lf 1044949469739335760) (lf 1204359)) (node (lf 3959808043) (lf 1035926877187244060) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 9371972927815693402198) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 1153003977508569102) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 98964972404764) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 1144040757645852700) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192777) (lf 1022435872199081998) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547829) (lf 120956211937300) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182728842672787832836) (lf 95666572099630) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 139648580960368) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 1022431475763118118) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249059068) (lf 1153024869706203172) (lf 17249059068) (lf 17249059068))) (node (node (lf 855771350710796430) (lf 125351037239301) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441185969646010416) (lf 9371864826031473524794) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870068535266394310) (lf 16846127198) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424565) (lf 855785090578890808) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (node (lf 12685025445) (lf 927853678659469340) (lf 12685025445) (lf 12685025445)) (node (lf 121510062301387) (lf 125351842578528) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 1153030365788028942) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593089371192508422) (lf 125351036682245) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 98966650683444) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761491) (lf 124809334915092) (lf 1761491) (lf 1761491)) (node (lf 139654554501334) (lf 1153022669743390742) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1253401) (lf 98964099989511) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 1035923578652721198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 1022420481854636088) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 990895283255083046) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 125352379449351) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 1026922977138868282) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738601) (lf 6789068428839538032652) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 140749837156408) (lf 3440961) (lf 3440961)))) (node (node (node (lf 204817) (lf 3473785) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 113257751363612) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1144039658134306916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 693635712783958036) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 139646903238684) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 1035941174596911182) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443285653) (lf 140752723296278) (lf 16443285653) (lf 16443285653)) (node (lf 1711436586065756268) (lf 990888685379911706) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 1144016568860000314) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 927840485727911988) (lf 16980091067) (lf 16980091067)) (node (lf 1859683) (lf 124807186989116) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 1153022671488221232) (lf 3277077) (lf 3277077))) (node (node (lf 6912598055) (lf 102265185058844) (lf 6912598055) (lf 6912598055)) (node (lf 127007486173379) (lf 8486529206778466173004) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 693631314737446924) (lf 909411) (lf 909411)) (node (lf 3391821) (lf 7969930293024530235454) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155655) (lf 3473755) (lf 1153035867104346182) (lf 155655)) (node (lf 11879653543) (lf 1035923578652311580) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 1144027563506401358) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 1153030365653811212) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 113258757996549) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 7516979228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416623758) (lf 140752723214348) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9224480056518695862450) (lf 8560136008302017871892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 10604306552) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 10604118112) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 1022420480512458788) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544365527102) (lf 8560226083593100328986) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1946329101) (lf 117656670388310) (lf 1946329101) (lf 1946329101)) (node (lf 139650796044446) (lf 1035926877858742324) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273252903) (lf 114355853836368) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 1044956071641022512) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3408231) (lf 140752254074968) (lf 1335435)) (node (lf 1400995) (lf 1144013269854748700) (lf 1400995) (lf 1400995)) (node (lf 13758980291) (lf 7516979290) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 7305658328797149446158) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 102263641554972) (lf 13624369291) (lf 13624369291)) (node (lf 434227) (lf 138546787581980) (lf 434227) (lf 434227)) (node (lf 114912858317001) (lf 140754333843470) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 140747421237268) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925139) (lf 95666438012974) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665754) (lf 837765195719196718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900407449987383320) (lf 1044959919260631078) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105596) (lf 1153040262869221412) (lf 2105596) (lf 2105596))) (node (node (lf 794649) (lf 126450683084807) (lf 794649) (lf 794649)) (node (lf 5570601027) (lf 963872581281824826) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 17181925596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 891813887597920312) (lf 3424567) (lf 3424567)))) (node (node (node (lf 122887) (lf 3506545) (lf 122887) (lf 122887)) (node (lf 15906349233) (lf 1026932871938015260) (lf 15906349233) (lf 15906349233)) (node (lf 121510062301381) (lf 126451354222688) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712428351662) (lf 140752253468686) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 96217938911371) (lf 126452897726492) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 1135009371282964538) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 140754333892628) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 1153029266813255702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893719) (lf 918836587625283642) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 1144009971320225838) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 1022435875017654328) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 936839988267057190) (lf 3178765) (lf 3178765))) (node (node (lf 10773348921001831055364) (lf 126452763590758) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15369609413) (lf 927853679867445324) (lf 15369609413) (lf 15369609413)) (node (lf 128108608659657) (lf 7674512144379207122956) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178821) (lf 1153029269363392572) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 117654187327516) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784583) (lf 1022395190134030348) (lf 52232238784583) (lf 52232238784583)) (node (lf 679987) (lf 990882087907393556) (lf 679987) (lf 679987))) (node (node (lf 401425) (lf 98966650806324) (lf 401425) (lf 401425)) (node (lf 9002857885867424759956) (lf 117658348109910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070428668052) (lf 828747000475746330) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 14020088513050675347516) (lf 7674674281662374150170) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738707979) (lf 112159112298572) (lf 50031738707979) (lf 50031738707979)) (node (lf 516155) (lf 963869282746941492) (lf 516155) (lf 516155)) (node (lf 1892579) (lf 1022431477373730878) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 7674701315354766327856) (lf 3227927) (lf 3227927))) (node (node (lf 8486285992611741450374) (lf 10603937820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 963883575995449422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 7010555458514021908492) (lf 811051) (lf 811051)) (node (lf 3457359) (lf 972881979425620030) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 140750776680518) (lf 548875)) (node (lf 12416524453) (lf 1144009971319816220) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1144031961552732246) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 1153040261258608652) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 8926461959) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715618958) (lf 1035953265466703900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 1022401787338113038) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 1153029266679037972) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 139648581017726) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 1035953269224816740) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068102) (lf 124809335046180) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304358887615) (lf 140752253567002) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014032031895) (lf 117656670634070) (lf 105014032031895) (lf 105014032031895)) (node (lf 516157) (lf 1144013269855305780) (lf 516157) (lf 516157)) (node (lf 135805726957799) (lf 140752723771472) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359023) (lf 1153049059767681072) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597603) (lf 3539303) (lf 17181671518) (lf 1597603)) (node (lf 12550758563) (lf 102260621656092) (lf 12550758563) (lf 12550758563)) (node (lf 927853687049044106) (lf 1035953265466703962) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735143) (lf 8560081961807954444302) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 113258757996572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 417811) (lf 918829992099020846) (lf 417811) (lf 417811)) (node (lf 941365585509941392) (lf 1022413882368851988) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 7305658333195195957270) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 918833288956182580) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559987) (lf 927837186790375470) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909905947) (lf 1022431476434206768) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 1153049058962374692) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 9060679776) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1135009369000984634) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 140753059471464) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391803) (lf 8560226100085774745656) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3473779) (lf 1171591) (lf 1171591)) (node (lf 15906152589) (lf 1135019264605519900) (lf 15906152589) (lf 15906152589)) (node (lf 130306155323533) (lf 8053981280) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 8559964871516177481748) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600770206283894702214) (lf 9060614172) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447603) (lf 112160790020172) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832787605) (lf 1022418280549646358) (lf 14832787605) (lf 14832787605)) (node (lf 1024123) (lf 1153040261929697302) (lf 1024123) (lf 1024123))) (node (node (lf 466969) (lf 102263641866298) (lf 466969) (lf 466969)) (node (lf 68723570860085) (lf 9372080992216517935150) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451407) (lf 140749837197368) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 120957419896870) (lf 3162383) (lf 3162383))) (node (node (lf 15369281699) (lf 1135033558861054054) (lf 15369281699) (lf 15369281699)) (node (lf 56630687948871) (lf 963882476886474828) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 1153002877862707212) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342661) (lf 936852082894962748) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384583) (lf 3441021) (lf 1384583) (lf 1384583)) (node (lf 105015240155307) (lf 117655797940252) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465414) (lf 1022407284762116108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007267) (lf 990888684977258516) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 10604290138) (lf 14026940559) (lf 14026940559)) (node (lf 3825623079) (lf 117658348290134) (lf 3825623079) (lf 3825623079)) (node (lf 48934106587159) (lf 1022424877887946778) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304224653501) (lf 7010609509406131847194) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 102815008776331) (lf 1144026464464650316) (lf 102815008776331) (lf 102815008776331)) (node (lf 1040447) (lf 98962489688116) (lf 1040447) (lf 1040447)) (node (lf 57731139018789) (lf 1022425980218163268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 7969876242132420296752) (lf 3162395) (lf 3162395))) (node (node (lf 1384489) (lf 10604118044) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9371909873022863589454) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 6936804511016068513804) (lf 1941731) (lf 1941731)) (node (lf 3260753) (lf 1153049060707205182) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1153040265822011472) (lf 1204357)) (node (lf 15637881001) (lf 963869282075574300) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 117655798022230) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 140746884366348) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 10604306460) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 1144039658134208540) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434513) (lf 1022418280012775438) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549861) (lf 936830092662407188) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 95666437832750) (lf 14161240211) (lf 14161240211)) (node (lf 12416614552) (lf 126454441312358) (lf 12416614552) (lf 12416614552)) (node (lf 1108004270018969750) (lf 1022418281623388198) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153061709118619838) (lf 8560081973902582349860) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 87421510402190) (lf 7516930053) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094107697) (lf 8412634134196832010298) (lf 4094107697) (lf 4094107697)) (node (lf 128108608413863) (lf 124809066037336) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260721) (lf 8560136028093227171896) (lf 3260721) (lf 3260721)))) (node (node (node (lf 172037) (lf 3391851) (lf 172037) (lf 172037)) (node (lf 11879669901) (lf 102262098051100) (lf 11879669901) (lf 11879669901)) (node (lf 44535388872717) (lf 1144039658134208602) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 1153022669206519822) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758505101) (lf 9060433948) (lf 13758505101) (lf 13758505101)) (node (lf 12550824099) (lf 95668115734574) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1130511268542185492) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 1153012774138593302) (lf 974935) (lf 974935))) (node (node (lf 711652314142883974) (lf 1035926879402246196) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399583387) (lf 963865985822670894) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 140749300326448) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3547567) (lf 7010591501604692099110) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 1035953267681312868) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 102262635233338) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500754985) (lf 1152999579327774732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522875) (lf 1153040264211398712) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139271) (lf 3375481) (lf 139271) (lf 139271)) (node (lf 1062946280492531852) (lf 113256140750876) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854109071898132676) (lf 139646433427552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 6936669407425293664276) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 9060679708) (lf 1187857) (lf 1187857)) (node (lf 103915996995733) (lf 963883580558852174) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449541) (lf 1022435872735952918) (lf 16443449541) (lf 16443449541)) (node (lf 2072827) (lf 1153049058022850582) (lf 2072827) (lf 2072827))) (node (node (lf 12416393367) (lf 102263507845178) (lf 12416393367) (lf 12416393367)) (node (lf 8389107741) (lf 9297996781644673400884) (lf 8389107741) (lf 8389107741)) (node (lf 6510338137) (lf 1022425979681292348) (lf 6510338137) (lf 6510338137)) (node (lf 3326223) (lf 7674674293757002055728) (lf 3326223) (lf 3326223))) (node (node (lf 8412526037914533249156) (lf 139646903238776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 1035940071327137868) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893027) (lf 6936669403027247153164) (lf 893027) (lf 893027)) (node (lf 3260743) (lf 1044956072446328892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 131403519221927) (lf 125351037190172) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 1022420478901846028) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023651) (lf 7674674278363839266836) (lf 2023651) (lf 2023651))) (node (node (lf 936845489248256140) (lf 10604306528) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4228177943) (lf 10603987034) (lf 4228177943) (lf 4228177943)) (node (lf 65426915254343) (lf 124809334964250) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345131196) (lf 846761398649716762) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102265185853578) (lf 113258623926350) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705583) (lf 1035926877187604532) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 1022431477910601798) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 990906279042613296) (lf 3244321) (lf 3244321))) (node (node (lf 7046766631) (lf 810743593928343580) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1144027563506221134) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 7010609501709550452748) (lf 1958115) (lf 1958115)) (node (lf 3211609) (lf 8560226106682844512324) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 1153049061109858372) (lf 286725)) (node (lf 7046832169) (lf 95663551791132) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1135020364117311566) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 1153024868095590412) (lf 1859755) (lf 1859755))) (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 105015105904783) (lf 139646433181724) (lf 105015105904783) (lf 105015105904783)) (node (lf 936862535504150670) (lf 124809334849548) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1859795) (lf 7674692292762348781588) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 10604290160) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544167936022) (lf 139648580960346) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 119311441748167) (lf 1022408385884373028) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529118) (lf 1153030366593335322) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4093878299) (lf 113258624122958) (lf 4093878299) (lf 4093878299)) (node (lf 140200551768223) (lf 8486529193584326639668) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074083391570215076) (lf 140752723689542) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 8560262124484747264048) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3424613) (lf 140751447769168) (lf 1335431)) (node (lf 3154468875) (lf 98963563118620) (lf 3154468875) (lf 3154468875)) (node (lf 6107521091) (lf 1144031961552912470) (lf 6107521091) (lf 6107521091)) (node (lf 2072813) (lf 8559982882616152113166) (lf 2072813) (lf 2072813))) (node (node (lf 11476787339) (lf 98959536390151) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 8053981212) (lf 11879702673) (lf 11879702673)) (node (lf 101553310987325458780586000) (lf 124809334865934) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007221) (lf 1044956069761974292) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 1026916381478387758) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638710399003) (lf 1144052854421438588) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769369) (lf 1022435873809694758) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249059068) (lf 936838888755429412) (lf 17249059068) (lf 17249059068))) (node (node (lf 237593) (lf 125353251864672) (lf 237593) (lf 237593)) (node (lf 1597507) (lf 927843784262795322) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 127558584336488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 8560145035292481929272) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (node (lf 11879620749) (lf 963882476215304220) (lf 11879620749) (lf 11879620749)) (node (lf 114912724082829) (lf 125352379449440) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718415) (lf 8560226076996030562318) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105863934074886) (lf 125351036682247) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538930286613) (lf 918836589168787514) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 124804502634516) (lf 1728707) (lf 1728707)) (node (lf 66528306077785) (lf 1153024868766679062) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910037) (lf 1135006071070359604) (lf 1677910037) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 95665028595758) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 1022424879901212728) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260681) (lf 1153024869840420902) (lf 3260681) (lf 3260681))) (node (node (lf 55528894275619) (lf 1135032459349426276) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 1026922977675739194) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 6936642381429482881036) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 1153049060304551992) (lf 3473729) (lf 3473729)))) (node (node (node (lf 335889) (lf 3506553) (lf 335889) (lf 335889)) (node (lf 34637904994347) (lf 1135020364117164060) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898083468) (lf 1144039658134372452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 8559982885914686996500) (lf 974899) (lf 974899))) (node (node (lf 139277) (lf 139646432673799) (lf 139277) (lf 139277)) (node (lf 103915996881045) (lf 113260301844558) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854691524) (lf 140754333909014) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 14020088513050675347516) (lf 8560081968405024210970) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269787) (lf 1144016568994218042) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 927840486801653812) (lf 16980091061) (lf 16980091061)) (node (lf 827491) (lf 138001326522428) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 7674692308155511570480) (lf 3326229) (lf 3326229))) (node (node (lf 88859811084653856798556166) (lf 112160789856284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 1035940071998275660) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 8559982881516640485388) (lf 909387) (lf 909387)) (node (lf 3457357) (lf 990906279982137406) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548871) (lf 3490139) (lf 1153040265150922822) (lf 548871)) (node (lf 12416524455) (lf 95665028186140) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 117654187360342) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 990906276626694156) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1138699) (lf 125353386082309) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 8053850140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071970524325265550) (lf 140754333827084) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 1153024868632461332) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 138549069316101) (lf 10403094675) (lf 10403094675)) (node (lf 466985) (lf 10604183648) (lf 466985) (lf 466985)) (node (lf 135804250415255) (lf 1022421580024102948) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457101795695841518534718) (lf 1153035864151556122) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4093878293) (lf 117656670437462) (lf 4093878293) (lf 4093878293)) (node (lf 139650795946142) (lf 1035926878395613236) (lf 139650795946142) (lf 139650795946142)) (node (lf 108203214782563847118798918) (lf 124808529166416) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211559) (lf 140752253747248) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3424615) (lf 140751984640088) (lf 1597579)) (node (lf 1532075) (lf 918836583665713180) (lf 1532075) (lf 1532075)) (node (lf 13758980235) (lf 8053850202) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 8560036925811680657422) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 112155286536197) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 139646433427484) (lf 3959857203) (lf 3959857203)) (node (lf 114912858316945) (lf 1022401787740766228) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 1153049057888632852) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147957909) (lf 95666438078510) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550600218) (lf 837765196256067630) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 1022418282294476848) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 120957285679140) (lf 3162371) (lf 3162371))) (node (node (lf 794641) (lf 8926396512) (lf 794641) (lf 794641)) (node (lf 13356277955) (lf 963872582355566650) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 127558583386206) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 7969930289725995352120) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 15906250893) (lf 1035940071326973980) (lf 15906250893) (lf 15906250893)) (node (lf 114912724033677) (lf 126451891093600) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 140747018584078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113810124955787) (lf 7516422149) (lf 113810124955787) (lf 113810124955787)) (node (lf 93091568025198314593337364) (lf 1144016570537721914) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836819) (lf 1022401787874983958) (lf 14832836819) (lf 14832836819)) (node (lf 13872496543863466033208) (lf 1153030366324899862) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 204821) (lf 927843786880041018) (lf 204821) (lf 204821)) (node (lf 4094124061) (lf 8486529190285791756334) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701903) (lf 124809335210040) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 8560226090190170095654) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 126451891093509) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 8412643151291691417676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 990873291277369356) (lf 128108541542600) (lf 128108541542600)) (node (lf 3195205) (lf 990900782289698876) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1026938369496236060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 1022398488668962828) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 6789194534027151147028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 663569) (lf 102265185689658) (lf 663569) (lf 663569)) (node (lf 9002839869819446395028) (lf 117658348159062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269451923604) (lf 1022418280818081818) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141304224719069) (lf 990893083426488346) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10404224881745549475850) (lf 1026932874152804428) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4228341807) (lf 963869283820683316) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 124809335259198) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 990896383437815856) (lf 3277079) (lf 3277079))) (node (node (lf 1035920284480454790) (lf 10603986972) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 963883576398102606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 7674638245168773726220) (lf 614443) (lf 614443)) (node (lf 3490127) (lf 1044956072580546622) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 1153049061244076102) (lf 548883)) (node (lf 15637749925) (lf 837768490630152220) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 1026938369496318038) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 120955675066380) (lf 7584194637) (lf 7584194637))) (node (node (lf 5033271307) (lf 10603429893) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 125351842578460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 1022407284896333838) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566565) (lf 8560181044298291658772) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 139648581034110) (lf 12013723795) (lf 12013723795)) (node (lf 8120639541) (lf 125354929750116) (lf 8120639541) (lf 8120639541)) (node (lf 972895731106496662) (lf 124805576376356) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204310388927) (lf 140747823890458) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014032031887) (lf 1135024762768031830) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228325425) (lf 7600977394952135344186) (lf 4228325425) (lf 4228325425)) (node (lf 131407277777095) (lf 140754334384208) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408175) (lf 7010609525898806263864) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 140753059414120) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 102261024309276) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 125351842578522) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1153018271159943182) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797105876965343236) (lf 117653515763717) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 927837191353778222) (lf 12550840499) (lf 12550840499)) (node (lf 114912791199888) (lf 1022418280415428628) (lf 114912791199888) (lf 114912791199888)) (node (lf 1040503) (lf 7674593214670058078230) (lf 1040503) (lf 1040503))) (node (node (lf 118207768879251) (lf 927840488345157684) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559963) (lf 927837187193028654) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002698) (lf 1022435874480783408) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326211) (lf 6789194543922755797030) (lf 3326211) (lf 3326211))) (node (node (lf 2886000675) (lf 138547391594592) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1026922976333529146) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 140754334580840) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 1153035866164822072) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 15906349197) (lf 1144026463994478620) (lf 15906349197) (lf 15906349197)) (node (lf 121509793800333) (lf 138546787516512) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488242360368) (lf 1153003977911222292) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7600842263877932630150) (lf 8053293061) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740197) (lf 1035940075085283404) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836805) (lf 1022420479572934678) (lf 14832836805) (lf 14832836805)) (node (lf 1040507) (lf 120956346155030) (lf 1040507) (lf 1040507))) (node (node (lf 729113) (lf 1026922978548154426) (lf 729113) (lf 729113)) (node (lf 68723570860061) (lf 7527109350565335220276) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 140752723574840) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 140748629196838) (lf 3211535) (lf 3211535))) (node (node (lf 12148088997) (lf 138547391594608) (lf 12148088997) (lf 12148088997)) (node (lf 98530627489893313900199942) (lf 112156629221452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541313192) (lf 1153003977374351372) (lf 128108541313192) (lf 128108541313192)) (node (lf 3162439) (lf 1153035866433257532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646727) (lf 3473789) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 1135024762163740700) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 1022408384273760268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007251) (lf 8560081965106489327636) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 10604306522) (lf 11879456909) (lf 11879456909)) (node (lf 4228325415) (lf 117658348355670) (lf 4228325415) (lf 4228325415)) (node (lf 52232775721031) (lf 1022425977399590938) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304224522429) (lf 7674692296060883664922) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 837756402512576650) (lf 963883578881130574) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341871) (lf 98963563429940) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 124809335308356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 1153029268558086192) (lf 3277083) (lf 3277083))) (node (node (lf 2751782949) (lf 10604183580) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 113256140849230) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 7674674273965792755724) (lf 2056429) (lf 2056429)) (node (lf 3342673) (lf 7674737355146901635140) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 120960238469200) (lf 1335429)) (node (lf 8560118009301034123428) (lf 98962086723612) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 1135024762163822678) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1153049057351761932) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 95666437472284) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 126451354222620) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 1022420479036063758) (lf 62127843418185) (lf 62127843418185)) (node (lf 2072821) (lf 8560226080294565445652) (lf 2072821) (lf 2072821))) (node (node (lf 7748434236364146507923) (lf 95663954444293) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 126454441377894) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108003719927611542) (lf 1022420480646676518) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061709118554302) (lf 1153018272636338212) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 104464276209814) (lf 8926396506) (lf 104464276209814) (lf 104464276209814)) (node (lf 499769) (lf 918836586081779770) (lf 499769) (lf 499769)) (node (lf 135805726941383) (lf 1044959922616074328) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309873) (lf 1153024871048380472) (lf 3309873) (lf 3309873)))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 12684976293) (lf 102262634922012) (lf 12684976293) (lf 12684976293)) (node (lf 12249124497688531386436) (lf 138546787516506) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449731119) (lf 1153024868229808142) (lf 7449731119) (lf 7449731119))) (node (node (lf 918813498284261508) (lf 6442680325) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 927840489888661556) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022425976996937748) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 1153018271696814102) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 98963563118597) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 95663954804782) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 140752723509296) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 7674674288259443916838) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 125353251962980) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1135009369001033786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 5682263784414951669772) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 120958627856440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204807) (lf 3408249) (lf 204807) (lf 204807)) (node (lf 1062952877965000844) (lf 1026933971449659420) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8117504253868195217548) (lf 1144052852273938528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 7010456383720266088468) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 138546786828293) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 113260301598798) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564237461) (lf 124809334931478) (lf 14564237461) (lf 14564237461)) (node (lf 2089211) (lf 8560036932408750424090) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 102263642062906) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810909) (lf 7600977391653600460852) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338129) (lf 1022431477239513148) (lf 6510338129) (lf 6510338129)) (node (lf 3178773) (lf 990893084902883376) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 1144052852743716988) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 112157703012428) (lf 118211393167559) (lf 118211393167559)) (node (lf 1007725) (lf 7674539165976971395084) (lf 1007725) (lf 1007725)) (node (lf 3293511) (lf 140752253845564) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 105015240155279) (lf 126450683035676) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967695) (lf 1022421578413490188) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023635) (lf 990893083023835156) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 125354929586181) (lf 1204243) (lf 1204243)) (node (lf 11437512784544570687526) (lf 125354929586266) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 48934106488855) (lf 124804905287706) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345000124) (lf 8560136011600552755226) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 102264984453258) (lf 1026933971449659397) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341871) (lf 98963563479092) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 1022435875957178438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277089) (lf 936845485825196080) (lf 3277089) (lf 3277089))) (node (node (lf 3288670245) (lf 837765192095219740) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1026933971449806926) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 7674692288364302270476) (lf 2056431) (lf 2056431)) (node (lf 3227993) (lf 1153035866970128452) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 936857580453101638) (lf 548869)) (node (lf 7046897705) (lf 95663954444316) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1144027563506270286) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 990896381021896716) (lf 2056395) (lf 2056395))) (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 131404458746023) (lf 125351037239324) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781587041621250719886) (lf 124803965763596) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859763) (lf 990895282047123476) (lf 1859763) (lf 1859763))) (node (node (lf 3422740499) (lf 10604306544) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 125354929586272) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 1022413883442593828) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902529086) (lf 990906277566218266) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 1135020364721520718) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844126878) (lf 1026919678603984948) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892455) (lf 1022435876628267088) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 1153040263674527792) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3457381) (lf 1153049061915164752) (lf 1597575)) (node (lf 3959775267) (lf 98964099989532) (lf 3959775267) (lf 3959775267)) (node (lf 6107521035) (lf 125351037239386) (lf 6107521035) (lf 6107521035)) (node (lf 1941709) (lf 1153006176531857422) (lf 1941709) (lf 1941709))) (node (node (lf 13624270987) (lf 98965106622492) (lf 13624270987) (lf 13624270987)) (node (lf 97318457376912) (lf 138546787516444) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901350691461298454544) (lf 1044959917650018318) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 140752253517844) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 1035923580733145134) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064422427) (lf 810743596881182766) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691792317210438467608) (lf 124809335062566) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249059068) (lf 8560226089090658467876) (lf 17249059068) (lf 17249059068))) (node (node (lf 237585) (lf 125351037239303) (lf 237585) (lf 237585)) (node (lf 4765294659) (lf 927843785336537146) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 17181671523) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359031) (lf 1153025970560024632) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (node (lf 15906250917) (lf 112156226453532) (lf 15906250917) (lf 15906250917)) (node (lf 112713566560397) (lf 1135032458745249888) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 1153035863346249742) (lf 17114718383) (lf 17114718383))) (node (node (lf 113810124972175) (lf 125353386082332) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638464533) (lf 102265185370170) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 1044959918052671508) (lf 1728659) (lf 1728659)) (node (lf 66527500640313) (lf 7674701301061115166742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 204823) (lf 1144013270325116980) (lf 204823) (lf 204823)) (node (lf 9224227823600260169882) (lf 95665565466670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 1022425979412856888) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 7674701309857208188966) (lf 3293449) (lf 3293449))) (node (node (lf 55528894308389) (lf 1144039658604183652) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369543875) (lf 1135009369001164858) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642281) (lf 7010429357724455305228) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 7674701321951836094524) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598033) (lf 3539321) (lf 598033) (lf 598033)) (node (lf 26941189349391) (lf 1144027563506122780) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1144040757645934694) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1153006176934510612) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 139647037456412) (lf 3288473613) (lf 3288473613)) (node (lf 6936804533563976614036) (lf 1135020366399242318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990910679371776148) (lf 1022407285701640218) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1711436586065756220) (lf 1153018271965249562) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 50031738724379) (lf 927853682350473292) (lf 50031738724379) (lf 50031738724379)) (node (lf 138551150198964) (lf 927840487338524724) (lf 138551150198964) (lf 138551150198964)) (node (lf 843875) (lf 1044959920737026108) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 846773493277622320) (lf 3162391) (lf 3162391))) (node (node (lf 127005338427555) (lf 113260301500444) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 1035940072535146572) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 1153006176397639692) (lf 909355) (lf 909355)) (node (lf 3490125) (lf 936853182406590526) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 120959567380550) (lf 155659)) (node (lf 15637749927) (lf 95665565057052) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1026938369496268886) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 8560226075896518934540) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 126452897726469) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 138546787385372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1022398488803180558) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 7674701299961603538964) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 138549069389948) (lf 12013707411) (lf 12013707411)) (node (lf 466969) (lf 138549069316192) (lf 466969) (lf 466969)) (node (lf 118211661586583) (lf 1022425978070679588) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953199) (lf 120956614590490) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 4093878285) (lf 1026938371710943318) (lf 4093878285) (lf 4093878285)) (node (lf 4228358201) (lf 98964100481076) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798886) (lf 1044959922079203408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 1044931877553291312) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3457383) (lf 1153049062452035672) (lf 1335443)) (node (lf 1400971) (lf 927843783054671900) (lf 1400971) (lf 1400971)) (node (lf 13893198019) (lf 138546787385434) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 1153012773601722382) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 112155286536199) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 1144052852273938460) (lf 483379) (lf 483379)) (node (lf 114912791199944) (lf 1022407285298987028) (lf 114912791199944) (lf 114912791199944)) (node (lf 991351) (lf 1153006177068728342) (lf 991351) (lf 991351))) (node (node (lf 810731505810817156) (lf 1135002772535476270) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 7600977388355065577518) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384921) (lf 1022420481317765168) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 140752253648932) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471120080912) (lf 7516979207) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 13624713411) (lf 102261024571450) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 17181728862) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522871) (lf 990906279579484216) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 12684927117) (lf 112157702848540) (lf 12684927117) (lf 12684927117)) (node (lf 130306960662733) (lf 1135033558256894048) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510992464) (lf 1153049057485979662) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113811198828687) (lf 8926396444) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568007182266614972436) (lf 927853684028194892) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564352197) (lf 1022407285433204758) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543862660726840) (lf 990906277297782806) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3825410069) (lf 963872583899070522) (lf 3825410069) (lf 3825410069)) (node (lf 8389107771) (lf 9298185929530488422446) (lf 8389107771) (lf 8389107771)) (node (lf 52232909938767) (lf 101161714303032) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 1153035864956862502) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927599102173188) (lf 126452763656294) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1630279) (lf 927853681478058060) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 666609716973174796) (lf 128108541542568) (lf 128108541542568)) (node (lf 3227973) (lf 1153030368875036732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 1035945568885194780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784527) (lf 1022399588180606988) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023669) (lf 6936768486617095995412) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 113260301951054) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 1026938373388664918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269854576788) (lf 1022420479841370138) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141304224719037) (lf 8560117997202043240474) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10404368996933625331722) (lf 112159112429644) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8523341883) (lf 963869284357554228) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 8560145030894435418160) (lf 3293463) (lf 3293463))) (node (node (lf 1035923583082487942) (lf 125354929586204) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489772093574) (lf 8412679181188222074958) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 990888684440387596) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211601) (lf 140752253861950) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 990910679236673616) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 918833285130780700) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 1035945568885276758) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 1044956069225103372) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 10604290076) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 125352379449372) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1022408384407977998) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566517) (lf 1153030366190682132) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 810743599364210734) (lf 14161207443) (lf 14161207443)) (node (lf 101716906541208) (lf 1135032461027147876) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270019068054) (lf 1044959919126413348) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118619886) (lf 1153049058291286042) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 105014031999119) (lf 8926265434) (lf 105014031999119) (lf 105014031999119)) (node (lf 516153) (lf 918836584605384762) (lf 516153) (lf 516153)) (node (lf 131407277777063) (lf 124809335472216) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440943) (lf 7674692312553558081592) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3309929) (lf 140753058463838) (lf 1089541)) (node (lf 11879669925) (lf 1026922976333217820) (lf 11879669925) (lf 11879669925)) (node (lf 44535388921925) (lf 125352379449434) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 7674674275065304383502) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474236461060) (lf 117653515763719) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12148170915) (lf 95668115603502) (lf 12148170915) (lf 12148170915)) (node (lf 114912791167120) (lf 1022420479438716948) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798679) (lf 990883187553255446) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171548823) (lf 1026919680013271092) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399648939) (lf 963865984212058158) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696389844703002650) (lf 124809335144496) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3416479) (lf 8560081975002093977638) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 139646903238752) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1035930175722487866) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 6493893502061884063756) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473723) (lf 990910677626060856) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (node (lf 846773498378748044) (lf 963883575726948380) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130305886822541) (lf 139646433362016) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312604388730732592) (lf 6493947549655459119124) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600842271574581174406) (lf 8926461980) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101716973740181) (lf 112160790151244) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443482329) (lf 1022425977131155478) (lf 16443482329) (lf 16443482329)) (node (lf 1007707) (lf 140752253534230) (lf 1007707) (lf 1007707))) (node (node (lf 5973155865) (lf 102263507779642) (lf 5973155865) (lf 5973155865)) (node (lf 4094074909) (lf 837768493180338228) (lf 4094074909) (lf 4094074909)) (node (lf 12913288357932668993614) (lf 140754334187576) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244303) (lf 1153049059096592422) (lf 3244303) (lf 3244303))) (node (node (lf 15369314469) (lf 139646903238768) (lf 15369314469) (lf 15369314469)) (node (lf 98531217785703672605851654) (lf 112157702963276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108407095464) (lf 6493947545257412608012) (lf 128108407095464) (lf 128108407095464)) (node (lf 3211591) (lf 972880879913992252) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187973) (lf 3506557) (lf 1187973) (lf 1187973)) (node (lf 105015240155303) (lf 1144031961552699420) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300559) (lf 1022413881831981068) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007219) (lf 1153018271562596372) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 10604290144) (lf 14026940557) (lf 14026940557)) (node (lf 4228325399) (lf 1135024764445753430) (lf 4228325399) (lf 4228325399)) (node (lf 65427317923927) (lf 1022431474957811738) (lf 65427317923927) (lf 65427317923927)) (node (lf 139104127525053) (lf 7969840201240773361690) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 86871821664394) (lf 963883579015348302) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228341807) (lf 98964100300852) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 140752723673156) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 8560181059691454447664) (lf 3178785) (lf 3178785))) (node (node (lf 3288670247) (lf 138549069316124) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 113257214591054) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 8560117989505461846028) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1044956073788506192) (lf 1597573)) (node (lf 1400875) (lf 98962489376796) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1144031961552781398) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 1153002877996924942) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 95666571690012) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 126451891093532) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192781) (lf 1022425976594284558) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549813) (lf 1153035863748902932) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 95666437881902) (lf 1220629) (lf 1220629)) (node (lf 12416516248) (lf 1144040759793533030) (lf 12416516248) (lf 12416516248)) (node (lf 1777753) (lf 1022424878693253158) (lf 1777753) (lf 1777753)) (node (lf 1148555360443678910) (lf 8560118002699601379364) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 104464276209806) (lf 8926462042) (lf 104464276209806) (lf 104464276209806)) (node (lf 499761) (lf 918836586618650682) (lf 499761) (lf 499761)) (node (lf 131407143297191) (lf 140752723837016) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375413) (lf 7674701319752812838968) (lf 3375413) (lf 3375413)))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 11476967565) (lf 1135009369000722460) (lf 11476967565) (lf 11476967565)) (node (lf 12249124497688531386380) (lf 139646433362010) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718439) (lf 1153025967741452302) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 6442680327) (lf 1171471) (lf 1171471)) (node (lf 837768498751226002) (lf 963869286907691060) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586627) (lf 1022431474555158548) (lf 6107586627) (lf 6107586627)) (node (lf 17114783959) (lf 7674674279463350894614) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 98964972896308) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 95665028546606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 140749300523056) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 990893084231794726) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 125352379449349) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 1144016568389992506) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227529) (lf 6051198665889813790732) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375425) (lf 1044956072177893432) (lf 3375425) (lf 3375425)))) (node (node (node (lf 335879) (lf 3424633) (lf 335879) (lf 335879)) (node (lf 1062952877562298508) (lf 1035941170838618140) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707800064226900869260) (lf 1035953266674679908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 7674539170375017906196) (lf 958515) (lf 958515))) (node (node (lf 139279) (lf 138547525812252) (lf 139279) (lf 139279)) (node (lf 103916265447589) (lf 113260301647950) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449493) (lf 124804636852246) (lf 16443449493) (lf 16443449493)) (node (lf 2056379) (lf 6789194537325686030362) (lf 2056379) (lf 2056379))) (node (node (lf 12416393365) (lf 1135009369605242938) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 918833286473154612) (lf 12685107381) (lf 12685107381)) (node (lf 6510288977) (lf 1022435875286089788) (lf 6510288977) (lf 6510288977)) (node (lf 3195157) (lf 828759094768107568) (lf 3195157) (lf 3195157))) (node (node (lf 3154452519) (lf 95668115193884) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 112158239883340) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 7969687071156861091852) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 140750105591868) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 131404458762415) (lf 7516930076) (lf 131404458762415) (lf 131404458762415)) (node (lf 113813078204559) (lf 1022425976460066828) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023603) (lf 8560117993903508357140) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 125354929856612) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544570687510) (lf 10604118106) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 52232641372183) (lf 137999044821018) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513899808129212) (lf 1153024869035114522) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 837756402512576650) (lf 1026933973664432206) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911243935) (lf 98964100350004) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229092) (lf 124809335324742) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326241) (lf 8560226095687728234544) (lf 3326241) (lf 3326241))) (node (node (lf 3825541157) (lf 918829986595848220) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1035941170838765646) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 7969840193544191967244) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 1153040265016705092) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p36402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c4427866ca2eb06bc8ba876a8ebf21ac3af4c13a2e21d025f9c0ff02652fb65f685430a8a151c5f94bed97da301c2a78c1e97db15442a98bec8aab2fd42aa8c0c97f7304c2a48bfa97d7152c2a68beaa303057409d50af98ba30bc2a88c1c8e9b42bc3a6517f87da12328bec2ff11021eae43087aa90a32184428866c8f4321c43d0517b8eae1ff642c87fca2f31ddc3a9c8690ea545de3fe917590b21dea8b9c82f0f6d45c6435874ca2df1d344358768a2db01343b48132981f151c6074bef8aa2154c5f7516b80da072c8b4c7830e81459e295874580da1d143ff516585c20d9a8b1c7fd10b21fc28b0c05305291e1642c87849393271c4e4808aa2bf03cc045503fa07e0e8a0bdc163011505e60bd802902f1418e31d86b320c5457619690670a7913be0fe81c889cf139c33a84eea2b7021c25b5159857a0aec87a51078dba191c88350678f761f2440747198dba1af431f8718a0a71b641bc9052900f0dbc833832a8e171b5c2a3836f0e151fde43087f6896b12d440351579ffa15cc7945155903e1fb2822c62d0aa21acc822515381f2022a8a8c7c90f75453e3d6882f909220ba85fc6d906f242fa43dc37321c91c1e43d87b10daa1c1c3328328a29b41ac436514b8db20dac85f5149897a150c29a51478dbe1bec33b833ea28b21c440b50c58ace43128a1c6b10c661c128a0c0f101a543ae1e9858c903b207487551018b5e194241dc2170641201e403883b22011dce4348772a27f1d14036513d842a175289dc6df07021c7289cc73d0e0920f631687048bdf20f42f751378d7e1c5a89ac6d30d661c2239bc73710dd430624986528e7b1b5c43d887f0e7a1cdc43688072182177c37451338dbe1c0433b822d0689436636b84210c364362898c2310c1944be0678488a25b0f2c22d50ff8dae207487f90eaa25719dc34484e8a2531b7c11883810c8e0cfc33f871ea1ff2014382873d0cb243fa893c87d100943ae36b85390a6e179487551258daa1c2a40ec6d310f621fc39e873710da201c89247398e722072892c5390a6e177c32e86e2a2473d5417c8ed8a2430dcc7f8511f8a8240ca88ec69d09d1446e26284c70069446636f83830e3d146e85b87928a2b146c33e8514a22f18ec36a86b506fa1c1a88ac431085e00d2889c6d50dc64446865910f8daa1ac43198706a21b08642e945918ace1642885c56b0c820f9c36085aaa21310a486d510787021c62882c20f041215fa881c56b0ade07aa822d0450e09440629a86670bdd20e639e88390bdd1e562f7826d107621c43ca480d8e72203287fc86d0dc543f630d90fb8aa61b5487c86e310da1cf4402887b0f8d43e62a984230c721b5432c865d0e0a43cc29a50f790e2201a87ac42d085600d2879c4b5100d0ed634580ab076a046c01a50f186c6189412c50ef84ee0a9a876d0c9110143ae3318704a1d315b42b780348fcb21243f250e7891e1222872c62d21c71b5435a8706a1c3194486fc86f10e2210a86ed03d1081436e31390a0a1b321fc39b880710f61cf443686e30cba14d286bc62d21ab1b5438350d38ad21a6c30e857ea1a31b541b98706a19f033c118837f052143362b486212141432e85b887a8f2f1e5c864c8611059431e111826c86370c6c2f750c587a61642861c0f5054d418e36b822306f6059c831870ca1831b5c29a865d0dcd42fe157832884cf17842f6865304ce11d285ec223055e0cc2382c6d50e0942ee247864e8fc314d421f880510fa1f8285cc805216f21f443642718daa1c3485b82708f3321243cc50b78f32212444150b583d2190c0f64745907e1d122cbc3ad07d509ee02b859704f607aa178c045041206dc0ed42e785ce19dc17850b380ae082c13b81e8a1631d7c857c86b0ef10446088810f0d1542b615a833ea15719fc3448512a153010c0af808a8b3f15ac2cf860ca14f1a9417550a58416082412c50a38812102c22d50a18dbe08b4306509f8c824276214860ca12308a4848509380ae424a84dc057041a022a84cc10d025d425e1c3864707154256086815f025d424e0f6803307d94246321828ea11f0164207808aa1130104844508d8ad61b7435e868aa1170b7c18b5089821a0b8c0975087817a42163138258a1070cd40ba5081863e021c2ea478390d61e0a83fc20920fd00060088001039141fe02b81b703d941f613b907b80ae082c0f7507980260024000806d07aa1cfc3eac8690fa91bae39e886d0dd541de116825f04b20d1404e80f5017941d636d861d0d361bea839c419011541c62ed86eb20df21b439e87b1109a0ca42f5866c8bb7176c2f0866d0652214443087b4a0db1924246506b90fa1ec282dd05b0ac112d639b887e895f12bc04184b4a0d3124420f843ea0cf1994383506587c200d2831d051065941860d48a9ca0bf1b7c1b186250df541760ce827d033515f62b4857c8f8f1b5431c84230e0a198c29a473b8e761f1a82dd03d102941660ec90578ad20f2c2c250558daa414e35a8708a0a321fc3d9c8710f65413e1568328a09b12442b0504b882a1752824c6d5100a201c39e873710da21fc37185d90e09411e36f822d067d41162f7887f063721c441d43198636021418c50438a421ab4820c693062a1b3281fc7bf207b21f443d503b8d3a1c0281cc73911090fc61d883f08b9f152420f83d308e517362e680890b9d) (ReplayFast.packedGroup 6 0x1a442d886caa407086c2ea520182be04ba8ffc231067d47f62b483cb09d647ee088812ea3f3470c7c85087a10e40da8fbc6a10af947d634d857ca25b187c89651f38146034a8f8c421108d47be3239136a3db191c38e51eb8c361b8a8f4c61f0d420f2c2be45cf8922173a8f3c68f23cb186c8c790b90dc5478e8a6832ca3931fac40551978c8a44da8cac6230a7e1be28c7c4bd2313108429a517f884614d28aec1130275452629086c8a1d708642ea50bd8c8a1c5a3f4c7e90fee140285bc0f101ad12162ff8484a1173d442c5900ca10f3f0c363902ca1070eb41f6508180724652403c6d9100d41de36c915ca08b1b5482242678c7a099a3f0c6d70fc1413e36f9076a0731b4c8384bf3854a472243ec02122fd09c631d82708bbb010484345db8bba176a438c6b721d521ae10b90808f8f154c3e345cf8c6a173a434c5672071218636f919690bf06343d848598db2413a42bc04d17e521562b3918e90a7015c8c448498daa42da423c6d7229113be01e84ee907f0ddc85e48358426422a414c09d21050cb636c832c8aeb15942ba4121807604822c6c5670b19072e01e81ca839b00f40e641c9807a07221dec03f07790eee01f83ba877f00fc1df40b5807202d2058c039016102ce01c80b2816f00e405b4133809a04ca092c03b0249030602580c0818b012c06241e5809e0792093c03b024d0f0601f83c0839f00f40e741238076048a1ebc05107ad0f6602883d887ab01441ea43db80a20f6a384c6d50e11163e2b3858e8fc721c43f1482390e2208a3a3c87d0e8d207e43e88288f4f21f43d34731907e1cc23c3c83f0f0d1d4641f87508fe720fc41a479b907e1e6a3acc83f0eb11f6e41f87f28fb320fc3ed47cf90b21f3a3c7c8590f1d1dae42c876a8ec321643b047c990b21f623d7c7c90f5d1e963e487a48fcf207c3f345ef909217ba41bc849108d2096430885e8f4721843d147d390c220923dec7bd0fa5200e3de88028feb1ef43fa47df8f7a1f7a409c813106d1e76409879c8f23204c3c8478990261e22397c86b0e5d1f3643587cc8e5b21a4396481190d220423c5c8690f1519b642b866c909b2154336474990a619b23a3c84d0cd901b63a4806c8e831d1c036473f8e8201b239ac73f00d9005e39a80168e631cc400b47338e66005a397c72f002d0ca636c832886631b64198432b8db20caa197c6d9065d1b8e36986e28dd31b4c374470d8daa1c3229cc6d70a7114f636b853c8a6b1b5c29a45378dae14da29dc6d70a7515de2b285768af315942bc51c780a6471a8c0c055230145060299140a277191c89d51378dba44da13dc20b04f542d602b90b4a0771b6c81d51058ad244122cbc0590b2d43c611690f0a19f192486750ad8dbe42b284ac043212942660219098a113057c84441e980ae07a20f5c05703d507b602b81ec83e3015c0f843ed80b20fb21f5c05907d50fa602c83e887df01641f743f180b20fc238dc6dd0e351c7636e871c8e2f1b7438b471f8dba1c7a0f7c05703dd0d1e36f83468dfb1b6c37e40bd808202f20e0c56f03810ede2b683b6825f010c09740d580a6035206cc05301b116ae2b585aa827b015409e413f80aa04fa0a0c0550281035e02980d681a3014c06840d380a6034a09dc055027515fe2b4857e8b0715a42c145a98ad616a22d3c56b0b4d16962b585a48b4715ac2d141db808a076a1e6c04707990cfe36f833e86831b7c1a043438dbe0d0a1a2c6df068916062b485808b0b15a42c247018db61c0237fc6db0dfd1bee36d86fa8df31b6c37c51cb80a6472a5d9c6d31765440e02b9102a3c317547c9472d8e5a005a8efc0a523bb029c30651db89aa3e328eccf570c9a3d3a8ebc5b506223f128eacf931f0e1b1c7b151d38c0a08d4119868b099713242658034a3a33f542af8fd8a39f181430180ad21d147367ce83a11ed13f36018802908653d0e7e6858b1e8540e6319858e8fdb1b5431c84750e1a40e43f651cb81e611dc8e351c9845203cc07b828f20fe096a8e3c0a701a52ece36b86d917652c0e58785471605471602c8514a3870e847e151c1a37646fe1d091bd9dce060c6f851bb9d020604778517f805a10c48bf4e91898613aa5fcc54d0a8e2fe2703ce0703163a426f0c181031637828dcc163062d46de751818b1c2946d6010802302ed468658781a913ed1eee3dd87c923411bae36986eaa3670f4c80751b18ace18dc35c91b2a28b088c1bd91b090df451443751b383c6163a8d8c63b0e0f1b4c38351af8d2a185c372c6d30dc946b67918e8d058e3e72888c373222146ae111914a8dcf1b4c373504f8446413a8d4c2390c1942de25e85510a6d1c1e37290b70e0d1fae42487ea9bb7154438247b18302062c6ed46eb8dd61ec28d3c8790e760e8a888c6d322221b92282c5050d15469615682caa3470afc34551a1910e443a8cfd14f233b0aac18482fca3371e643db479390fa1e4a8ccc1f51a55304e609806ca32f09d413e8346a32b01b460980b69e433c842b98fa8a32741ac3df51918086011c275851f0ac12016402887d102a1582416c82d10c21fa2413c849104d030e02580c2a31f18cc2c6474390b21d0c036477f8fea06bc3de877ea2d301b48b481c8a31b209443088729ae30e5c6b8518b82b6022a8c4c27703d5461e28581a0a30b1fe43b3c8690ecd460e417880a909f)) (q (ReplayFast.packedGroup 6 0xe1438e4b398be217fc23048358c4e4a9a3decb3923ae2cea3b2c7bd0ec9077e0ef829f053a0a6c8f7924b106a4d940d581a926c6083410d821323b24db49b8d02526df193481b536d809e15748138f290366282c8b5c03d0b6e16bc8b55365906a077c14d91ef232e06a49b1936d26ca40929b6c55d0ab6406c9b5c163063d4da618f9362a6cf1d9c42b5365893228029b1c3a11f6a15748e14835a32e20d48f0c089010212da41ac1df07420e7c0d481ab232e12bc14f829d05360a5c89b86010be247bc41a84b70816105c28a92fb238624a62ad8fba906b492c03f80f7125247840478df91c0a20d412d492981ee03cc04184351b7602dc725874f08961f3c72085d51c9e1004840800d12524d862d783bca3c303dc0418435009603043ab875522e202dc70c844b1c1200fc3a184010baa38720efd1ef232e492c8f084af26ae10d47c8855b1f0e105c25b808101b603cc07b8e351be206a404780b30e961d4c06180c108e23de41f5803303d6077a8f0d1ef232e492c8f0535f822646020e4c30903914d7626c8e76a1c3184c87051e1a3c24cb67c8855d1f0147860d681a903564cb4153808903e6085c10c821104164d642ae8fb5204e3ca47a7839d007a013c7ea824923c2384406a802d011a0fac058900b0e9e4d6e1fd8742a6b306b40d481ab204a3f0c7aa849f09460e7402790811fbe092470d532d81ea03c48f090251c36393424c849f011e4cb406151e189e215742ad8e111c8e408480d808f01621d3c3a5876b0ea6030c238900b0a163b4442b84d91d3d077e14d84af086a4d5c79c804f03be156c7c38417096e020406d80f301ee38d46f881ab0352023c01c80b31f1a1d3c22587431eea10048f0535781f212dc9aac089054d4d4e309869706b21b929a8c5f70c1609629a7c6250d3e1c029a6c44508a618320a4c1ff007a01340a4913ea697086c95d5349899e136c3455347823202749a2c33902f94d0e4178748a6831e2c0f2533f82321a2a99ec0ff02454cee0dd81daa6730b740975337841207a299ac57b0bad4cce090800f01614cc6285813ea65f166c2ea532da64a02d2995c09d01794ca63c58780a64f023c06180b3264b45c43aa532382424b94099532180fe14c298fc09b01de034a98ec6610cd24be686a9051a0a20ca2832c4cb25f2144c09c9064a63708440ed50e1a1c21b8a971d11525c54c66155830905954c5e0a39307020a1d5c3b58132997700ec01f8cbaa62b0e24067838aa49320943654fd78aa24922280c6ad0a42150c2804fd19fae15747e853138d4a446c27553118a961544613530f8e8e216a986c6bb26170abc81c46658cca0ca2984c15f05c20c82983c09701853dce20183fd1ee54c1601d803f007a39a2981c4031b1d4c060af82eea5ff09f41c647418f121d0297ec08701120c7a97bc08125ed4bee0ad831ea5f3132c28b52f780fe0c7a97ac22304dd4bce043831ea107102484152f1904a2202611c1b30391303e6118c0f18294bb611692ed20bd4bbe1168342a5db19dc1a252eba1961ba2974c297051d4b9e86586e6a5cb1d7c3b452e38c821832970c09d02ed4b7e3d182cca5bb080489f52db8d1e1b9a96cc7510ec54b5e156834b06554b5603f82a6a59f44fc96752d38c762d12968c6a90e114b3e3ff8528a3a7474c19f52cd8c361ba2965c11302794b2633185e50a694b1e15582fea58b2e9c2488b9ca587189437d52c18d4a1a2a95fc1c30aed4af632086c107ce168a95dc41b0bad4ae61558850a56f17b419852b58c2e2f0a959c35310b14ac631d9124a55f1a7c37d52ad8d562142955c5e10dc94aa61148290a54f08a430652a58c8e0e0438f52a383b20bba950cb6109222d9294fc2b523a642b294ec211054d4a6e18886cca5330ce434552978dc6432c38452718e361c7433f9270a49b10a4320924ca52b17a429a52938d1e1b8a911c69724454a460ac813aa51f07642bf528da1da46c2945c6b903c646c48a7d14f05f94a262b386b910a14a1e11a8342a50b16b42d250598d424162941c1d90b094a061ae927f8d2e1b9a93ec8250d9949ee3a3886ca4f31d0c3ab52778d1e47aa93ac60b04b92f1e157832a972305740a04b5996b22e441a88bc696b30d741aa8b58a4e708340f752718c020cfa937c08307990ed63898711076a4282936c4c309d149ae85c8538a4d30d6c374526780fe12e2932c2b505d5498e19a817884a3094430650e7817e439a930c1d924bf18842c2525d8c92183292dc8250f69496615a868aa4af20344428708a4931aa4924525590fe1cdc37152538c2e1a5437140d9814a0362928c22d2159493e1198235223549361f38482a4971af431f8716a4931a3c923d0490a6a177c2f286e321961c12922c7c90fe1490e81e85350bca1c12920c02b057d48fe2d683cf0b4548f64068536a477432c3725239875a0fa291bc6e5246b453419552338dc621b48938534a46318fc35e840d0836168a917c63f0d7a16ac2d1820f0bad48b626184e4a457083c0f4522985ae04ba913d0f70a6948961e78482a4470d74372522187761ef4036521f8c3a1a6c37c521d90e21b2490dc81f10b548661188294a42f0c1c174484d901a21328fac61d23e9485605180d0a4271cdc42e521184260c7a907c113241b056c09d520b82c614c2904c21b0ba1481e16f8318a40b) (q (ReplayFast.packedGroup 6 0x28229d3c68f141d4e963488693141207644fd53a38a6a203444283730e114e7e431939f14064e86356852125354e7e35f83110d5e1b2c2d685bd0b6a2824505857f0c7e169488281b703d14e7631686a90e0a4e6e2a38a04896b0c9c36c8349069e0d2c50889fb0d3a4d3c3128a07140a108425a8a13141a283c24f870b1016218c8f88a0309861afc9cd8a0903b24a0c2bf84d509c2145c173815b04360c7a9cdc6bf069215942de86912736211442187d30fc60c6c2bb843f0c5218bc31581c3015e1c7c5008a0b04be09841f3822b216616aa9cdc6910b7a195c1cd93858d5e1b2a385c8270fca20dc21e843f077202bc9418a090b7a1a4432b93850aed12d621084b50c5a283225ac5470db212d438550598c4e416290bc8831102209c41285770d96070c90b53998cfe0ba29cbd37d11054e5617284e6a727184c934539183b2188412c52938c2649a494948239046210a924d24911014a4e3099293141d4e3e2de857727121b2a9c6c4c30a614e2e2de8574a713208c42e52bf904e4afa9c3c4e105cd4e160e19383852e09829c0c26104ba07441178034a6ff0d54374537d906e19429bdc69706a61b9286ed0dd0e094dd61e584eca6e30d3c37453698c424a3a94fc6df253d4d9686e864ea0c34184625536390661ebc1825359895e12e4079848ca68304fc96ac117022a1a2a939c09b01de02f498f80d1241710a43248834a3b31f7c3ad516b82ba142c09e512381fe0492232c5f10bfe117a22ec4650bee1172845c459089218323bfc0ed0efe129283ec2bb04660d1283dc58b03c940be310857e9fff03b43bd81ae9eab056c106831c9ea3039401c804d01fe1cfc798c75f15b53cae2fc860b08c1384e017802b02f92b6e0c58122925304040c08122838f1f343af806b00d2048c0938015038e0efa3dec6a30b09122e3ef8770890b121424541c98c7e1c7a0d8c79d054106ae0e481ab010e02240d88f91063e470a0efc55f205906c60d58089010e020c0e481df054e191c59d831f0e3a05047e18277224506ae0e481df249606ac812855f205a110c298903726e2021403f81631f220a9c7e18647040e1c7413b9358835707240d681a9035636bc0ef924b0dba06c47c8937901f243ac21a84b7206e1914214871d20fa3d543de8085042214c4798902d080e07ec0278daf09de098c840907b1c351ef641a82a689df013c01e81b322d607943c587810e6a16fc0e541b1839206b40d581df24960a6c14e91c3073e480c7ef903706320b0416f8f31007a1ef47aa820d212607b480981b100a20fec3a084ee8f7b013c0d984ef22d64d043c04443a5aa17520e4c1df0392110c2ae855b12520e840d481ab053e0a7414d924b0dba2b6c25b84b90f7a191485e84290cf620d2494d3632416406a3decadb09721ef40428531125249cc9018e128f7b07bc2ea8e130a62058c3de85431409384e21a902f1ea240ac02784510896384c7ff8ed38802420256dc08100fe14c418f892888870724043808926d2022404381c9082e0c7c1d089288393077c92584430a9212640e4808701123b4c59d8af5063e2bc418885b51f6a10647e241c98886119c0ef924b07de072425b80f901e63de42388e348393110c24c846703be3e0480581a9035a156c2388e4701e24d9406a82a726ea02340f982110416085c70880b11e523d3c7da81c90e9d110e0ef8443086a127c56d8ed31e563e042ad901b0f0a14c2795d3791e553b4e0418089054e3e042ad84171f0d2b6e221849f03be2cec9bd808702822b6c20b841908163b4c806c55b1f0d3b4e323871d1676492c13b855b205e3b4c806908b23b12b6e2ad8adb20354dee1318443093e10d40ef8f2b26ca4de472381ab035206b42ad80c5203640843ab853109b21d840ae8e9f024603fc768537981f212e2795cf810ab612e49908f868887077c36e84430aba156c9ba86470e2e1c7433d937b26fa14c403f816326f201fc13982491e563ed41ce8fd4a6fb3e1c80d80f504e63caa9bdc6470e2e19ec38e8b3b24961b7456d8f87203609dc139934d0832102c56a908b205d2b6e59d80870282191c20b840d1f02402c768936509fe122c56d5375a6ea4dec0418089082e0a9c7c0537b8a62021403f82a726f33e347c0937788a212e29bacf872036367c83d537381ee12da9b6c08925ab021429851d989fe2bc283dc0f50dba0a9c9ab823b01121914795d34d0971110e0d6844323b11e1604292d488871e140ef81a90aba156c221839d1e564db49938e1120f6384a9b6ce471c9241ee20b920a9e5738ec9938df888871b7479593271952391c7248e4b088638f2795c6dd191638447098e191c0a110e07c8417097212dc221844f0c8a46a23c2c6dd01e24d9415382170f0a37e4645839d0aba3814708824b04724d5c23b86450c191e160d48f2a83931e140d981c89e5703c49b282a70112077c92581ab0aba156c795907aa6cb191c13e871ca0f743ac25b83ef2036409c805853100a20fec0b18fb5040e4202795c03901e2492c322871d04fa41ec1538089010a07cc10c8211016e14c4795874f1ea240bc0d98785009e072c2df8742a3b3077c6f881ab035215742ad8f811f0e3e3420b93271c6a03cc25b84b908f6112c2988f791eea13640ae83a707ea39dc75e83bb01fe1d9409151d78cde19f42744b3b8c8e) (ReplayFast.packedGroup 6 0x38bc0288e43195632a471f81ed005e06f4998850f212604fa998c0511c86013c7178e3f03da00bc8598e4920fe38a402e86a11eaa38ec2718e4f081e174a271c6a127fa1b1c720894309c60b1c70f50b382ba4cc271fc04f1c5e41fc71480511c8602240428e3f1c92142c1f68031027d38fe0278e2f041a38ec1078e4f010a01743638943058e387c1efc10b025d01766548cab00a2390c352805d1c7e143a02ec04f1c5e0144721805d07be056c0ae90931c7639242cd86c71c9d0176160800b00ba0f7c09693f11c3e1fec3af812487bf0f7c352804f1c5e01447218cab195242ca9f8c05d00c2057472493f10a554ffe0288e4300ba0184278850b0a5239221efc3df00a2390c2068409010e1a9427584c31127131c09f43df810e1a940288e43195632a408583df1c760b5c44943df80a2390c2068089010e020c35283dea7fb1b1c2b989c2a7f70b1c2b98938a16704fc01892d50b420fb21efc04f1c5e01447218cab19520f7c0f6802f037a224e287813e87bf39240278e2f00a2390c02a8cab1952166c2d08e4f25aa1b1c09f889307be022a287c50f0a221a2a71fc04f1c5e4fec0de8e3f25f638ea71fc3a1072e38d48598e3ea7f7082c10693f99c6a0e8471d53f78ef21d7c0905093810e021484953f5841a07b29f9c10b02b204fa9f8c55b1c994fbe0ac815b1c3e0b1c71d51958d3a46529f6c20b043216a2280c4bd0a014fae15d8233067d48ae2d5922b0b454fa62c282150af92cbe24f8499165d4f9e0b09098a7171a449c553e581ea03e422f53e380aa014c0d153e1897a14f293ec37320aa0c4493e88808ddb1bb450653d98ad61b0496053d586c24aba960c4c325814a0e91d8704a48f12f45095233897a4876359924690e3159c43846ed8dda283a509c6e3217245fa4efc64522311bb6503928314261bb4501852113be1ab425a86450c7e280490e8a0a8ddb130c37649df8dda19f494189df14251bb625a8a0527aa280c25e86ed1422184c9ec9232a7bf1cdc9a953d9940a4a0c509841d0842108c4ff8a010c8a4f6433d90daa7bb1ab429093db8dc6484c36453d9a506284c5028423140219144ef5233940e150c91946ed8dda28149ea8a03140e150c25e84b5141e1ab4290836320ea28242de86c910ba43dc8c489ff0c4614fc37f46ed86c6283c31286eca7af163436483cf0a3e144a9eaca0f2506284c35f93d50e3e1c6c2f8872b06c61bb29eaca0f27aa282c2da862b2506284c35f86af096a0da41c183110d96218c42d882f0f4e16341e785130a3a08b4098918105fe0af408982ab068a0d7c4fd53d5a506284c35f863f13bf44644ef53d387ce4af49e4851d0b56460410793d1805e07a2277c20109dd487631785670b6a48729e6c81f10d94f2e43a88370c9d4a0e9418a06a7930f9c3608512a78b0dcc8874ddb8d66376a9d8c62104b94e6e20f8472a52716f436452838d6a283c316939b0e0a21fc39b929314221c0c394836320ea28242de86250c5a281c941869d278e1bec4ff93c527614f1e29f903aa78b183c376509f8ad6427a9cfd03d22854e768a8888721a9415e3509056a51f4e242bb5283940e210481e939ca34b4e2436446ed896a1ca481d86ed234a27ec94792830386076450486110aee209c9cf5283a076281c9e49282a76b1b2490d858ca70719142415283a506282430891a513f64a3c81d86db113a227c9cf88370c9e195c2f286290c5618bc14b9383141628049a8825904c227fc2b586bd045608bc22893c3006a0f8c2415283a34a27ec947903b25064f149cf93b5106e176430a865513fe0a5c22a8260a78b15fc94184150ad2281c36d889d113e126424f8a0113fe191421483c508aa1834130822b045e43ac01a86bd27870ae408882eea76b46944fd928f20764f149cf528f8b5a16f494751a5a076281c9e18a09234a16b42be83b90a7e27fc24f8615276a1f949cf51a5a0764e7c8d28615278d46969e18a09207612d43f288372796070c9e6864f0cae179c2f286290c560a5c50586bd0a7e27fc21f80af04ba08b44fe82ad069646943cf906b06524f3e1b4871ea79b4f2450353cb940e16149e293c9893e4f1e29f89fea78b0ee441b87e50c9e195c2f28297087a098422a89fea78740ec50384b50b7a184429f89ff093e4e7c41388370aee193c0e185e527054e7e50384b5273d4e0e3f28837087e195c0579382a78343542f38328a77f1b2c9dec8251089469618a91a4a7770c44365528fa51e28229dcd2f121a94ede18a82ad109e217436553af85561d1a25aca07096a4eba9d4d17f274f203443b86e8a74b42e429b44b5896a18745048691141d12d625a8a0ea32706ac50644b58d1a1a4c4fd84b506ca1c02385d193074512d634989fb06ca14fc4ff8a0508421a4450485690d2627ec9d28a130dba197c32e868d113a227c5068615093e4ea42a285431402277c50186450d7e130c38f868b22320da415b82b913fa4454306821f274e14ec25a83290e161eda9d3c615274d4ea624f861508421a4c4fd865d0d1a46249d3c70b10154e9650693a71422283c9cd8691141218749d486590d1a18b430a849f107a220c41b864f0b5a4e942bf53b5887a108450253b38c5a18549d8c49f0c9d4ebe9d38a10a7534ea44ff53ad8b5a4eae14b8650a7531a349d38a110c46283c34893a520ae)))) (q (q (ReplayFast.packedGroup 6 0x14fc38054498a7e0f32979c2eb03b52e3e1c2871e971b2e3c5c64cb7a5e632dc1618caea5e70b141638d0a8ea31d442b5856904364bcc2e9544788a202f2980c31926020c7a3a0c20103f634120e7c741039d45a60d99168a88b51140c681851959511665b818119dd510e29f932aa8774bc4887542981ca03b46405333a8522a324d3c75f26651d4631286730ac61c04302875104b2097c10b89a71813057c18f49a78d0e15a42b6867305de50341908163134e11541e649a78d0a19cc2754751934e189433985630e021a141098b7b05c61d446049439a7563d5420b84eaa86f00ec01f8cb8981317ec301860504ba03e465982a727f6359c1c98d6f04fa0c7c246915a8ea32dec17182c10426158c6048245286e03b465993fb198e359c644814d072635bc97d8ce101fe04843b187510162023c653943581e209f41534cb3996631ec0c58cb699670634a1d4c0996f60b8c10989a70ac615ac2b781ed0bf6180c2418cb3286e50d4604818d27f650e2604c56b1ace34bc6b18d5b0c9a3022a1ec02100de02f27a8d3fb1a0132ce2fd8603090632cc66249a78c4a19cc2b187010c0a3d444d3943d04b251061718b7aa87b18942b186730e023d444d3815f042e0c7aa0bcd8f0abe36727a8c0590c0a15ac2b6840b07da3d5412f825d008a084c07c8f51282e022aa1acd1d1a5650d46585433813603524d3c56b0ada269c97e83ea934f18942b186050ad615bc4d390a5a14a07b24d3c4670ac650cca1e89a6a877063c63649a7852e0c1c2b4856b134e50dca1d8cc71ace06345468a89150e2a2c355862b240a1844a1fd3bd0ca150ee343867327f650fc65b818f287631b2a1fc40501da00ec0a6818b031a060463d8d1d19de03d40fd932b0e8610d43f884a4a87b50dc2ae8dad198a50d46b1543b848a0bbc18c54338c4a19cc2b187010c0a50cc12e4d199a3234e40fb8d2a9a3308140fd8d18a87334e41cf8d66934f013c4d38d2aa86f35746c78cbf286b06349fd54338bf6180c24480ef013614fc05e4d9b9b36361c2ad8d8c9b37157c2ae8d9aa86333042af8cbea85f1db40994cb38ad6331c65f8cb31962193465e8c0988d6162c604542d830233daa15d3fb1b6509a61348ca6a81b021ca0654279b1250663268d36a7f715a42b593faa823051c0a68cdb07be3302a06c0890641461609991850a4d4fee9fd94111c5f16d42de8a92971f16bc5c74d558ffe14aa5d4c18317510f7e0ac83de9753039404880b10e9b1d340d7456386ca0c642b14b7b8ad215bc71745638ac65034a0c942917520d942b594270dea355426c942b16f60c5463c818b196950ae2b49422a85315a42b58a890b622a1aa13c9ab28255066a04941897530d94124831917515096a118c410b7a312aa11c5b10b6a310a3cfd06b0f3d2ea65d486f5135d508622d80290179507e0a38132a83b01440268cd6a83702f4014812ea833369437a8db2a82f056ca0ac67b0d0a145aa09cd970d8e35326aacd9f0d8e3552a06c563282615ac2b485cd281a36caa09c5630dea50246d2940da81a06a4a08c5690ad6503e54e85b1152950362b4856b0b6a16f40d48a92a81706a44f954098ad215ac2e654079b12157c6cb5403842a096a9f7c543241312f429b510d8ad215ac904910d1751467e35c83712362078c8cf48a39146229c045489f913a227c0454563a7de1bd42b19402a80b112c20883cca80715a42b585cd27f636ca2b1c1a90ac5500625e9288a7ff0c245bb474980861d226bacd751a2615cc6d253ef8ac64fbc0d493fb8ad215ac9f8ca97154a16bc54f53ef8ad615a42e68da4a79f15a42b58a25144616bc51053ab882203dc22684b8a6ef32140c58cc2a6d335441d08d389a8b34242b98d44935f35341d08d36935732140c5818319864f9c67d49a78ad215ac4d389ab0b5e26ba7aac0f726ed3d460b1808b042e084c12d4e4981ee12c271fc78b0e6938be10981da9c5305340fd8f5099531a642b982ca8aab1c0c5f68554975335541d08d3c900f0654246431784360c5a3a4c10d013a43a22b1cc53185a15ac2b485cd189a31142d7836317762a341b28b7f0692059c68081790ac6306c2b58c4d0ad231142d785cd1a0218ac33d86850e9243241b58d6f032614741e786b90b191d262b58c4d0c5619ec2fd87b51102201c5d44563855a1b642b48c450d3215ac626867b0bf6158c25e86b70e9221442a887b51753316c9e792d68e9315ac62686b7097a16bc31586110dae15944288749108a209c2bb81c3151a32a41b18bbb02ce2ea2654c6050c4a4eac12c4ba9901214da4a1c0f9096d1fce34d87008e8b18b435490d48b431a8c9b444e38aa2151c5d540619752152c5d7405d809a0174711405f8e8a149a02ecca91956013c71780511c8638fc2d084e325aa01748598e4880bb250c2b8805d009e38bc7aa8e3b195232ac0288e431c7e168427192d50b36393c2c3806100be1b1c2e487f30ffe4ffc9f8813e928701740278e2f1eaa38ec6548cab00a2390c71f85a109c64b542cd8e4f05e238a49fd8e490d8e250c9f782c7025e387a9fec1bd057d4fee0278e2f195232ac0288e431c7e168427192d52165138e0288e43009e38bc71f859b1c9e168402e8cab195219dc3508f5505e238ec71484e31c924d2426f8e4127f6387a998c2f1212718842be4e3f809e) (ReplayFast.packedGroup 6 0x3c406a80a523b953c610b8785063d53be2bd81daa9db055c3a143bb82ae1b1c295400d807e1f3c3a1800d077548560789214a9d71804305848ca9d34de482b85d6a9cf03dc228932aa9cb48bc2e64d2f843234baa71c0ab01521832a70c0ab086552be07b94aea20b44140f654df856e00d2a6ec2190bad536e07c84b2a66f06dc99b54d981e612c23cfc2ad28861e7c16652598dbe4962a6bc359062a46bc9099204a9ab0adc15c9114a9a7107c21e527b85361942911d223055649eaa68c40b07d5533e36e86470e2e19ec306532181be1d5c1ba80c48527020c990428b8526180414554cd8c6209ba3f9c61d0fe5532e4439124a99321fc3d98bc6a98f189c22d52838d1e4a0aa62c0b9298708bc056533d828a4cf2a54d3d9025d1fbea3c846b0fdd529e3a194a8a67f094ca53411b82364cfaa5fc08f297d53062e690578c3e415aa5fc0dd016552661d39498a97b100489f534da69a02f2a5dc03f07fa44fa00dc0230036058420b808aa973103404554b7812e518aa5ac183007203b40a3804d0e7e45c4a28474d8e9a02caa59c779035d52c607b8029295f113405e53678a4e4d9c3fc54ada27e1df40d7544781ee511aa55c181035d52a63ab80c284c3058c18b425784ae17e413054a7847e1832989c0290046006c0179312a94b122c1ec54a385820c62a26d44d077d4fde9fb81aea943103c1f6549fa126076aa4ec4550179526e04880b2a8ff1afca2447ef8fe21fbc3e4917128fe52661fb83d4a2eb051c8ba8132a92f086c04554958bee1232a49c08f29230374061548f822604faa45c09b291552361fe843b0316291c3bf854f1489522e07780bca913042c0cb813ca90f4c7c1bf9432a90b042c8594915821604fa489c9151226022aa41c6450e39520620b8530a8ff004c05945dd813a17729adc05126b551f600d8023011551ee0dd82be80330064010808aa8f30fdc23584a4934f45c44d35477875e0f32a3ac84f10561642a39c051074e488216ac2d503b551c61d6908307d251be32085a4a4030b849004929829a24a2a36c11b02f951ae1709094813f027c050860ca8d315ec1e6546788de030aa32c26b0181518e23680c28ac700ec2b15461874e162c1eb545f832a4852a2ec69d0df94b2e0ae92caa8b7130c28e545988ee11f43065457882e12e2a2ac3f5074e0f54a29c3bb289b1f343eb54498c8a1c7a161c4850852120c59c86490585510e1a5836d10b150de1c281e8a79f1a3c372534f8d6a0dcc184903f21a94cd61b2934e900f1914403871ca65f11fc240860c84eb09d4140860ca62f13f4099515b80fe456a979c085010e4cba8ccc415266945de0d791770a4d42c601e814b009a101c96e5073805a03526dec1f5036607326afc21b042615fa6acc7d9227e001c1ea40a5814a09d406a4d45835e42c40914d2f81f241ca685c0970181217e42f8dbd030a371267bc69f0d36076a49cc939031e06146384cf384b2097c07a80bc99df13f46704cd5814643a265bc0df262d32ce67c855f19ed2b361b58acc994332dc6848d43059232d25c4c0df19412e162b4856b170a2e242da8b868e831d048cc8d16993b0b24611475182aa05346604563a27e1d8c09141cf8ac61d440e7944c986f03bc161c09b01a1073e64e86870c0a158c16183450ada15a431286730e02073ca2494090ea20914659944528b633cc26c8d6719de342c6ac8d5f0ae61b1c5e28167186d32ce34385630ea219cc64e82450c0a0b0c1a2856d0ad2189438081cf28925024a2a86870ce60ba42b48d431aa235149e7834b146d327616194090ea2189433985630e02181412e945919e624e6677818318f50b0e2b186050c4a0b0c49c825f0422097249cc6250ac60b0c040867328861c02161c6250ce6158c38082c300de510c0378023004218942b186050d0e09748da817d067e0dfc15342c38ad2189433985630e0250243a88605195e1a1c2b792f3193a03d412f81db05d613641618cb3073a359c6af84071271327631285630ce61c040e78605195e022ca218c9c99734d9c39a4c9d828618942b187510ada15a43398701039e5124a048605195e1a1c2b5856f04be076c175810d02b20584874808d01460b0c659839d1ace356463d8d5f193a33542038207007e039402587350ea6030413182f903d63472659cd43031e31e2657c0450082097a0e7d4090ea2189433985630e0201d403e808301120fcc69781cf0587514ca2b41cfa5e60b0c6b38d43040e054c49c8245013a4cac3a48d0b21d211542289437196e044c6ac8d5d19aa15cc076804d039d24e60a98207196631ec086803901ca43a426c80a31abe3274363804b00da200c0d4852a85874bcc0c7818d05860e7463c42c38d0e15a4339824526561d241748caf08aa1144a1b8cc7196a32fc65c81ff058615cc0a980ed1272073a979c6050d0e15a42b7867304ba09643a492f29a5f1d442b1945928b634bc2b19459288a021c04194090ea2189433987010d0e33cc677818318f60914174812f00524f1c05e4cf3a8b6511434385690ce6063c0c28c711a02091427082e919ce33cc26c82c30ae633e43638b88a8b7350c0c28ceca8b350243a8945528af4fec6a854558ac65024a29d3fb073a359aa28c0e5289f0244058544d9a5e350c1cf8d2c9a5f0e741d08d2ea63715a42b7931aa897)) (q (ReplayFast.packedGroup 6 0x117ab04c6dd0c8e4a9c1b1915923fd581e1c29448a4b7496cad456058e221c4cb01d4e32b355806ab0922aa4a30e0c92855ff86c61fcaafec363208d57ee99a872aa4b7496c94d55f9a5364ebc42d51ff870247fa9d7c6af275d57de36c82af0d5e4c3c94d55f58c7e168a953c625039e4a9aab3c29b2acd57ce2478484abe31afc5c755ef906e206aaf6c69b2bd718742c255e78536579aaf4c31524a9579e3188652abcb011c0228584abc71afc28955e18d5e1b325c7c647171d4a6e357929aa7ef06049fb52ad8ace4ab2aefc7310ec557061a7836b2b8157763d28878abb70e8477455d98b5a5752838c34f0da60dac15786bb20e1575e83595d2abab168454d55d38bd619a419455d1852e096a7aec37113f938fe71f8f5cab9f187c22f55cd8ae60ef21a1c23106fe0d0aae5c2a10f361db2a8dd51b0dcd572631e85eeab6b4c1c0a995b4ab8f015c02c85aaab8b182c12d55778c5655daae1c1c303815706357930aab7f21cc373443f884210fa71fc3971ed9163e31585b50d56163a181c2ff06060ac40278e3f03c956f606195bba2f206ba3a6c09101ca060c3a653f7820205349fb55b98b6a1aac36555b787060722adac40524f156ce0b3834d2b5156462b39590a34700c401991a2ab63124ca6955af82ce0cb61b68223065956b64178870ab571aac2c655a986d62f1aad3c5670c6a17baad2c5ed0659568e3179596ab4302740be559f8fe251e2acec0ed22e9566e08d817cab3318442de864eab2f124c3274823a716208c32755958bd22142aa2c5a52a8a16aaa8fc34b2a3d564e1c281c8ab231adc428479784da1e5c2c7543f8c2216f4a1f950ea50b1e6441b826d0ca20774942470b84460a6c3858328ab1f16b42d0550d856e5432ac6c63f0d7a1692ac5c34d15055436115950cab1301140208256ab0f07242e6558583ba1692951c42908c11a8e35192a2a5731abc95c4e019d0e062c700558383a2097aac0c3af086555fe0ee919caafb08b415a835f0689467e2da919eaaf70d7c9285579884614f2860c62f218155560f19554aaef16d432855758cfe1c7a22bc44708ae1832775ceeb030637d29c7c611271d55ce210853aaae3027c05e556f8f4e216aab6ccf3013a097aab5c6110b7a4e2c4118650aad317c42ff845aaacf18c4328553d86fe54f2ab2c06d0fea1292ab1c5ad038615fa776ce7303023b8a73eceed030239f25c9c31106122e4aab0c05907ca00d240fc81f108131862da8c60aabf02ac04e8460aabb0974a4592a8aab7015402981a0a30342ac8c0851caab3015c8b05557a7d217542be55558d5618ac2da858f24361b2aaa9d3bd277555462bf904b0b09553e31082430afe161420a90eaaa9b0c7c176512f8c9244baaa5c23106fe0d1a913cddb097a1544913887eaa931a44a96925b178d551e41c8840a57f16f43488611272e1d1414b8883257e0962aa2c40f0bad550e11182af03c6550617e826d0f321eb29ccc66f273154fe0ad813caa7b08c4856553b85364e5aa9cc0c7090954de085813caa6b1a54a9a93bd2a5954d62de927aaa67070ca9755318d6a40f483590d50bce452aa97c6170d2a15daa96c5bd27750c3e44087ab061e051c17f527b8c6249eaa95c62708c54eee35793baaa53011403d804300f20c7c1735527a6020ba2a92c03500b25402a86c1d1038141f6a86907caa4716f4a90d2490e894e5e31686110e8a16f49cb551f86120dac7ca551d869e088c8d7951ba29a452aa8cc1e3229e545e2d891b0aa2b0d3c372886d20d60dbc35a914b0bce48eaa89c40f07d1440614d9100aa2318dc2d7927aaa1f1a642de9384aa1b00ac0178176a77f4efc3285509805608ac67951478c4a08b48a3537b86fa4e149788744a47748ec86a52b3a6f6453495954fb8b5e46c29c2c30b270953a61a694faa8eb159ca3a52e38ad64b8a8e9c6df23a547f635091fca1c7184c87154ab8c265422a39c21929d13cc60a68f309a8b05346a247ef81d21fba9d4c3f528e535660288d58a4fb1aa493e4acd86e62b329cec54527511f8621087e0a63b1ad49ce527b8c2649ea8bac10522e94a0e354928289c7051ca55406189c60182948c10b2521110e20d84428bc7178c98e55018c7e54021ddc407077552de07194b6a8c7038ca31546781c6519aa30c40128c151c62049470a62f052c98b4c9d83ea3272a08c15528212b6e0a68adaa64f0374993507b83f641ea902c6ab240953d60ae94f4a9df0854a7754c5885a5312989c12b2625521e077948685ab084c16a548982b252228ccc215233151a620a9468984707d4611538b8c224e2aa28c18328a121c631a8870a5db0d8c97648698d6221a242bc14510ad2156358885490a7082c429483f8db220fa4fec6ed13f90176025805ca86703bca1941c98d7a0722930c6a324c14f1e31193c6a473102491c45978812165aa85c649019e0a529cec379273a42faa80c6bd245549561a5829b2a01469e1ac829b234e4d4a871d25521c5537e15c94deaa1348ec8715507831639e2a82c72920bd540e3818728aa030db43859442a9ff454443c86e6a9fb059c29c52af86ca4abaa7dc36f02ce4e7419654f9a1e61c32a7bc5d90bc24be20bdc21702f5169e32185a6a9eb143409f45838d42160a3cfc34b0f3d47ce0c891f2a9e71b042d451dd83f615cc0d981ca814b) (q (ReplayFast.packedGroup 6 0xde415786af06220bfc36c8c470aca54b442881092d6613cc53a8c1d069a572ab59c4f1154e0d34ae59184988f2a640d48c46ad6308ac0f456af800a1c0c18c83112d5a1c8c7ce56ad869a0d2c51456ab875a0f3295bc7b321ee4ada849c6a121255a9e06380faad0b199c8c4555d8cba4622a77c4990ca54f0624f86150ca54eb6316864ea73712449cd52978a8e4a5a8c2c14b23094e1e027804d06090f262d093ad272104b635284e509d20f2409652b7a56e14f29c2c1b729dd4ba62ff8462a5271a4c9c24bf983b24e1c9304bcd8d224a4a5aec499093e2f325a0c49f16b9284636d968491bb104c276479dad26154c9e0412d825a022a2f5c2292ab9178e1dc84ec861f1a4430c8576854318949574005800a0d2443891a106920de415786af0bc617ac3d5887125f200141508b410a8e414c43f88870f661cec5e390bf02ce087c1888a1105fa0e8c32480cf03ba4ba2150c00506920de415786af0bc617ac41287f70f5621c4a7b92f917f25a9c8298639110621fc44388370f661cec5e38311061e0bfc17e83a3009a04140fb81ad03522a0c46e8a112d56507c3b7876d0f3a44fc15084a30b8a193ab55c1dd0a42140436783cf0b1616b42d38aa0ad530c447d356a78692178c438800503522992954c64925515a760d9969cad4714842b045e3800a0d241bc86af055e4be42f588710f562d24188953105fa1efc0ee83a3052e5a8c60286490452178c8d056a5880e1d0ab51c34906f218e486a887f0f662f1c5478167185d2d061a48379055e1abc2f587ab10e24be40028b41062254c432480cf04520bf43df81dd25d20e8ab4fc31105fd5a6e8a888870f72203425e85510e1a179429e55df8a2e4c763608596a62f577c99e493d8b2e13aa438c6af0d1e5a42002c36500091e6e2a39188800b1c0c002872906920de415786af0bd61eac1918319232a0c44a9882fd1f4e1efc0ee838907460a5c3cd8649262a5a323cdc4af1f6a15747e1400586ca00123c5c5b510e10016002869306920de415786af0bd6209486487ab25f20c44a9882ff05fa1efc1d1814701d61e6c2f3822721aa21fc3d9878b178d1e6e98e862d16f91e2e082878b035e059c5b9478b83ee1ddc3be87670f161e6c0f282a10b6a215498b86ce9003059c5e345e3819e0a3a002c34906f20abc35785eb104a1eac3d192f9000a0c2c9c282cd05965a6c36682ff05fa07ec07f814503661484b4f8132800b0d941bc82af06220d24a9887bf074603ac35785eb0f560bf4412929b05fe052c2f184f3009a4eec0fd840725f21c0c18c80050ab61ca47e140058a4e017c4008005127a1e44adc81e4ab971abc1bc82af0bc617ac41287ab25f20c44a98929b27760bfc17e87bf0a4207ec08483a3283e03acae556a1a7b20f9c06794d520d95a7e3b7969d8f221e240f2920503955a6e1a486af06f20abc2f185eb104a1eac3d1830b270a0b3436682ff01fe051420384f323095a660b39572a09b1534826569787ce1472b4ac63916c95a4e31c85530e195a46157962f86f258bab47ce8d030a063c733932b1ba55a36114828ead171b0432185a4846f08dc123860cad13087cb43c297272157ce1e795f30ca50f1626590f5078a00d29d8c22d27614b1e18592c6aa670a5ca998258ad0b19249534859a0d62162b41c16715f55a062da8b08acff1bac194567d8ace3142411c5bd104552ae31694aaab0b18fc35e9584acf755842d556778be259dab3cc6130dc559de59c8463082212dab3ac217215159ce1f083b6ace321cc940566f8c5a18e460052dfa5be21cab36c1e30f6a1eac17e566b8b6a1abc86488250b1e0bd4365523f883e193c91f8472a52b21cc4368851224e4a52b34c87510e620bc41295b905ea163ab2fc15b027d438e31690e2a717088cb2f428da0fe0a328d2c5bd234a4e2ab33c1e30b1d59962da858ca53f1aa441e4ddb909243cc6ed469f8d3e0d8494f5663a9c605f2b30c56b0b9a36ca97cc37b0c76088c97c5595ab2a14f2b2fc63d083e20e2ae4c4232b91597606781a0acb7180412e5659a866067a1e2d561078a0edab2bc5b110d159563198590aca7154457651e3a3c61b9a620c5bd188159463958718ac9318442f7417f813a05fa5afd64916bd593e0dd868aac9b57a4503564b9fb23f843638f9cac932df42498b62ac8f1afc345564585b21a2ab21c72b0e3554de0ac9536ac830bfcb1fc1310a2d58f61f386c10c8248aab1dc375041155d6aba83468f2b159c31b81e30f291bf639486fcac4b58945ab8359177958e61ad834d17795846b088b56ac6f3e9c37a8fa0ac1f583c5c08357151d58d60f18590a7ab1ca49ea5633869258c639486fa8bc71b542f1562fa9ee5452ae9c6d90f66574a92bc55124ae2122104c63b21a907ae10481eaac5b0d6c3735623ac462b1a9e0d0f322fd17ae3da85ea8bc7178c336885122a217ae44093c08bc717ac2f1562ba0ce14f2b14c37516514a0e3169282ac4f06840ce80a301a958961a7834b1701588e1b78b10a5cf1aa431d837506b64b9c86a562196222bec2a98adeac3f3f041d08f8cac3b50cc0cd561b86da2d2a898c6dd0c8e44c2b0cc3671f394d560419354ac2f3a9c0c58e18ac2b0e0c38d5613862a469ab08c34b069a287ab07c35b06b2287aa8dc2232a35574eae9884eac1b1afc88c560b8852) (ReplayFast.packedGroup 6 0x12f4b8a504f8d4a0d7c21a957d2af60ad44d989b1039e0a8482781d1076a1ca2b8bc09d00695c5662693d918355c4e29c84210a7e2f7ab17c66b0cc619741a7962eae23067405181a0ae1f1a94022804305d92fee5f68bfaaa9b1a9403d8045008601e4aa6522b8c8215ac352868b056e537c1f196b5245557beaf795e6ae1b0f3c280570b8706590a842c22d06be42128b4c04f22d15b261a796c8ae13437cb4b57078e5606aab82c56527162104acb53b58d5a0f4c31a93b4ae070e0cabd51498d5a4522acbc62f2b2d4f5e20783eaa7171b649c550c78d564f5a137c631218e012c1374f2186223c82b80cf750ae63c72551c1a915455bfe32083e7255e064424656fd8b62215285dd0bb225d595e43a8873105e2094b2b82f524095bee1a7836f24754ed62d893b4a8770dcca1d93baadf318b4354887510e621b441b8825207a194436583950e89565e2de9596a49316f49245243a24e490ab7bc3e109054bc6354929f25e22f32958c16725615bd61b99054a563151c40e437586ea4ac2b79c0f52655199689287090bce1992b78c29705215bbe11195c8a93319d4337851ca48b52649229478963b16bc58e5279a4f2494a97ac37321c549e6436903d10f5146e316912484df088c1a7829b235e146c13750c7853618c436986110aca0d3c1b68223235e21d443688790f3220dc2f7906b0e76431c97a95e72ace0cb41d181fb01c611a42df930702a649e2b76c617142556b6ad6880aadd70f8c91556918d6a5a42b74c72b24954f4e32093d2aa8b4cdc0ea9544a7b71aac30985b527b54f36309858f279a1b8ab54c3732d5153e631c85530e0921262a894f9109149263549249253d5b9e24196e5881a0fb2b71c29b21815b8640b881521ee40f43cd86630e115b7e96c933cadbb0c541d154978832525ab6dc421244d5b6618a86930d955b5e30a956690df1264309856110de1b8ab6ac4bd0a9e284ab68c4230c72489ab20c6a90e095866357831110e621b43d58825224e4a6c8bf851f0cd65902ae9c60d037e0afa868c6b521a1565639b86e887bb0f742424bb789aa119251cca39176d558e1a493c6a1e7151c29c90f320a928e60d48a38a2d307d48b440c1811e03029ccc04f227d4e56209804700a603c40bd53898d261e8c41293192ac64a4a92ec3631879496e1cc8fa6a4271bd47df4d53a42658b2426c6d723e212f4426416d8e621dd40b6466d84624972179c2f3255913be25e854f22fd071682b83cb2729069e1918311038a00149cc872509de069c0d4959489df0c64b0c41a7800a4e6454881a718b9071600281c50d2613bc39482a103522e0a277c7292711071600295d3038a13bc299c1a9186113be0d4925a838b0014b198a2b0632239447095d30c4a1a74188836b055e1b6435787291552354caf484ef150a56a40e28a9b0cda14cc7e156338e520a82ae9c6250d3a58ca277c3110d5e1ed483587a30f5620943df82cb059a0bf49dd83a3029a0a7c27741c586220dac15786af2a5a552442e81692ba612fc0e2538789f213f429e85e50b19069e347831106d60abc35796c925561ea43e0885d270e0bfc17e83a32776051c0fb81a7080e5b44b6955d9906e1edaacac00515522abc34792ab10ba4eeca9695d8a4b70c441b582af0db21abc82281670f6a1ee492d87ab104a20349c382ff05fa4eec0a3840703f6069cb6984bd09f25652b69d1850006017ab68c4f320e15b3e07f8562ad9b16b494952ab869e4aaab65c4f305fd4c5e21085ee8cdb1a4c336884f0f4a2174b6541c5aa1e216c3d3885d0f421ecc3578691271e0714157836b0696552419482cd05fe026498b56cb8596558c36556c98d1e4a6c42e92ab8f661cdc955914aacc315a4b3055cd88025732a9dc3752a7548ce2a39232acab1ac4b2a471b8d7e1c6a953c6db254d451e1b1914685ab06ec16a43b58dbe0ed2a46c55d2919485e3489216a4471a5c91156c78102175a187c5b1061e4812b62c5b118c55b0eb1380f1034145ce8d591732ccd59b6157966d23555b0638d871d0cde17c437d55f58d7a57d26cccd99109d5afe10a82e6ad7b062c99356bb8c3a5792b5cc5bd2d2d5ade03f84b0ad6b033c83656b38922534a9dec6110b7a2f349de9696ad5f205c2b056978c5e126432756898c56193aa8bd253279a545ab18c6dd0d7e1a2c28e90ab2b970574accd2d50275562e1dc85ad23e94c3e2b2930f17994c8e07f9322aadf088c19450c18c2a4302a81c62f0932566291ac34f246a1b9a9ccc34d069e2aba9c4c2a114554abe360969690e355bc17e485190e24eea002c00510a142fe34e8729258530f6312903a90e3101c02f430fa7120c3a428c87110a20de48298745187a151c62a50758c4a540c9574c478e5241d2428c851000b1894002870318731a74b18485190a221c61a7887090a322041bc887f0f66214461c904515321a446235045869a2002623c825153254b45534c3990a20abc357837911021eac18882ff02625abc43f8825000a168482c8c470b5a0d349dd86cf14a6197432d851f084230e453a84f9256e0c9c5538615208930e631081d90d4a130c61c93990a2d30e62618d5f260219fc28b485190a21a4461c83112d5e0014ac58c47910e1cec43f87b306f242fcb4483a290a32204b578825277616b42d08881104a4a6c9dd84070f56))))) (q (q (q (ReplayFast.packedGroup 6 0x3c340c38e9ea56f18e4b20528180e201d4298522b8c7e1af4ae34391881a105c241438f8d1e184c31686a924564a041c78391277d4a06915868f0c2618b435487452a42220c1cd937ca457184c34796f9279d469e1ae971c85a30d7494095dd05a1466e20690b30a1600c41f45181a302152c2a88c2aa30330642a38c10a2671ad41b9919ca18b18840e995089bf7015402c851c98b70774ae14c598cfe4602629c6f50e55313627a84fd1db130b60c5808f2b79306e1cf83991f91300e02c94b897bf10a41e19672977718943804b7fa24e2072552caa5168f06a400d4b0d86963e622c8d3630b212a3631b919a8e0f18ec38349b386323e9a4d8c62506c644ca443c1651bb51c360c58dfa8663154425e969b256e0cc443f85e70e19209e25e95788f77102c1f646eb852e0a2a00dc01b18590cae35b90c4822f1ae4b36401b8036314c08b401b8f76209c5dd8a8d02ce006c3758c592e362034b89869d0df9045e00d8c5b0aa6300c58687bb104e2eec5468167069a0dbc08b8c1b0dd6316436d971b101a26cc4d893c717be5a64335832b22a2221c5bf910f2c763134b508b4696ff209c5dd8a8d069a006c62d836f02ce5c6c40687bb0dd631649e38bdf2d3219ac1959151110e045c60d84c30d3a154c60186db234d1eee4138bbb151a059c00d8c5b06de045c60d87bb189a1b049158b7f25ae1ed48a887ab110e314cb498c0307ce1904abf85aaa4571bac1b28c588f771bac62c836516fe006c62d882717760dbc54681670f764b5a8d3d0e7221e3132873c56b0d820f9c32092af0d1616ac96a93fc98a7006c35a8c5a988b10c4066848c822f006c62d971b101a209c5dd8a8d06de154435984bd069a059c29e969b2b49006e3758c590c4a006c5a3811718065c6c40684ef183657c4586401b98a6045c601862f0846209c5dd86d92e361f9c111829b00362f7c30a90c10926210ca6987b306360ee4a2185652a2a2dfa00dc82717760db41118c53022e300c31784230db25c7c00d8c450bca1edc157956e80371bac62c86db136626c434d93c70a7e415c1e581d7049e006c23145e58aca592208bcb0d0c8a1bac62c8c53039e4c3436d882717761b649f482af022e2d1c9059607019e08a41c295f12a162f7c35386bd234e0a4460d81dd0c2a31344228297097a57cca3a4117904e2eec62993e90bca5c5432286d904460a6c08b8bdf0c2a1e5462686bd250a1edcb9041178dd63164629829b104e2eec1118263055e4fa4b8a8645039e4c3436d86d9136626c4214971f0c1a0ca48cd870b045608bc3db87b5189a0c243cc91a72a022dfca6683e30d4a48ac05f95252b36045c0cd45e58dd63164b8a864518a6209c5dd85ed0bbe10742f28a11168e0a6cb8f91ab0f6e1e6441b94cd21ce194a986d71b101a209c5dd865d261a5ca45ef53e98c6218ac5a3959318994c363758c590a7e4c341e596eea61b1bac62c853f278e1a3436d89b313624c34aeb8c4527d2006e82b842d0c06074c12790f52236117427284ed0036044435f8292abaf1bacaeb8c58a61b1bac62c853f08c64c34b77cc452baf1a6499a8b7ea61b4f1c1279056a0731b64372887510da575cb7746eb961a4dfcb938bdf104e2eec1a786eb0dce4c344368c1b20d65c92375c6970d2a2dfc82c8c448cd31bac19746618cce196c330866920715c9e586972b2e4d4c3625e930cae57209c5dd971b101a1974b94d69915195c9e30d882717760d3c37086e510da41acb93866b097a306c35f95f12c862d1c1b4956eae4f186c4138bbb069e1b94436906b261a306cb92d5f123562d1a986c82717765c5498657238ad615a42e95515a4c231129bfd37f18a5414634a95148e0f1c1cb91865f20a15c8e86a86590e0d4dfe62d862d0c26209c5dd83790d6a435443f8737151a209c9bf8bbaa1cb0de487256d78b5a5b5ab90d04515195c7e4138bbb069a2a32b8ec6130dc95c6e3dc8a8d185a209cad98bbaae33059cad44665901a2214407915106de1992a89c5ab0b4a0ec4a895715904e0dac5dd519b86ee46ac0f1919b04d954ce15d8233068d4876322921caa5f0f1c27654018e52465290ec72b0e393eae1e98faaa18b18d48624d43897a154490e4827904e31641b18d42904f2c34546940118b6209c5bf835d0d2e1b9c436903d10f6314aa00c82716fe0aac1ae86970da61b841c18c2d0dce21ccb2191a78d7e1af460d94011899350e6a190bea1af1a7437d4d43845a350c5ef882716fe0c641848a8d06ae2c341c1833f0cfe277c60184af18a6124c7cb4d439a862a344138b7f278e31641ae872506320c247ce4d43951a209c5bf93c718b20d7411689b313620c641848d4321ae456419f83831619435e4138b7f0612189c8988b4718a6413e1b891a6904f0d7c8278bdf20b231149e38c2d18b2413c5ef862718a655f40b2835f045a1b7c34a925310ea21b486b8827224e14ec2f284231806427c62685af2a664382827d04f18590f2641b83c8a1af21b481e8875105e314cabd836906be0ad435284bb0cc6435c62d91ff211a2d1ca7d8c4ca09f314cabd83692afa05943528421209e17cc312862118b2311434a925310da449c29d84bb097a496460d86bf21c6316a827c43518a655f40b2835f056a08b436f904f18b255b40e181d9188a494c43a886d104e449ca9795730b5e) (ReplayFast.packedGroup 6 0x57724bbc0b3297e0244651959319f1224630285f328225cac170944104bd223e13481eb190622346988d9d1afa014407280390ad215b46bb8411079a10d4342867309d2011c02b8891194603ccac9966d19f234d40488205016654543a783df111e04b2448c0e5007215ac2b794bf0e9e07b4447c1f3041a5cac9ad488d8ad215b46bb8411079a10d42b585972e3e119c9938ca284d3365c6c48d770ad215b42f981eb0c0611841e6840907e6457ca03815504d2149c3ff888d01da321401c8d7f00a244fc10382011a9a5104689488d9aee15a42b685f30c0611841e684151b4909a66bb85690ada17cc0f5860308c20f342048268911731cca208c7884d335fc27a8da083d735dc9f481eb01da36220f5c6850ce613a4b978d7727d217ec30181eb2b265a4c3a48059216250f4243843504d2329c5f3971b12ed09a602c969319b64c0ca0382691116170c3fa88030952361c6bd8cd909fa149a2e1c0490ad2170c2d885bb111a01b22e1c0490ad215ac4dd888f0b8601b2445c5690ad616f42da89ba84d30164b498cdb2606501c13487f5100614ac6c38ca31afa11b425242698c0617ec02c848700ae0124b498cdb2606501c2b582691a3201b44458891111e32646334269ad26336c1228d5483d707ac18c81eb05c209a467d81851ac109a6b978f5103d651046bb93e92e5e501c9fd826897cb0154b4c42699aee4fa498180470ade15b46ce8c6902aa01540859103006a026c65341eb9aee4fa4b979303280e011c2b5856f0ada5cac5f2973127f601540858d01006a026c65394132206098c1228d3903d609a25f2cd7727d25cbc67d81851b1236946b0824917c95cc67a893fb18d335dc2b58ce118d245d427890829aab365c6898d5519b9458e20184a522c6149ab97cd77082a5c8c10d8219135d31de07580e518ed545666d873f22e202cc6424d31aa2a35f42038d8299b705540a38cda9933193464c846d1a615cb6028804f1a415cae0aa81531a95567601e803918e5440e0258d770ad6504c0d782630eee1df43a9930708ce165c881913f007a3444a5b8d0ea20707cc8818740a82756ec6854b8981da2e22677c5fb0c06120ca194c699a02363c670959d17cf36746778d8297cb504c6348aa497c715a42b58be517ce16f45f14b8d800a28c25c2c56b170a2e34ae185bd17155ca60829184ae4f0dbc51c572580a24202b90c45529155c7e23d8596971b15ac5c68b84ad375a6c00d48238c22208ab8dcd8f08da360ab8bc8ab000a236ab8ac37918c15c4e0a29322ae1f119c2a69620adf317ec3018488ad9f0514b6754ed87f253b28afc6850ad215b4339915f07994e7e6d9939f1b254fa62b4856d08224fa2b77cda11afe13fc66e4beb86f631822aacbeb0aa949be2b4856d013a1154937949cad2701540899692ad8b4c9405856af881a4f6a858c67b0d0a015402c85189aab42c46aa56a182c25202b4dc5690ad65092b4cc10b21d1564e02995929aef073c3958d768f7715ac2b687baa89f45c4a2756938ade15b40209716acdb082c13c9102acab21743645649811e02c2b20c27d28bd57ce8b89450abbb013c0fd873e85d71a1c339824305d64c6aaebc0df01d63262ae1c5b10b5e2a92630c1cf0e463182adec65121be5c72630c5690ad6173463054d38ad615bc10581eca2c3534c02b85fb0c0a0dfc8b094d38d0e534aad2d70f128d564e021856f0ada028c0868034aaf30cd41b3552199a233842c58cd698cf535c6bd4c619b6631842b4856b154a5b146335303a606101c2028d86a6074c0c6ce551587f60fe46ce54058ad215b4a0254d79b1e162c69153f58ad615bc9fa4d739ae615cc68754d3a92a552aa5cc2e1063152560b8817321d151d60c581831959509e10c97228ba715a42b5821b082a174aa0cc2df04b94ff635594d695472a8c62853e9889a0f329edc56b0ada142c1f64d1f9a0a15cc68f53d787be145a634d4191b4931962b5856d27ad31862b58c609877150c61d4c6198c216f42d78c6898c315a42b58c6118c94e7e3268d3ca5bf509c6d2515f882613a256dc00f15b533560898cd484d309a469550ed882e12da807c41722bd401e30990fa9faf450c87696549ea740842ae90329e973e341cc8fee9917322c0c58cc892cb4b7c3724961897a3f5a4aec61b0d1e16d49e591ea92a717c4a4a494b9296254a4acce4708e2402a4a8c68f27b5253e812901308da39324a5c94b273e25924a6d0071e96162c2ea9022929701c403a853112a225644b0894b0db6008402980550a8e25346fd86750d0a566c0cd88ec929b016402b80550a3e1a9c3608a3912ba450c29f8881201e3d4c76a88250b160be4367494b9296015428f89510a8e4fa440b8815129e43dc81e894d2312450c25d92af14714fa602c80530ac241342478485129925664a8805900a64fa44a589590a8e15144b2894d261b1914214848c92b34fa44a5805900a6147c4ac894d090a10a4247848d0ac219143208815261a25924acc51f129e158424c8958a73f01c403a939f0a61253e211805900aa205c40a90f7207a45fc42387c70976253c4b286bf0a394fa602c80530a3e4fa4242894d26c715142489362a7d3147c24793630a86151c4a78965273f1afc2618dfaa6c74d8cb57537da28628e29b1d0f70e6e462432e91eaa61b4e7c51c52d79c22)) (q (ReplayFast.packedGroup 6 0x4b400384150ad215b41e684550c0a17cca019722800f09a400380691b3a07ec9fa8d2480d3001c13484fb000e12940fd84f504d235dc09694050b86348c2af80688b874fd4134452b8c0a17cc683941916f501a60348065196231d43a08b7b0582062c2e144a589ea001c034806504d235dc0969405282e331c2528b7b05820b7c6b3818d0a5632242e1c9a7296516ce07896408a5709a400384fb894a09149fa8d1889eb001c1349441094b4fd43a041eb830645d2003cd77025a13840038cc10ea209a425285c31aee04b4a028d8701da4c0c4478cf903d649bc64141eb800e35dc09694050ea233046c380ed094a00ec6ce8d7d26b61dec0f5818b035d12960f58d77025a50140038d8701da09a418393030ad215ac2b685970812119c1e684e1086a11543a88cc1094a320c2e9818b0fe222fc3a1400783d6001a1ddc73f22e2222a003c2691aee04b4a0293030b66170c1dd8155060e001c21a84e110a613ec2e9805f0a5632f427a8cc48a57170c0aa83070ba6017c9fd818b18fe13d464344fb825a35dca02930304d216cc2b68569000e10d4270885311220f3404185c30776055418385fb0c0649bca4580bd090e023427d803b111e1d0c67a8c930eae518a27dc1550ad232f46568c8f08da52dc3ab875b0ffa1d0c3fa85270a5600f44be84a709f61b149c748918b8605546bb9405112232fc01d805e90a735dca028b89291650a2003cd77025a5014429812d1aee501498183bb0b66001c464897709c232f24bbd40509c232fc2358cc4919304b46bb9405260609a41dd85b30b86055401d873f00da45c43af87f5119225dc22a805f22ce224425485b517c525de6bb9405190231fca3c8c869193062c446cadb0165222e0c1949a8ba700ec01e8039111631b22e1d3f52e59001e0aa8d77280a011c2b485d3111a224425287f10fea1d843fe852b0b86001c2708cbd007624a40368cf50096507466a8c9e800f1f249ad800707ae16c44d148919aee50146bd84f51b19223e0c0888e911b35dca02885381b62e24a14809b2939174e0aa85270ff21f542e980ed01d62e246bd8d3307b659b4a6b45d38a4e1ffc8b18d591af516ce6bb812d280a15a42b5856d0b2e10248418467079a13c4270843508aa07aca1481550a4e458c4018c81197e00e40c588bf00d90eee0aa8d77025a50142b4856b0ada363ca0b80ed0776165c204908308ce0f34278843522c50eee6bb812d280a363c076941702aa4c0c6c180510776322401c888d29590eee6c180511aee04b4a028d8f01da505c0aa930309c2331c01d85b284d335dc0969405260615a42b6972b0ba609a41dd8d9d1b1e3224a0b80ed09c2115466383cd007610246c180510b67017c39f8be70ebe5a4c4948d00877735dc09685d304d25caca0293030ad215b427083bb1a96352463c8cb50abe03b422a803b079a10246a3805100be1cfc27e875f19a624a4b498cec877735dc096940509c216cc2e982692e564c0c429812d1aee1384a0288911b0e330464180ed24de0eec39f8cb311731d7c4944891825a35dc27094050d8e006c2af943119021154937948b285a32cc5c4888f8202158a2d9c5690ad600ec66086c70b65214e6bb812d0ba609a42b4856b0096214c36389c32b862742429cc832e42328a1ddc12d1aee1cfc036875f10060eec6608c83125249bc67c45d38c0a17cc2b5856f0ba60814103820103f634b46848d1b048642922e9c1f30ad615bc6a881f903da34aa134c1eb01ca00e4b958d77025a5014981856b0ade174c6ce8d51111a13841348cc7072e4da418a8d6f024e214c3b193991a5522366bb818b09c2331a2e9c12d1aee174c446818b09c232d2446c1eb2665174e0f58d77025a174c44684e119812236363801a8ba7062c9fd426991b2459a0f5cd77025a50146cd412d825a06a409686850ce613a40f5803901ca060c0c78d9719f635840aa959328d632946a6804b04d2369420386c7040e459a134c12d0d0a19cc6bb8269082213a40c18cfb031e3584a359427135d07ae0f58c848b672734ae189be825b502413481eb0ad615bc096808101f207b42d9412d8ba605542b4856d1aee09a420883cd086a07ac2b5856f025a31dc44881ed03e632144469415210634c4a0e9080911b07ac13485690ada35dc20883cd0ba619cc4488c850ad641fcace856f03da07cc04281f1025a31dc0aa84350d0a13a4023810b17ca04ec04680cb0166223c4464891825a07ac2d9cc851a3207ac63b85d302aa15a42b68d7704d210441e684350d0a19cc274856b112250548418d312e5a4202096c5d303d615a42b594d3025a015402c90b11196231c45c952117ce13f42d988c918fd04b6a698d7704d210442b4856d079a07ac023812d190a2326a6985d302aa15a42b68d7704d210441e684350d0a19cc274856b007203944489415210634c4b96873f22e202cca5f8091194a564c67d489181ca00e40aa8d77008e2f9404680b322e2369469384072bb922364468c12825b1a142b4856f03e61d0409681da911f15a42b5804b118a232465385af11a122362038ca70ad215b46bb8411079a10d42b58d310b2e119c99345d384d235dc208888d284e34d46bb83a10ba6352a446c6850ce635dc134841109d215a42b683cd086a07ac64180e512ee45c444680391b3a223c6988d251122) (q (ReplayFast.packedGroup 6 0x91468880650ae6363c5c4966d1a46014c020809b21d203f412480630ad61e1c3b1806919b20be44358d4880d33574020812080cb03b40248245000234445c4966d1a46014c020809b21d203f41248d5d00c601a46b580650f0e1d8c17d8cd902435a4c5f29445197e0b240904065836601940e54069809201a410b80ed048a00046888b892cda348c0d980530082026c87480fd00c6019406d86850d0e09f43ad945f19de336408e90a90396363420687811b0e1d9c096c4f9026501a600080ed0092092413440018092534c06f8001025a01a464f80070092170c6538245192a15cc64b858b026a085c12286870ce6092498041359946329c2b4856b19361b1c62f412d81be00040348c9f000e01242e18ca70ad2091464a85730082036c2b58417025a3244a698c970b1626ec0bd82f9193504b620b812d000e037c0008069193e0e9c02485c3194e091464a85730082036c02a815d02f6022c64d820b192e162c09a87d12b9a10d4259413580ce01943c488131b7a0c2c2e4412d800201a42fd8603091901a606f800108163d5465240018002004623d81cc8003012400094e700a65a4c020809b21d203f42e1801100d23372008c67b0d0a5a4c28e804900a60594020809b21d259b406d914101aa05c45c78c610022349c6d2858b1afd00460248245000e0ee42b58a391aea15a42b58c2118660de435a82af066100060298041013643a4024966d0b86091402d80db0cf61a1c2b5812d0002450406a826304fa218409a81cd02d600445c78d051a1e34343f88c6082d703f4003856b199a333c6688cd72a4206cc1d3907b147205ac3c641cd8ad615b4a684011800e04d42b9809b01b6000406a80492282014c02090e92cda19ec2b4856b17ca04e45c787bb18c207340088cc519621b1465e40118136450433d80db01aa2e3c63080070ae6014c02090e901fa59b42b4856b00220b241248d631a3a356c362cbef0b1630ca0e6c2492889004603180650ad204843ae87630ee61e1c6de81cd19d234a40088bef02dd04d6024809b025a014c02090e901fa59b42e1824500c633846958d011a2e2f9466381810d8a04843b187871845000609680530082026c87480fd009259b42e1824500b6018c0328007007e11ec09a8d8319c234ac6808d17074e2f940d98cc703021b14090875d0ec61cb43c380008d8b331c1228d17059209246b341358092091404d812d08ce11ec06d81352cda001c33d85fb0c0a1a1c2b58ce919ce333467a946103661d6c2c587dd0e3e0d1c6788a390f2231841bd907a826b012412285c30136014c02090e901fa04b4233847b0d8a1a1c33d966d01b6001c1dc85fb0c0a15ac3a8875b0e3e0d1c3a08c6101a204d468f85731ae634343f8c58b2e4d04d623d80530082026c874867b0d0a15a457e855115de144c09a82a3201d1d6e0cb827d01a11d46a238cdc8e83012412285c30136014c02090e901fa04b4233847b0d8a1a1c33d966d00c617ec302871f033a0d1c6308be50e8232f46908d0f03021d443c3876302420b241248d5a8ea34774003474180a6010404d90e901fa0124b368569048a016c0318067000e0ee41d387411962347c0c087510eba1f5498883d48ea359b41228d0500a6010404d90e901fa048416482491a391d0600383a70ad6162ca308a390fae05ac1bc8d0c82d7001c01f85690ad606cc2b9872f02d630ca362c687009259b402d8007007e18142b4856b1a52345467e8cdf1b0236b40d983a70ae6162ca308b1318661f5c0cb872f068e05ac5e045c38832509a096c09b00a6010487480fd288e04b2252c3a707a904b6024966d01b6349c03480d504fa0bec6b640698262018c033800708ce11ecb778d7f02660e9c3b687d907a9012607580ed2bae31dc699809b288e34da003cd770092001c63b93e900d1001e096814d007601246bb800709aa137420984a526ee1b143b494091b4a26bc0b193f50a62349c27895dd10ae0fec66e93db1afd14ae1028207040214ac69644a59aee4fa42528d77000e13542e18d888d8b35dc003812d0ebe24a426a84dd22be10d42e9933d0d8a1d04b498cdc8e8335dc00384d519f51b166bb800709aa32122e9d1710ebe2232252d4092d3635dc00384d51b4901a602480ed01d634ca024c0491aee001c26a84dd22be10d40968c8501ca01a46bf85d3094a33ea034cd77000e13540248c850be613748af860308c201a421a856b0b2e5c7c23393271949174e6bb800709aa012464280e5082613748af94271b4a04b40a6803b00d210d41fd85d3194a52fc3a7917126b657741038d2727ea35322e9cd77000e13542098049284e3694642812d008e014cb368cd51a4e38a466e44f581ca129649492d9111501261248048890f04046a2404981ea09146bb93e900d2001c2098047025a12949ca817b0c0617ec02c848700ae012402a8b89029a35dc00384dd0ce61a1c17784d50ad635fc27a8d111aba3364164932312760f4c49a44f59aee001c26a83f71a26337469381f52d9d12966bb800709aa129427a85c38aba368227dc3f7227d13d66bb800727d213546c444a59aee001c0968069029a091426e8ca1024e1d849f48fff04d335241ce8d5c825b35dc00384dd09aa330a034cd77000e135426e93770492330c6bb800709aa06346b040079aee001c20a94271aee) (ReplayFast.packedGroup 6 0x214c4d247f1808a011c3f888538d42497a409c6a90086011c347927710e621b441291270d92452428f84eb0976130c3cd898a8fe31fc4024801f12da26f43168615093e193c420903d1332151c94f47f18092007c3818077008a011c03e85ad0b0625b44d289bd0972127c4e0807900f61ca418f83111f691d6e1b9831d86220e8a164c54d256d012600f8703063a1c9400f831d008a415c03c804700f60124164875b138a0c7c790475b803e0124164804520ae1d6c4d285bd13591d6e00f80490592011482b875b0fe2011482b82ea8fe31a3c00f86a90fe2185c1b992968fe3007c4bf90fb0c2626f23adc2c90b5a011482b82eb12c21d244c789bd257a16d44dc47498b5a16f42d88991257a4182175c99d0b7a2662164c5ad063a011482b801b1382276434a82c92b86273c95e89932466267a164c31d13b2011482b89c1130a185c87d899e809301ec03e804520ae175c00f80430082387475680490036270455286110c5a0c744ec899f11ae151c0c390fe8093011403d807d20ae175c0218ead0082387418e801f009226b44ea89bd0d1e185c371899d119e21b42a3818716fd012618e801f059226d402489a085930e3c00fc01f059225cc42989db063a011482b89c70d2201ec03e85d713ae276c4ee87f1008601143908ead1e6659e4439882505d6204a204c0790086011c03e8748863b01e4021804700fa1a7429f87488593007c4eb807b00fa1d6c13485d713b61fc420482c113b601e4021804500f60c741858f1f1cfe3f1416492131f35102600f840890a7007c35789da8eb71d6c00f89d713b6277434787f123d621cc41286af1027251c3528043008e1b24365851f060e13ac34495a48eb7007c4eb89db13ba1a3c3f891eb10e620943ad47f180f201dc022804700f601f42d685bd0b0627223adc01f2526276a3a4c4e7271a13b2204c409128d1d063a08462803f007c30796071025183e03c8043008e01f43ad401f80f2010c022804700fa1fc400f888d098614c4273860f132626144cf84ef101a21dc92989c120ae1502307c7f1003e2234261867d008a183c4bd897512f2150c8f3896720ae214a307c88d0cfa183c5c7874911ed183e3f8801f0d1e223426180450c1e26344cb886123ce415c4b5460f8fe2007c435888d0976011c347867d008a214c2c185850b5a183c3718a132e122672446c86b0fe2007c03c8043008e01f4275851f0a6257c448488ef11ee1a3c3a4886f120921ae3f8801f0cde1a844294861931a265c4bd89a5097a5bb2429cb8f121223bc47b88ff0c2e494c43a88372d7224123f8c7f1102723dc0d488968feb12f4afb47f18d3a01e4021804700fa57c429884eb0cfa2e3a00fc01f00fa243c4da898713b257c41f489950a421ab44d084ef10121fdc412850107a6274cafa85ad06221b3a3eec60f0c2e184caf289bc8f77184c374478d86220c244a047898d1213b23c3c34f2d591e0634e872a8eeb19bc33e84ec8eb719bc33e86bf0a6213aa3a8c68909d51d262a288f28e8310a425b4731893e3e02363cdc50306396a362c0cf29d6542a2e4c95504d2257a0fac1f52d39170e34793dc8917023c06e96c5018110264ed954d034e0ad44b14325864a265c2a68978866325ac2a38968864b151c2a9897a85d70b1c36542698d365aea0e6c05700a6182c2ff8294826b03cc09a41cb88125aaa0b5c171057a552a09ac40b08f612ca090c0f3081611ec83983ea81971a9418c4069a17a492c1f740678db61b7c1b3406589a2137c34540638a8e28ca02dd2bd147101262a39036802f023cb629490802311442a0400180ce001c07280df00920004a148c6b0b8659b46448c75002231fc1d3858b002e31bc02d8c71020a018c1ec848b283d018e0088c7f09fe321a02dc007002231fc1d3959318da321c27f94a510ad005e0728001009250a42e18c8901be31acb368c75002231fc2c5805b00a6335400b405b800e15a42b5804500c626e200bc00101ca012406f8c6b2cda31d4a1485c31912004463f858b00a6001c33d86850c0a1a1c2b4856b18e2005c021815900b631ec1a28a39064a31f40cb94890a26403c1088b1300c715cc639405b802e010c5f2800101ca012406f8c6b2cda31d4a1485c31912004463f858b000e15a42b5824318e615cc02d81971625016e33d85fb0c0a1a1c2b4856b18fa0d1c51c8b1301961c7c5f58b4c802f03940008c710092037c635966d18ea50a42e18c89002231fc2c580db0cf617ec30286870ad6018c12180170eb631f41a38a390e3e5c5200bc00101ca012406f8c6b2cda31d463981b3000e50a42e18c8918da04040c0801118fe162c1d3805b00ce00fc04680170e621f7c3ba946107b205bc2a78c8680c731c463681812cda31d42e18c890c0a1a1c3398c7b068a018c014806518fa065c90682eb05d232844f040658ad60c9451c89e30b1603340e68c7e80c759b463a85c31912014c2b5875b18fa0c944548a3913c643a42c581390f7631fa000c04901da036c0008b890492014c04d966d1aba348c031806900ca1d6c1c98d6a80d309146888749193a32fa032c0ed000233640248007048a344403285731b1e2e24b368d2300a6010404d90e901b61a14343811d00d20bec6b540698432010433d86850ad615b413e8cef2942423c0b0851680c703b400080070092)))) (q (q (ReplayFast.packedGroup 6 0x222604180810ba920b6356862f07a616d42c6882d08e521ae067864906fe48620f3c01d0c921b041f385ab2d6a31140f39115099604e428e486981ca222a41ec3fd080a3fda40ac6ad0a422f323eec62f106e1fac249923e8f1b20943d586af06164a4c17e85ad2b091d1e20f862f08e51c1e24f91f10a86449c40a96a28c1f3a340c58e048b9300b4018817c8b070e8492d453b803a19fc3448dfb2ce600d2192c193241d0c8601e92dc8533052c0994265893e124c5d241b98f72454440688790a7605462ef86e880fb189412b825d0372076a03bd04520ce55ca024c15109f24d9a023c01d00aa462a022c50b216600c41f64037807e10ec1fe9220803f17c4300825e803b007c01b801d0092249200ec077003e00dc48c82af008a00741a786170d2a48dc383889c808b01dc00f803706d6246201bc37100fa01dc023804524c2255400e9529069246bc43c873b10e620943d5886d1152256c34a856511121b4c01b954d05521abc188969f05fa4eec94d8747074606a40a581f7080e13cc14c805e80fb0074022834f06da01f4347954d055253fcab7407d808e011493089c12a3a007203dd595108501de192804480830a6c7c0401d808a0104023926113aa010400f892f053601044e2801f00ee01ec03e85d7054e010403d801f003a07a4497826513ba56344e985af03c63cda03cc60b08bd011603c826513ae01044ee801f126217249a98875106e49ec2d68045008e0c842c189c68643099400f8931008227749a98875106e49ec2de89da80f3007c03c8321125901e6307829b00f10c862e4869300f2183c020801f003a01ec14d8315125e4d4c43988252b72249c0f496cd2b1901e6482804113aa2a942e4831500f601e4190878d003e24ac41e838312ae547495989bd0d421f7241ec07b003e00740f4892b1e7607240f189ca8f1b007c1b8892a8e2f1ae4aa1460f80f601e4190801f00ee0a9c020878d0e563d8a2e4c041003e01140238945122e24fc309863105362504434878d0d5e54d49df89370b5a160a134c4bd0a750106134801f00ee0104022807b054e095a08bc36b022d10e60c581811bad102631286f886a31844b82433184462a32134c3310dee0d4400f807700f60a9c1348041008a183c12d86010e2d0d4637a86ef08110cc634e840884d3099447181a9136d0996435883d04ca09a4198835084d3007c03b807b054e21ac02290f084cb20f400f807700f60a9c435843904ca0114a9d826921e21722134c439107a54ec43582692bd20cc449b483d8872445c435801f00ee01ec1538045107a43c44ad483d887221ac43f87b328860cc44a043518d5210e44ab893f107a0d44467486b84ca275421c829b04ca276413289d5087221ac4e2837d272d21ae13289d508720114023862124c216142c089450d1a16b49bd483d855a4be2383c167123510e600f892b003e01dc03d82a7003e0994497891b111a18b403c80770082011403d807d0c4a43c444f825b1232087ca7442c986f61c1a132c26510da40f400f82c9222e247a164c43904ca21b481e82c9003e223448d8547107910e6435826584ca0b24b3c92530d1e01144b8905713810996023826510ea49dc8f585b110d249844e0426580ee01f4164843509720104448849f0dc21c0c3908e11008e3ff421c80451e52364431688970c261b5400f88370bde193c32985ad0ae6160c4e0892504ca1d1244bc49f0c26220c43f88370e6e194c374829706925622448c70326fe007c48f82c90d1e59e4435c86d207a445a409c49f20411d2639b971c85930b2449f869710d647ac436903d003e445c49542c9954a1a3c35486a5003e24ac31d886b008a011c4d691eb102621b42d6903d0b061c1416489bd0a961d244c0488d803e1aa4496486b90d601144b7893f20ae189c4de8617112222343548aa49123007c1be892a911b1a5c00f892b0c764acc91d8957069208b4657470784461c1a435c01f00ee01ec4b782a7008a415c4de86950d4a1f7400f892b0082095c8428349228a255a434c68f0d2e2502430c1e32265215641e90cb2cf1214e74d855f1d411fc644188372759194631686508f37151c332879a8cc70134b6745b18d2a47aa198c3652a510bae14890b505150126022804710a5010e31696da803f198c0218049003e00144a4832512660c2c3f88691066249244b740438cc61fc42b8804305d61fc42b88049003e1c0c03b807b00fa175c25c87290082011c70e90050876409a192c2b52a99010e3f88663003e2184021851f0b620c9497889ac8b6301e403e87f10cc6218402185310a3e1a4400f86a90ae201ec2d886c910c6216c417903d10aa26a42eb92bc90ab007c887885510d20da41e781dd0d8a23da2d8c5ad0b624af44d440438d22007c435897b008647ac4b0886d131a40f426193c91352595c8874043803e010c02384210d5226d434e84eb0976130c4c68551274521ae0218047084218e487e9227136a263434e8e9090c3007c3f886630a8e218430c862d0b7a127c9b2929e90c306a446746638fe2012400f87030036198c4b8857100ee0114023807b00fa2a942eb84b90e42127c8ab90268cc701244b8801f00361a744cf854708422a94316849f244e264c2619191102e205487b903d0f36198c41e47f1808a011c3f8885313811fc602280470fe2) (q (ReplayFast.packedGroup 6 0x18f4674c613147a0c4414d86af0d1e54d49df958f146d336e33f8b8f19b533761b58f5d056a0dac66e867f06e62e3c5204063abe2018c5204ce78b9a103c2cb955699c3267422f46b789321ada2e7ca05140e27fc5008a030b9e282a66fc411097133761b58cdb856a278a66cc2d72129335e2da90c699ab27243364cd38c2a20dc3f2843d2b16193a668c99d21b5333e2b486210c1933363529644998f190c9534cc5a51a445a661c4c30a5a13aa660c01b035227d265fc6d7093e1084329884321ee5a1418d401d80a600721ebc3a70f921f3c9b083d6837f130c4d381bf0d1532f62089378996b100cb944cb38472092c9974cb188aa4caa657c15522ed227e1e6857b886a13d220ac0f300a6058c44f427b81f2106425941b7836e09ec02b84150af608dc4ce9476995b044ca9f4c938056324a653c1bd03d9329671b8df51dd6122a651c55d1e1932862f986f89593059c5644c9f810e04bc46e4c9d94d6154453c4c9b966e154459e4c9981e2022a641c11b190530864f69683158d2bae5758c211621325e3169694992b3cb47de82c71d45324e01482be9923015c107808a991f06047554c898aba3a7a643d05b0a35321608d868b190749040be4b798bee17c4029805909192da65bc85470a962da25bccb730aa22daa5b8cb8316f2150c5b84c21aca62bea386c70d031a30820efc1df204932065a28493166931fe24f849114c131f65458a490926296a63dc37d13f931e6701818b1d1131de33f833e98eb31cc9628bb898e709945cc849917292c167738f0d0c9a3c5a57cc379180d2bae5758b050a862be2575c54b0a8e2baa637c55d0ab6406a635c5f90be255625fdc03f007a00e46f44bed97da586c5df4bed86f258a22aacbed0aa925b64b6854715b9006600c947d02f915562aa8bfb18610a1614291cb0c1931a61ab934e98cf177c32e853498c31a5c1a996908e1b1c347414c5983ba5502194c2ad06960ca2619c68b09ca0ee40034c23a99243921a0c2bd02e20d023e9c6372c6915de34887d3104a15dc36581c3060e0ba2610c18f1b8d304e18595e09807185424f865692332464a7b886d26e125f6210897c97df021c9334beb842a086c1764be78c2a127cb444be58c364e9c8f84be381920a94b4648dd91ba13a25efc2292d612f0604f934c97131aa42a3870496ff2a342a3923c96f7151c5468709224a2034964412d820a04b25a6c38324e12bf61a691aa95b708441744a8d8a8e221482a446986da11a24eec1c312491986111834f0c620a6c30992850f6e21d4ab7865f2e3911a61a79038865b06a44f840e386da0d3c071426d8d3a13aa071c66104461b4c309863105361ba443a886d10f21e6441b85ef20d61ceca66826d2bce559c19683a301c611a40fd95b493b71b5c98b49d98066275e4cc83b693ab00e401e803f007639ac6df84551cd1274e7a18fda93a3177c29a49cf882212ca385c36d0e15273637490b909dd272e310822d06be55f40ec90592ad915e630b91af231a15e2168c697055a0b422bcc03d007e1a542bc47e9801e000c07194a68d6f1adc1e986350a9e108c25e87e908e5007600e900e939300748b049c7803a52524e2c01d18050f1600e83c493870074b0049c1803a59ea34fc01d0d3d26fe00e9608937b0074ab049bb803a54924dcc01d29a926de00e94de82f700740bd49b5803a34ba4d7c01d270126b600e924e9353007497149a7803a41924d2c01d23a5132e00e84ca876b00741da49a3803a473a4d0c01d22b1267e00e9114933b007487a4999803a446a4cbc01d21d1265600e909a806b007401a408b803a022a4c9c6df02f1212631d88488bc71a142f1800693234a4c496c92d10b5263e36e9646931b0a4ca2b498b8aca1a64155884e930f33dc37d4985803a105c8a949818a86491a137c36d04dd25fe35f970a92fb0dcc87944fb80a213ea024c4030091174e07285d292f70144a7649798d1231624bbc03d22d125d6308959692e71a449da49718a8e5b82424c6b310911c5e357969e86ef0ddc38b49378c2224da44bc181112d1d1e24987468cdb1b7c336496f8c2e41424b6c7032e1d25ae2ff951292d31a5c8d349678d1e4f3248fc691123d12961fa84a4808b1034022496381be342a264c4c92ce5257e2648bde81830374060495b8d4a49924abc6a524b10ba635282e885df1a941774955829a52324a4c6a5242d251e34995f8928b0dacaa449418da6488a49fc5ff2ced24ee36b9294926f18ac88049358d725462499c6c127a524c634891a4925f1b5cae4492d8d264eba495c68f2b81249e34992b8924b1a449c7491f8d52548a48dc6912a5924661b99530922f1064a39490f807e4ea2484c6a5278500de30a95b0801b519c2ae95ba801310ec006874f01660024009803689f703b427d4905887621a23ecc14501fe13fc3ec942e8093156402448ff872e3e7247bc35523c523ce00e83cb098e446c87a80b908c523be36095c691c705540a986cc8b9f47c48e485ce85db1a9417648d7812e037c3ae875f0ea61dcc3bc930702de15140d748cf88c6118420888c981e612da454c4672e1e58842a28b04913f0074a4b489d89fe45d21ddc0390775225e06f84868fb31d643ec80c300260f52448c3a707ea0efa0afc15f24512236a57944709cd222e05e824d013d20a608981931051) (ReplayFast.packedGroup 6 0x1f3c25b435180362b4c5638ab715be0d445834d6d894612745694d6b823a265a6b3c56d234533e6077809b19f24c7a55ac29b156a124c5594d35809a34d26a3cd471a6f3e5c1cf8f5a907b17542e682152bd51df63228489090a10bc1f644fb81da06bc3bd877d0e8613ec41e4ae1809a34da55ecae715c62b9455e93fd15c1345e0758d169ac7006c57686ad003624c45834d619cda0e747374d1f829a347a6aecd1d1ce6121c771457f8772001c1278255048215fca3b860c9ab70ccc34547cfa8fe14c22b9c4010ae61f3c05b4d55840a07f41018d4b1e3d354614d848a8163023c01c87430e9e02c26a6c0db097234a26a4cd4b1a9115be2b7868a9a974cc440c4d4983fe081c78d4d119a3a34426a3c39d07423d9269cc3b107d134de028804f1d6534d6027804b1c4134ce98d82112c9e527a698c0570416022a697c5d30e7d31be118838105291f3e3e7874e83bf31bc0ef47cf8f9e0f02620cc41003534b66a08d3d0d15171e0768f808b83171c2e085b918bd32660298c98920b3b9c6f889051ee934ae695902707f6402a695c40507ee4052694c0e501da37b2693c99f20d92b3e24f8499159d349607280ed01be36e2691cf5b072e3daa690cf61072e3dba68fc153028e394268ecf890aba3dea68dc4ff28a9346602980ef0115345e06f80ed1c6131062da8c4091a3263c4684d1581ca037c6db4d139cda0e5c7384d119cea38cc44b8ee49a1f39dc75e8df10a4a023c71a4657883614c232ac6570bb21952686c6130d1e56f23a0c7410971342e2fa860708c134263528beb211a175267bce7b1bea38dc67b8ebe9a0f3a047618df919ee38ea682c297073e4732680c3a11f6932065978c81166133f62ea922b011533ee36e813f0e224b521d9d23907d20ecc2764cf9971e035244ecea91cca394c44e8e9499ef023c2924cdf9d5a2f3c76d4ca381e6337a601c0f70971152e2a585431509233649288cc96e3044cad04b6996d22dc25e7c53109e2277642b92e52679276e206850b12e3057429849258dba234636d8724919b36542ae8db090bf17cc301845e909b03a439a87430ea61d3ca4984910165212e35282dd0d15206640c884b040a07dc7a0484b90323cd40fd8f60903307e410382031e6d1d963b288908f634a1c01a46c78d8e063c42f4313954a127c24c8bce85ff0c4c17f814b0d991b1e3d886c6900b060c0c08dd28fb311c43ec47ed99463c523cecac103522782396c3f708d61f62292d6df0161148e8108e1908764002280ce3508da3de21bbc94f08de11ac721400987fa00220b4c2b70572189499a88d3151614fc53f8a4f02d229844cf8a11141a2a9415c88d3056e267c0318cdd0d0e19fc15486830d5e069c18886450c1a08bc01a852506ee148c247853b14e247c440487f7244a140229dc6452ded0dde15c88d3056e267c343867f0d0619dc2a18a7106ee27ca292c819102e1eac87b82fd23e207740f18a7122162a72291c8d30ac2147c290940b134e29c21e3c005155105a699a853f00c6119c2578a4f1516124453f854506ca0b6466e82c1055205a45548aa50d5e0c440f08a7104121494291940b035a57c45068f251fa6088c31e8977073e5502104c4910a8a158440c8817104a43dcaae86cc83c31514290880509dd05a624885450842233446886890cfe0aa435a800504122a344b886390fda25f43ce888122aa413491380df012e05a425f87ab2736147c1fc81550a5229c41e787f90a321f543a9872d02620f6468581e106090dde0df84d50a750b6683a82d88413234c35a90530412443c2a5854d13e6283454e8a7103ce2982193c54714d10c3e36c822310950b661878aad03b24cd454b83c700c62a9416c83270c22159400d837710162a0424f86d9084247c44fa8a732be2283c425c6312a8e579a193c6250036236c341868700c60adc15c82b504460c9c5078647254e26744cf8a51095e31fc5318a812cc6151478442d980c6006c46d82d9056e0ae44258223141e191c953899d133e29442578c7f14c62a042a28fd29097018c99a914b0f6e0ddc1e3c53f14a10dde41b8aa50c221594312801b11b60adc15c86870d06127caf38a0f0452191c540860d13b6267c3178a62861f189416c86770e0214fc1bb86af03860c3c5278311124a076452543778d5e070c5458311124a0764543430f80c6069c357867f03860adc15481d906ee15943488311124a0c3c4f98a7f153a213431f8a712be255121bbca7b152a27bc18887070c2a29b4af88a09044618c414d8cbf06ee1514549963d14b9018e15a8a3b056a28d451e8063147e22ac67b8a2d146610844ee891b146e127c30a83650b4249842d683b9078e10f44db87e7045e212c9c8829718052776210849f0c2a0c4435788630fca20dc21f843d2bce0d9431280af077227f49308229146e277412f4cf7856a018c51f8cf58a7e4cd2678d24b1471018e15a8063146933a63d58716999f0f0c01a4063856a33746678a4100c621fc39b8881104a494c51b85a10b5a28f466dc68f2775018e35a820920aa27f42a589e300c628c2667c2b51156336c51789b90c8a28f451d8ccf13fa18c46744ccf8d1e1a1c341920b045228b466791eb146e21cc677c8251235336e66d82b5147618bc67489fd070a278a676c263070d336e15a867f19b627f4a248a2f1476))) (q (ReplayFast.packedGroup 6 0x193467b4e038e56380634e86250e02027c120909d017937de0b1940d0a61375e4f289eb13da1c1c4f44d8d8d3a189438081cf0c8a1b748cc813d086236322cfcd630b3d372602c81cb133213b26c0c4292a55358e4f2849f13d935761968d4690df1a5c4374cf787423baa616c11b066a598a5eccc3d0e552d7632b85310826424a1d9c6a10ad213741d985848283375c35686ab14dd035e06b814109be37223c0cb5d17fa2d742498bd88c0b17cc302825c87670584088933900c9094e1c1817683b70274086817c8283035c0a087f30e55050614990ed01ae1e040a09231245e14c41d9923907d20214352802d00660ec40ed8cfb04ad05063c0829321da035c221814102ba094c67b8c2c84a730b46b18252985b309c4b58ca518590506221829321da035c2988413028233dc22e896b185b09446c041418a62104c11e84430f020a4c87680d7185a0a4c6b184431aea0504129c19b0b7e17046bb89ec82830a4c0a082531ab9358e6fb932a985b43b461647819ac648c491787810765358e14990ed01ae110c11e8d6319ee25ac1288d811bef4f1c3954d81865a407a6b1c2971ac630b41dc8d809b932eec3954d8192d609446bb801b150e2a24315956a9ac709346aed03b0e5530b64b58d2508ba0cb412890231c1e3a748048e451aee05342388c2c9a2327c42da89f499f7531c05e4cf79aea1b74a458cf928661c3c3ba84471069050636e9351027e050401481150e2202f49a494c698ef3a140c08ef48283067c0a04c5f9fb606347524c278bee49d258ec22d070631dc88c4ae18be2596a55ac9991b91213e349884f2ca925ce2da8a39141657a4511496b9c02063c0c68dcc90b30e0c0d047a19fb6063c70b46d1839e1caa2e0cf1103023a922cfc31519ed158e6fb8eef113e39fa196cc7d18fe126452142519c5e4fc211ec40d07dd04f611e825081b34d2422e40d78dba1cac34e81cf266a035c127813d09ba058409783df24be14c484c811124621c440ce80d8827b035c127824104921cac1498625039e497434e86dd027a1c4c04f860d017a111c82b84ed1a720a3419680d924620ecc91740d9852643b428f80d8851b057467d413d852643b40e48e21027a110c0ce90d3263e360468883991639035e3959335039e1a7436e80d70e220a341a8c16123f50a3606b87130ac61cac14990ed0c4a4cd40e7869d0692147c1468d2911260cb41a88229254e096c8e381c310b241fc918859f0b5a1e746608d5d0d260e84368885d0f424c621a8c72b039e1894149856301ae1a74449832d24ba0e1a196c7130dba066c1c291df01a90a3606b87110e261cac14990ed0c4a073c34e86dd0a3e090c11c89770c1a0e1413b82a312d6554406cc4430b7e35dc6608aed15be2c244b98b0681af158c395829321da4cd40e7925d0d3a1b740e4844301ae13740b0812f07be0444849845d005206743878fcd01a64a9c6c08d7706a1035e39581c90886158c14990ed0d3a1704449819d18be036411e828d01ae330455a85b5065a2c2255ac3991a2103660ce8625266a208412d8ca50452036418c8ab491270574298889311b9170639581c90886158c14990ed0d3a147caa785c1033a25dc32392a70e3e471c3ba8d81077235dc6b149778f0a4d5429845c182ba14c4209935502821dd45c745638e564cd42db93e70ac516de31281cf24ba1a7436e96048ac71cac6df829321da497428f81c90886158c2db823d1c060a360e48647051916de312825b0452380a2b1c1c90c4a073c92e869d048608e4aa7817903921b74aad97112c4e0684a368b8f054609e413a88dd09da19fc3538c99038251dc1f883b90286267457080fd0ac635dc00d893117fa30545438c270a9e46da2b1cc410b6e17040d481ad0ac635ec74c47cf858e25da09ec29302ba14c43e784130eea33e438f819f0bfe508409e4e218dba0274995817902fa04340898d752c4e191c5c784570ee9380eb1381789aff17346c08d219afe348269cc09d28d915fe12084570afd167e36e958d2bea34e42cf4df587420e647cf4ca58c4e1182367cde11d4901ee03d86528cb31b3c32c86d0956b34a46ae8ab507420a6c6524d5d9dda35726f6cc5f1bd30e6471f4dd78c221a449478bcc9b931a84a9780349b8f1a8481748598c8e0a3a410c5f72b891a6614d8c80899f133c6b383cc8aeb1a642ba885910410c4e189801a93af275c01a4dc588020fec7fa4d879b0e3e7c1c98f969b7f0574a474db99f663c9c1638e9c829f053c2b14dad8c264f2c6d64db78c1a115c219488f829a223a6d6c6972e393676028804f009638aa6cdc41b2279365e8fa841b1079364601d803f007237226c6c6a12aae074c276922b133115bea4f933b0add362680483f51ff5361e1cb839d1f8d360e5678ad29b03066c2df4b4196be12645a04d7f87320e847d243ed81e2326415180d101ae00b405383ed270535f60a381531d8135266aa8d489a5303ac6944d779aee407a6bdc55d09463a8c3318ed49aef15748184741882e1d023bec485081a1df262fcf6d163b3fb43268fe4962b0c4400d45bf963a2c542da8b128b6f16fc2e285b718bd35d633985e29ae735cc7cf8ec705f23d1a6b9cd731d7e0bd475a4d7385ee0bec79e4d6f85ee0bec79f4b17962e2c544a88b12963b16f458e47898cee1e223e7c41701ee) (q (ReplayFast.packedGroup 6 0x2f6273fd403011539ee7688f4f05f23ed273cc5bf159e409a55acdc703a62ad26e2cdc50b9f16fc70e818b1d59010673a85cf065a010273acd33031637b2739c54117b139c634584cd1c65253630085f104b62534a3d4deb831637c2689c173057600d2639cc8118e60a6c6f5818b1a2531ce639836d190105d604e833902e938960e7811a9b131a5c4c04c279c22062c74f4bd99c3240846138ea689f713eca568bd91b1111b67858e2508da3c0a737d1e91c0539b63268ffc913f3874756889f1e2d39ae0c0818d1dfd38de31382410c19374671b8f928aeb2c142ba81811ba139a61cb8f629cb75a8426e845c9b8b37144f7861713ed1b3e367860d089e035a652c627194a135422f4e59830e06247024e538316379a728ce1d1d5a13d478b4e45976e24fa71fcedb1d7a19347684e379e72162c7bc4e338be24ba2718c073199938beb40801a9c574c9c70c4e2984fa42da682cd05239a0e747b14e17a58615026aec4af1ab9381e0c281811d15380e2df90349beb137c2b14def89b23782699cdf11c3a19347084b5d8b7e2d746998e669bdb39dc756864d1d3d37a66b190209bcb110c6f0d0211f1a193481a4dddae023e4a6ecc647254d375e14d94cc8e63040427a87311a89374673b864d1d5937366808f809a1f0e847404d079a1e0e846834dcb9e0e060474c4dc99d3e060478645e59d4e06047894575960a060474f43a9990231cc11183a8886f223c73b43a9990231cc5a087812ade1b6430887b70aea17941fe84370752488242fce7703023b9a06cc0d909ae133426a885f0d1503666ba80d89b8b27bc2e18dc18b7a27d22e1c9f513da27a42e189f69b2f10a489645f983264b2a03cc5f900f1348e6fa8d229b1b10b40564d839b3653026bfc62b0c5e297a6b5cea50316385a6b0d71100693556b88817d0339352610d936a992b05e43634439992a10e40c18dc09a67062c6f245d38ba652ca690c5ab2a0206f48464d1d9a3a372c0c18e5e9a3b06040c58ddc99ef37bc0c58e728be717cc301845a999f17cc30184628b833bb432685c0999b267466789d68bc7178c06c47b1a7d60d043d842538dba046c12996028d0f1a1c3428d6a998326dc8534acf959e360c2498ade984f062c1964bd989f63714a5649cd856e0bb248ac3f7080a3dda3a0c74108b91c3e12591a8840335246aa8f1904023d822b7cccd0add0b5624b84a315bd035e6f08e610306373203ec0d700fa0a4c16a8bd926550b5606b8bd90da201f406b8293017a0284117948b122a135426684d70dba1504378860d0e1e191c389863f0d1625dc0cf8d9704b20b545c88d7e8377184c4e6407d81ae133426b86dd00fa15ac35e863f211a07240dd833d0e561bc4b0141bb81ae2f6448a80d709b201f491886c70a6205740b184cd09ae42344c6872b0de206ec3c2905d113906ee31f922b0ad6309c12b8d2904ba351c95390a103760b64117832d27060f8c01a80fd0722351424f8a1714a228b4af489fe992b10e472b4c719bb2062c72c4acb869a0d6c5654c6d831a063c6e5407d81ae245426b84d90dba1cac9b681cf0de201f49b5895b05ce429c33f82d918e225dc3238c6c98e301f448a80d709b24db439581cf26d60b9c85382d90cfe256c37884d70dba2b84636d6030d8d01f606b872b0a7e263448a86f126da13542219093099a135c26c86dd1bee01f44bb8647045244a4953825f20fe34cca4f8711006600ac0178295086605f406786c71ac6361a5ecc53f0e552d760c081831ba125362f886010bf6333412d491598a6035a3cec9b713420d9a367d47518da060463845638ac601922dbc6212aad167e36e856b0d7a42342b1c2db06a10e466b083a1073e39e2146d0830ee9050610c8c9881af035c3228141051a0584b508531081a0e44242842929150a3636e80d70c8a0a4c0a08d751c0505065ec80d70c8a05040b085310722180c30596a12462137432b9093122a137c36e83492bf642641a88711033a55d42df8d7719822c1c5638c211289050606b86450dba35d40a084290c4e482c1c884630c1a14c426d83cb078608bc115808500e2058c2eb803527a22f64ac68239051a1c442b182511a41158e6f48e06851b1b7408d828d04a2158c1d08f8a851b1b3c13bc1a9188105065ec898d01ae57ec0a0866f0cfa1c4435e877511ba110c18c9083270651dcaa78dec828357ec4c68d7501ae51243958df70d3a16dc14681410836195c04285d71b1a09dc4bb838504fa34945ae894d0b3e1e725aed25d1bc21e7466083150352308472c4277a4ba37dc4108a1104ee25344b98d1d053627fc5028707140525ce50f964d1469253600d8a8114e6289c2a18c948f4b27fc24f8a0684ef3bb46f081a905360e845948b3d02ce39620a0c0d728921cac34e85b70c4a57ec4c687a5028225dc13b827d28de1df20a0cdf70c8a147c0a0882104b60e44710822f045637220a0c1c305e251bc67b82511aee006c0a08a868f4b035ca248d750e561a7414685b724ba57ec6fb8349131a191436e851f16ba424c86981d303ae021c0389349038604f4121899f01fa1e94a38943719ee22766eb8cc08f4b34a415495f5194e206467b894d113a0e143ce8693062a0b2c3d28867253522764b98d771a8a22724a6c01b153e2a045398d7b0a862532710c64526b24e0a67bceed0d9e) (ReplayFast.packedGroup 6 0x492c2e18d091569047608e81db05dd1a1e02084d909ba01f492581a30b865a8472d8ab5167625da2fcd0211dae40cc808900108d6346a177cb3b2c39068e177804100fa492c6c184d91cde068c020807d167650cc9f9819b10b2076a2dbc41b09f716dc2e644d1808201f46f744b38a460ddc52141a380fa492c221807d008213640d184df09ba492c6f084171c06492c2db41a38346189c177c07d00821364177841709664bdcb0f42ef80fa010426c8d2e83e317346f041a3808217e42fd807d09be134436e81a305de0e0c38a81f10d16336468242ef808201f49f98b3b1d7d068e2fc85fb0082134426f86dd03461c5427d868b05ae0d420d1c04109b2137403e924b09be0fb49f98b3b03460bbc6f045f99a4a01f438e84fb870607c403e8d0487db106caab85cc83e3010403e924b047a07c2177c0f3051a03542168462851b105ca6c41f189b2137c37c84dd06ce04ac172926104b620842e6822f0456118c4eb807500de12cc6f04069a2e22412020c07d249601a40209483172201140cb930d1751010603e806907da25dc03e828d249625ac03e804100d20bbc1468adf07da50cc68b85f9160a37b40f894a31d4907c603e806907da0104a19924b047a057409f802f03e23674343828d15be345c26a84fb1bd91a1e034815d00fa0104177813f005217e41468adf24961df42ba44fb903200ec0a681ab09f50a3603e8069051a0fb659d8b90851b25dc14642efa3da2e446df9658851b01a40ae9481051a01f49258d831bc10a36034804100fa34e420b8e49217a53d4a58877480d3010403e8069051a0bbc22c844910fa25da177c0690d0e01f492582ef07da520a2e1c41b21d50bbe020868700d20a3456f807d169a492c11e851f09ae0bbc12682490df50a36020806901ea1a1c03e924b0b8642f4146804100d203d436e807d0b8642f433d86451115170e03e87d9008201a412491952496360c343851f23d22c5c2df861118be170a43ed1ed04e6533a3ecc07d0d0e01a4020924b1a12110c1228dc71cf11df66c1888901790a36146844d0ee90a3614682c280d31a1c020807d24961b7403487d9217a19ec939877d08a226323ecc04100d22b7c343931f00fa492c11e894e85df0ddc177406980fa492c69c84170fb20a3403447d980fa0104149868724961b7469c84170fb242f4322867b24e64c3443e80bc8fb334e420b807d00820a4c343924b263e12cc6c187d89a7301f4697d24b1bc9253e1bb894e95bf114425749598536217a4a7c1ab15bd0dde1bb8959129d1a1e03e8b3b1a4a25dc3434d2582c64db418f46cf9a72066a343c07d1a0a01043678687268e01f408e919515c51f6622687d895c70d9c12782ec823b2cec1c1811d10b11a1e367807d1676010436e819b00a650cc04d86870c8a10a471b47d99d4e40d47c68e4b1dae40cc8088e9b01d61f6244ec1d30b09223e26b959a8d9f0104a45804105264cac0cd411da90650ca020c11d00822e42209c5fb2692135c719404180fa010408e924b1b062cec0ae813f005e07c40228dbf26da14c41f984170826119438e92fb032e25dc6928d9d1bda20644478b0481670394059411d8082047403e924b1b0646548f48dc4823b01f459d8977023a01f459d924b0082360c9b691e926d607bc1288edb1f8a0be47ab411d913a014c03e8b3b249601046c186dd1cea105c09080f3096e42f4a4186450852033433f867d032a0474367822b1999227642c819b1a2a01f459d924b0082360c21a829326da4dac0f785c91a3e206469a96e5261a43b46998ded1cea34ac01c8d2e808301f4020889d15c6520c92583ed87da105c9bc43ed8efa09f49aa878507d9342620b94da969b38a48f690b695c73a2426a898d00fa492c0208443156b424c73c489d931a22724b9c29b1f19227603e924b0886010473a889c92d7106c2e684d509ae16da177cae715ca254457140e781ce03a47c04041808201f459d924b12d6263417796c1032a4db422189770efa39d49b58d5c92d7010403e8b3b24961b1c149844312ee515c0d5889285df150417748939a5237b42438b0485df010403e8b4d16763a2485e867f12d606ac40382ef02c6429a403c97300350bbe853921105dd010603e924b008242f4a41866f0cfe19f41c18807156a224c0ca8ba9931a1df255ac4d5083620f46848366912701f459d829312ee515c6998ded160a05340d58ba8900f01f402090bd0cfa19bc925877511ba420c4498807156a43ac6cd8820956b01f402090bd0cde492c3ba90831126201c33e88dd28ee520c1c185a11d69224e03e8041156a42f433788930336031ca2b4ab58c8a492c85e87752106311433e866f11ba520c33f877d09064a042218893032a51dc08e8ab49dab0b1c5a04e53900a394c7334041895e01f459d924b088625dc0204eb59d6a1a741b34ebf8526589a744c07d1d113ad620483669d67401421d8e1c9d5337540c58e549d4b06ac9fb4d1581d63452751c18f031a374a750c14d028e395274dc40107f63fe26e1c14d02a63a02638cc71030606046e1493fa682066a467ce9b0d1217fc30085f1119e135422f83b721da007475048cf8bfe18042f88463127e233c1e18ea180de36344db4e95867a3a5274dc08123c2391274ac6dd190539c62fd93491ce139ce2578e729d170cb46e64e89895e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196032961e81f7346c81240658e5603ec03286db0dde07c4261852d0e521afc2bf84dd0ac6167c5fd457f8e521afc29684c30dde1bcc36d84ed1aea268c67c87d90c8a15fa4d1cd750e521afc26184ed033e08743898383013e57ec1208d671b6d07c607d8065082e4dcc0f88c0281f703ec4d184df09ba30ec2918dab1b52158c284850d0bf1317e92591370be20fb261dc72b0db6137426f852d1b3a158c2b58bfb907a4b7a571c6731941268e07d806515c6515c257806f01e6066c286810b0a16268c26f8563162f17f4303848c95c703ec26e8ae31b022342571c06501f6137466784df033614345d483de88c717d4303846281f703ecb0f49d78d3a487c37c84ed28ee17c40e584829043094466f4337822a035c68d91c2822b37c473b84f51dcd03ee07d8065022a087406696a71a52035c6ba852d0a5e130c6168729131e1afca248b8f13be37ec04581f3066e065c1f089b709a2035c6bd8806843b1214285819a81f703ec03280d7065a04546918065022a087407d80d7065a14b4297819709a33a645e78ece843b03ec032811501ae0cb47bd8cc71c1903ee032811508ba0f0c26d84c3156a3cac6ba80fb00a61ca439586bf171e263c3798461085a03544db80812676208207dc52d0a5e130c0cf8d8d01f61ca435f819b0706263c6fd850b027226dc268947b0116539410e41159aea14b4261811503e212e4040806f01e6066c0cf850b027230b4394872b09da1b741c18e21131e1bcc4dc947728f6439caa841f183e211ec39483378d7e51240cb945a83e3066c285930d0e5104566ba852d0986234425b84af033e01bc61687290e5613b44c786bf03361c4c3798441022a57ec19b40a9a2de21a2046d01d1f1219348184065811a01940ca8f4a811b019404680a90d3a095437c40a9811a14bc054810d193a4262054c0a9011a14b403281f12656300c6f0848505db0f9c44441f180ca130c55a84292dfe17346f08429275630ec3ba847928b6064c7a540a9811a027429780a9021a317c84c40a98a5a02349b9806501524d1c1278ea71f823cbc81082ed1da902a6296808d26e602749a3852f00ca07c402a81130a1633340be8233049e02ec05441f1a68e068419a8ae2815307046f0408d80ca02a458b84df0a5e42640f88d1509ba14bc84c82e517f6137c086805d08ce068419a817d011a36ac6d48ed71c963f047c690010ac6051c06182030a121d5c3a183f520210b6e26f84dd13ae38cc284848c815314b403280a90d7e1c6c92583350326516c2e483ea8153352c26f852f2132019405481f18a1a36a45d440a99a9614bc84c82db05ca1374086806503420cd40be80a924c2096c69785f5095e52a40f84d4b80ca585c639cd1b23f12c5e03296171c32331c7c6494dac2e2c5a492d3f90742122c6fc42f79ee23af417b8f6285df064c0f7c5831cd23dc20edcebd2e2639da032c1db032a0644051852d0e521b7435f9449171e072438f8cf928b6234406a85fb16720fac04088890b9207bc19c806505de0cb46b948d181e643b22f1c6db06c6352a282c4852df214120edc1db02c257ec84c41db8bc635d43389187090a30b46ba86711ad6130c27681db268e23449a441db898635d43388d6b1aba178c07d89250e522e3c38f8e45129a31cc0ed494d865a25347f24d9d8d7e1ca26a5ce2502f908066a582009ad714340d04c2d8dde1caa4a6c68b19ba320a2f1cd750ce2178ca3f87288ce31ca439586dd0d7e1c4c37786f31859178e257841726e60684286894d0ce219dc209871f0bc525360d0850d0226130c20b93731aea357439486dd0e3e25344c74d5d8dbe4a6269cc6df0672271c3454d2f8c4e20842314d1b9a3634bc533854714b134be2a2854d1509346e5488a5b0aa629e2684d0051cda3dd217ac2f705ea3ada683d3271c9d33de58289291bd92456214956909051dfe48a877e998f0a6c1d0848b1c71327604e8c5f86be05f261dcd751c6e19c45a64c379a2a341a607cf8108d63de25d4c2e50ac617d4304825a972340949b78f90969b35d49d584ed0d0238da58bce2b1c950cde34183372ba5070682b8c912576070471843959fe23f0c1ca8f90896712142594ab58d424dd24ebc10d09ba333c0be8563015617d42314977ae2e239a4b5ca2d2bd2285a4a7c69d02c61874482cd5f063d194e32989f913ea4bc44f7488b981e4c4461d8c4890fb4c7c61b948b085228422b6c56d0ad6180c2fd96e690332f845ea855117a51f6637986db2916111c6c18241198e427ca1946539b42194c6d1927283af075c6e3477d9fa60e747d8471da9ea066a38ac0fb1cfd0a8e15282a30115152e4fa89e12bd2278a19bc3c326920aec15e83371b1a00d2193c3271522152c53b4327993a152c19346fb800a28ca343c6870df6061473046fb831a1a1e74381811df117ce4fb89f913ea184c941445b8be6158c2fa860708b5194e70a81831e1d178e37787208b8335d4124811b2abe4d142f144d180ae06f466642ef99ee35ac32681db9d32062c70641a38b82372a08ed0dd0ca501f670c81831e2501060d1804109b2137403e924b023a170c8498e02834701f459d8977023b01f408e804109ba42f4337924b0b6e0104b5084d0823b0104343807d27e6068c08e81db2496170c8f484d91c05076e343807d00824fcc0d1811d09ba) (ReplayFast.packedGroup 6 0x402a05ac147009a39dc6f88f931eea215c072818b08021db40ed83210cc60b0478e81fb05e23ce2007c0eb086a3d540078e1d1d5a215c0c5876922e202da007c0eb028e01347aa844b1b2210d4102887d12c6374c74984010e7e1cd48b887670266003c05a4963828e013442b818b0eda52f4704487d840a03ac0a3804d1eaa10d4225887d1ba63b4c749487d840a03ac42b86630ed210048b880b71c11208e7c08f9301da10141908759849e3c7226dc4db104607ac43e8ee68b8f515c079819a88c715d46f6846301d6171a231ce3f09e2215c3b68759028e0134582806508c645d469989632916346422a81f31a12198c4b6d4bb0802409a4b1c9631f0238d424c930692c70a7414d866312c6128c72348239d5e3a8441144db9baa37c46f38105283e1db43ac829d0536374c70e866312c60fec6dd84db1c1521f614e829b1e2e399c331848b07f6389c26d8f04904721a43a587530e9e00e476d8ebd040a4d6c14d8ecd0182388c26dc47b11a1118e2788b051c7e07ae0a38105026657cc3b440a983d6215c24f80a888b70414a0f4447a30e121219bcb0316490cc614d8330837b06f485a4065888e01920bac41b0a5e1a843a0408d9d562f3c76c4065811a01940ba815d13b60cdc22d8463291612148ae902125221794196446382ea0574032915d00ca116c19b808d08bb01f46f4445b82ea0cdc286808d00ca116c231882308ba136a411cd970ee9136e0ae931f09b61a946d5959889b7276c1bb83df0bca279a231c08d1bc1117608992e088b70574286845d1a16136cacc433782ea276c0ae850d00ca0cdc257945701e62c5c22d89310d42566222dc175066e12bc04684171806019428692bd08b640d4b0b8d10866f02340ba89db02ba105c0328055066e03dc9d59373011607c4498821520ad07c6233843509e247a495e85bf03e10cde21a808d02ea1434283806508b64d7c55a8931066d116e1ef84df17510cde72885bf257a492c19b4395862a2d020bac06502ea208c032808d08c60e542788de900fa522c76b90211e26392c5678467196d0e560ba8463011a10d426e84df08b614242fc417588c60194046839510fa14b42618de112da1794b0b8993265605d4040888927b2175c36083670d4235724b6c065011a37a243ec39508c6023490f852d09861a7437c84ed0be20f3401680310066378495d85cd041e27021cac4c3156a023423183951bc21dd695d887d0b990e562618ab50a5e14b4046806508c61dd40bc83351bc24d2cac388a907291dd604680650bca2b8c9a5961e88c702343ba846328ae0204984961e88c71dd40328463104705e41af93e688c71dd420b816109be1374032808d104612b423184530e8215f495e8e028e830fb4648910a8ca732dc72744638852465c26e851f0e8238cc231807d0c3e37d4284848d12be194a411c775082e1374046937323c2118c03e93091bea1afc639477589860234032896d156a24c429784171046264c5719617275611149b98e370eea11e4a2d4ae393de370466f496d882e300ca2b961701e62b8a498c5cd2576478443ec20f2215208e2f284c3156a14bc20b882326e64af441048238bca130c55a8435082e394412892bd096e234497b8c36866f105c64e8336811b0234223c0650ad615a42e685bf1b490bb635f86dd2b9502360328823011a1ca449884c30d7e1b74616872b0ac611dc27680d71b9621f42238acf090a19141768e00888f1b746c184470c7e38da498c52f09861ca435f86dd011a106c0328823185a158c49889e72b324abc6c184d19ac61342498c9ed13d612640d1c5452039023639486bf0dba130c0328823185a158c23b81a313da02344f392bd126102364f6808d13d5253e4fa89f9000a278a498cd111aed02362a2808c9047208c032894f09861ca461686dd0d7e158c49883e72c61253e20b88891b0612e2498d1e1095e2ad495d482380ca130c28f8729185a1cac36e86bf131e11dc2b1878912da0ee44fa8823257a27c468886ab1f1624c41d089ef129e3efa411c48f095e279c8f4862f104627ba4b6c4ed2756035a454c8a92c4225b45744d2f81be06ba074c68f21c100260748008801b03b40064d1382e2344a691c20b21dd07ae07281ea815702ac0be412d82aa04b20afc10f02bd341e3099696999f05148914175823205d229dc42f0a75132621784c8876b18c4942433d867a0ed2663c1d92a8930ee25e93868297052cb694beb8d224c3a1ddc0e50775259634b896492bb18ac4ae49c38d82270a4e0c6c1138121be4fc89e713da15344374b4d980e124c5f049b9810207b24afc9eb13f2151c4f6486f93ce27dc4f6886f13c1227e5678dcc8a0b1a2c08d817488ef35740bc4415890a141424480591371032e04589b717d5019603294b900ca032c6638c3b11a2130c0799457156a105495e895f08fa11dc296816306321a942768b4d2c2e094466f8191113d30ee6ba84c31875032e0658065198f130c6ba8c3b0a5a019418c82d31bc2480c6d593d8819701942618cc72756032c2764cc780ca130c6ba8c3b2c2e2b8a650c467257a09446838e1c993b4bdc25b4c3b985a1ca44c782d306312fee0d0955b022600d2571ce191f1a354472549a38db62b8c2b147d98a1a066a377c5831a1e065c5e7859f87423b0a2bfd195291507c680a94552009)) (q (ReplayFast.packedGroup 6 0x35b447c806881b7019400780b70162106c26c80a709aa135c4ed84fb0a5e130c20d889f221624cc24280c91921029e26a852f09ae106c29f807908ca032c47786c1194a189c38a8607014e10ac3ce80d88197173430f83ec8163130c007841b0162032c25c84af255e2222065c9310a5e13c482b80db05be0c5a058c00f0a5e019426b80b70a1a276c05881eb095e2c5cacc40b189ae0bb449884d509b210d430f80b1095a05d2054c0b5093e02a42cf804d1a5202d4251829d074242046fc40b7801e106c03284d90b5a0d2405b8f5509ae130c26a81c10196522c2a081991a2e1f6410e805d0db61bdc41e83690d160aa412783330b0a4c142eb808103e6083cab89091054218a418c8e7b1a3e0ea2065c4d50a5e135c20d853f08b20fb412780bb0172415c3a085d700e61b040ce819b28b6521c1f280cb06cd0706007850d00ca02dc26a82010272276c02a84d718be14bc261841b1eaa13640e0948b033e12141bb8e8b10be37240fd83130d322f2c1bf81a704c9070626a841b0a7e11241db824f0176090405c81c10196333415d8366822b299c5318005145d02de03280b7001e352420d84d90a5e066c08a91c10ddd096e82b92ba81533af47738df11cee02a47c040b7801e143403284d50402106c08a80b7032e160a05bc00f0a1a019426a82010836045426c91c1016d045626c8dc3087204547738f911be239dc6a6810112521cc446b81eb27f108069a5826105be0b4c3de85f52581045621a811483f7157464787ec83d703cca2b41db9caa3b0c7658eb11d760ff43e741bd831637e2099cdeb1ced04962ae81ae81b7036c75e8df103d63b9a06dc59f074237e40f58ef08187215c09981051cad01a60d794ad0ef20a7403440b78536249205ace111da207ac78640b18a1622a4801901307ea3aac7c88e1b20263c540288320801f019405b800f03b6150437b86db095e515c079808109aa130c26b84171eaa02c428689db0ade53ac12d40b180ca02dc17880c3001e150437b86db095e119ca2b80f301b6135426b841709b23d5427885c703420cd409280b0801f030c03284d50a5e130c26b82f1016e105c26c8f5509e210d48f480b5096e478406d81fb0d8206f40078dd51db63b2c6728ea90ae615bc758400f882e3d54007408d9a3602320dec6c113b6168ca7985fd037a39c20fdc0b700ca0bc429784d5018647a405a88d123c2113c21a84c309ae105c26c8f5509e207ec100850d0272064c6ae817d0e3600ac0f6828b0c96538c6d88c8d1996062c68d4201882e13647aa8200816b10d420b84d91eaa13c423392bd07ae345465080b10a1602d21ebc435082e13647aa81fb0322080641080b59d52003e00780b483f7394472982508187019417880b7082e3d540619457095e036c0798467257a076c03284d50a5e13642df84f103f6173c2858cde83b713548fa85408187019426a84c309ae0bc405b841709b23d5421a91e903b6030c10084770d7e1b042df88a9206d080603280b7082e3d5426c82f109ae10d48f4853f09aa076c061852f040214344ed91e9086a147c1eb95f50b46394c43785fd119e39c2100c0b7082e01947aa84d905e210d426a81db1a2a13c410043d78b7e3942100ce5309b5030e23392bd0185076e468847b03e1049628484792c05030e2df8324816f019405b84d709aa13640ed81250a1a276c1788b910272130c061948b090a08046ae95a0840337b40a68b050aea33dc08088d7065a391a061cb9109e234a4061819106ee02c2061cd291cea34cc6f6814d00762c1444987310aba030a092c06509b21354297852d09ae02dc27882f11bda38fc07f814510ae2f3c3b4875f024a0b043bf948b09e237b471f88570ece1db40a2803b0aea4cac0408d171c7e01348dc820107ae34220edc06509b2130c26b80b703b614342318b910fbe522c3f789930a091fbe6f6814d160a15d467b810111ae358c72347df88c634cc03284d91bda076c05b8d291cea4d7c0a6803b13b62c146b180c30e61118e0ed89db00ca130c26b86f52c621c820edc06509b2135429784c30a5a135c05b8c530fbe522c23189932126141428486c1090a39e2061c1db204d02de03280c313b6136417884f1016d030e1788e3f009a019427887df0a5a14bc26c8ded028a215c5e7876d0ece0bc403284551a1213646f6803b098613c405b85751046142404e80eb01860f5c1028db48fbf0bc471f877f809a01942788d330072135c26a84d91bda051442b80e71a121da43b687670ebe333c16083d703e646e410043d792da1cd2178cc5300c9030e26b8d5d111d01b6028873f00da1f343ef82f0816307ec0588df11ef23dd40618e3483f7387480a90050186393a058cd911d36081405881fb029a374c7498e1f0187129404791d9018507ee02e874320f21cd43ab87d50186129472040b180ba3a5c70581fb1c86053405843259c3a3ab4b5e8e4e8643053414e83ba85e30e9c9b083d883f73a5c0c58e0a83b70814326900b26b61d3c1cc8d0128a23fa41928b04816f34ac6f6814d00762e4421a80b708aa34240ed8f81181e3e4c7bc80ed0aba0f5cacf41db886a2e4407581db204e40542ae846b2489076e21a82050c9a4ea480540b79a5637b40a68d331a5239d40ed80b71f02303c2ae877e83b7409c80a855d0fdd02de102864d2e4a) (q (ReplayFast.packedGroup 6 0x11fc24082a3016d036e395800101b60b0c124845c81b71cac26a81f10a81001e004872b232e0004046800f052e12141f385c3000e036c81b902723421574074801a81b7000424283e70b8616fc71791e90a823d4a065c0090e56465c000808d25fe0024395919700020234233800f069213c40bd84850a160f9c2e180cb01b6257c124854100f902de078805326aa02dc387417587c200d2046c009001e000404684470e5603c406782a70492082c10c910b03ae05d42a08f53188240d20bac429194902360008009001e092404680f1019e16cc0cb94351a461e149aa824b0432442c0eb872b02ea136426e92a31ea601f42918a4882eb208496b81fb100a310478b408d800200240078485043a016420685092af20cd404691970a5e0a8c1c4408d8d4a1c9c38986dd08290026297852d00020024046805302e9023600480010e560d24046824902f61c6c45485f3014b386c0c580a482f70cd484b91370715032e78a85f301630604052ceab09b240ca046c00900021cac007808d0492150422e408d80120004395800f049201b489b808d1ea601f44f6408d8a5e14b426c84d7016202344548d1d03f6393478a88971d550026000852f0a5a032c02980f1001216cc8f982a32d850026000852f0a5a032c64c821103e6014c078817b1a620504395800f03820924004871b033a1434285824b054616a405b864b01490026078827d032e03546e3802d079a150470c9021200235f403e8008838303c40298249194a0a8c0ccc42d01a90366078827d0492070406a40cb801e1cac00080cb049203640cc86a503b62f646d58f5309ba158c291850906ee2f2a0edc0010196003c39580d90a810666297806706ce4264abc8339230e35ac2a093492c2e12ca06cc2490986036435281991ad606846ae813902fa07062168ca483330924036852f0a5a0cd41258ca50c0e598c01181c081b314bc0338367213255e419c8d6b01b1032e000872b0a5e130c296819b0fb2067c02a81db0492032c4ab82a307121b746fa8e72819700040cf87d90e56130c007829706920d9c0cc838309ae3d4c06541db8e5614bc296800f0002070436f83331bea092406c41c184920a8c0369137071106660338d5b06cd032e0cd850b06ee032a0bac2a3216d034e1248b3881631434058959880d301a45a6849917a1029e0538c268197301c5b1862d269d030e5f68c411fe5029e2ae807b9d56062c70d406d8bfe17c45db8460801f000420b894326f210a4007862300da51fca00406d8db6029c139827f0c19003e0618001082e250c036947f0e4e003c9bc842901f20d2403d847b08fa526406985c30e1e553c2df8db480f7105c4a1947f26f210a406580f9091e01ea069c6c122164fb413c82a680f7001c39382970a3e01ec0328911066e05ec1cb8fc281970f9c320848c8187000420b894300da003c9bc842901960682036c001082e4de44a18429018601b439340c38002105c4a180f91a46442c24782970a3e030c06940dba3d216fc9318edb0ca63c5a069d19706d20d2403d40c38002105c4a180f91a46442c00793790852030c065c47b08fa516c33c870e818700042e191e90852119c21a819b04920cd465080c305b6585a061c4d904ee0c9203dc00700ca0cdc5928c87161d0196309807a801f000420b93791286141c286850b001e1b6c34e868b25aa25e428386db0a1a1a2c214850b00ca188c11c836506c65164641819e80cb0194053c36300da0e22007c001082e250c053947f0e4e01549bc8467086a03e41258239049202dca2c80c3001e2532061c001082e4de44a1850b0492092c0ae8055130a084428693ed136a119c21a844b09b216041928277194102de0bd8d711aad029e2858001082e4de44a1842900ca01b41c68001082e250c9bc84290a16019403682490a1a141c0cb848d162e0e2419984130d1501b636e91970e261c3a032c27d20d9003e28684df1b56158a003c62d0c562c7a000c06518a6019400780a7273e105c26c8f55000e00fc278806d000236cc6718cc90a5610040268147197101b600780a7273e019420b8f55000e00fc26a85fb0c0613c4b5784d926b210d469e8db319923614075852b1d36053403640b58ad215ac1289660814f003c20d910c80d3127c5a6400f80ca314c034800f00ca029c26b84d5016e02d436080ca816b01940078069014e135c26a80b70986106c7aa84d909e202d205bd32b010209541278585257502d626b8d5d09aa027421a934702fa566c69680fd022632ec6728d951af203aca0f804d028e0ff43b4876d0f9a44fc1e081f30ae24aea053c065001e135c26a85b700ca135c007852f098601a420d86c11aba029c2a086db0dee046cb01817d0c02190401080a3095e1c52053c06509aa136429f80a706ce498449840a98bea181c22f406980ca314c032800f00d202a426a84d708363d5405b80b501861bdc12785848187150403240b5a6961dd444f40a980ca135429784d7001e106c0348f55016e13641a484f10a7e116406580a9049e02ec05c905713aa32443a080d30bae4d2c73d8d351a2e07cc68f82d503b61cd43b380c310ae343a058c8a91b6102a64ed82ed249a4c7c1bb88a915d22b9c5728add0c5a1aa489c4069801e3524032800f016e02c426c80a709aa13c406d91c11a3e34a46c880b50152) (ReplayFast.packedGroup 6 0x10b4137842d0aaa1b7c390829326da482c1538973082909be857801b0d1e5c7443988250aaa10a494089c70dbe147c137895129ce1164897822d213e10549738aa284df147c2a084d7099a13643078d5d0d4e1b245e685ad23d2222a12dc26f04b50b7e16f8413183a128c62a44138d521a3c96d904910da207481e929f18550b7e60f8c5d18624b6c25e93a484df006c11c868f06aa0b7a12dc01b04b609bc21690af00c21a3cb8e886d207a439413b426f8e4240ca12dc72100364db42a084d904b6104c2f78575085a42bc03090592576222c2de857904de36cc6da857288271c8400d851f02ca104c20b8f55014a42bcb6480608827096c2a084290e42006c149936d225e136c153851b08262e441b3841b20b2175a28dc061082a0db428d459f922a522a28dd0af00c21054347859e84b713642a0872105264db42aa851b21da01ec2098249049e096c5c84603831a5a3a2fbd02109b2309a2fac53f14f25b6c52445f39d1a060477f45efac4a0d9c29d443981ae1bd436343918722060421c45e3967a2dcc2e7c29b18d117361b192ee8b8f2eac5cc918f175d170e34b94aa8b8318b496945b786c62eea251c6b30c5a376c38284a3185d16ce8f48bb48b53153c600459f844623da2c5c6db0a7e02f4a458029039e1c7449f4585849203d49e3932a8b071c9c88f94572656150440c8523ac2e1374291458191fe3f222bacc8f1e29158e2b18c788ae7482c20a4569a35e2a1a058c72701623c52282d11f0a0a15a421643a987523f722b7c18d1d5515a614d84148ac7063c0c68dce8a7739ac746852b89b23f7226dca8b1832315c21684da8a37155460c8c5718aa30acb3786b3227108d634482348a0b15047c644fb869a2ee226dcbb91856418c5a244d18d3a4b0a259cbed1f91128e30992ea88c7118c7cc83a11ecd11fe20792f3192111de1b8836b156108d64d68346815b08d405644658c0a212c12b4463873e0e747af446188a22334845445d98363da41c98f70887310e4770839d1dbd10e61cf95da808729ac5458a49008629e2216d18118ad105664d8b4a88271c847ef440d821a00d21f6c5bd12910f5e8bc9306878f188444e4261842209842de87a08787082c00d43c18cfa139210ec32d04390ede0c78e18875306347534395971a29ca1a9cb59144a2a9c1a98a3a83f71fc428d409581065b1a034c06903f5024e04a80930bdd090e51f824315550e2e34886ca866f01a462b43218642156c2ae90168667021cb5b4325845600d2190d01d0abe40a218bc55f1f6d0bc6815855b20650b6e1a782da85db1c947ee42df97562efc6a18bae85b70d34547406180c22efa11cc23917790b56b4d966085870b0c55242d3954a069c5e440a981521194b0142c3878e28ea151cf151c36061c755427d8172333213bc1a7177d09cea45809d17f5099637d8a8084c331240028bb4848700145574239800a317210ecc7f149d084662b80051771082e5488201800a28d20fdcbe90922302a0f8c1f11cc6060c6e741f1831606046f141db98aa5b245dc41d79d9a3b6c2c58eba83831c947a941bda2a2532a0bdc17d033505460298059090905061c1871a81d32ec48d58b3e81b31ba463386e6819b068419a819a819758bc1b7854716f6199443f85350e6e0542061c36d2add030687c86e710da449c81e87c6816b0d945be40a78e7a5bd2046c87f16f5001e2a38afe8003000400381cf0bf6003e3959136800f15a42b587292cc231040d480b48003003c00380cb011a06f4065808d0002001c34e852f098614b436d800f0de61ca435f853b28fe263c2b182490ce21e2495180d7079a029c17684d0814f0874121814121a50236000800f0a5a032c297808d01d2014c151408d81960004003852d0d3a1bdc26a80c1257a47d412486f509b2003c1b180a702f22d7404640a78a5e0004003836304921bd4007852d0d3a1bdc26a80c101964af426c91f5232e0334284850d090a4c5406180a710410336000800706c6032c36d852d0d3a1bdc26a80c1257a1bd48cb91f50492136400780d919660334a2d85e3032e05ea06cd19701b106f68ca869d098614b437c89d70be217dc4d18509090505ee0468d1d03f620146208bed1e0102361288e511d660232074c48500b20a8a06cc389088d034e0de8e808197036400080d3000e1b6c07486bf1bea032c34e84c3131e1e24296836506c6090c6e384ce81b3001c34e84c301d2263c00085c303920ccc31f80cb0db61afc6fa878901a60d943878c932b01034e00386db01d21afc6fa80cb0d3a130c4c787891bf60004297852d001e0f0c31180d3156a1704124871f29ba035c230833301b210b44db82a3070e066c28595f504a235dc40340e98196001c34e80db8e521022065c0070d3a14bc261852d001e000437b853f0dea136426a8249018247d406586bf0e36263c121836510763a5406d8d1d06260e5463840dba4960cb41288e0f1b723c2c74e80e51d49032e00384d5000214b434e86f7018247d429f824909b21bd4007829701960c4c03487810c5a1aa42de93970d220e5c30893be819740946138d1a818353741218584816f2be45d2408da04e384474f818b04a10026a5f93250181001e000852f0a5a001c029808d00120a8c90a400980120004297852d000e0504078805301961cac046800f01b6)))) (q (q (ReplayFast.packedGroup 6 0x203413b4523975e30ac2668b3c89f70d2427d834d174a4f1c2e38b99014b0294405450582ce0db411195af20ee1edc2ef842318020a6c1da438b897a0e2c3db880b2b5e45fc5d2438b8d5a1414404880f104a4544ad78bb9174a02945cc853f07164f1a282c4bd231213bc27b438b8a0a5b641c58b57038a2ed2282c5ad0b7a16ca27bcba518022f2c92a853f266a2d8a266c2af08870c4438544279756305c08b8b3688135c6427b426985561e320ddc06104d20e0c00d81bb1832315461583b718961024abd8b7c8813159c36984bd124e59c20ddc06104d20e0c20481bb189e55ec00d85b50ace30bc36b8c1d097a26445c041bb8812006c030826907064874309868f037655ec26641bb92d221d4439882f104a06ec221440980c209a41dbc3832ca10cae35d81e306e2453c195436f99a21502179c309209d09a60308269177a58e41798b49070a487461781670812109a179c01b18aa45ccb748c4e84d3018413483852c72006c1db86130d1e0dbc372887510e620bc412850517562ebc25e81c91472163c17995b88a0b487400d96510a09146e372886d224e059c29c85370bda19ac33445058c261a3c372886d20d621d44178873082a110cb35880084d30184b1c801b0d1e09a45dc8b290c261b9443a882f2dd2599c51c426980361a3c1348c19076e30ac25e86ad06d24c2a134c01b0d1e184c372886d224e41ac15782688887184c3478415182e5b545ff4427884e110a134c4f702ce46ac3348b370bda09a227bd1ab167913365b58b732daa2d8a251c627267e117a213c4cd183910962518baa86df1b4c36c8bbc85b720940ddc5b52525029e213842502d901860dd8061152229ac545862d05b601840538a8b152218b40dd8a6b143e0c9c53c86b30e0a21fc25e86d513162a1c2fa95fe837701841e140a78376029c0308a9114d62a2c31682db94f2221cabe41bb80c228d40538a8f14d62a441938a7905b60dbc3329135231e21fc524873720b215a2053c061151e287c34b8061152229ac6a18a7880c30184a0084f680c3029c62e84f7183e018436f822d0c4e06ec5c189cb06be54f46248b4b1862185c34a835b0dca21d44368837224e13bc603909f18ae544462841bb89ee189c030822d014e307c36f8c310d7612f462e835d18ae184c0dd8941213e59f227bc06104b6029c021806118622f8460f854118ba12f462b86150e4e369c815835b24d23f74436835f224e2e0c8c784f71281110e60e8c2f104e3012053c06104b6018402180a72af655f41af836906fe05940c987270b821ad486a887f0e6e110c60c93931839110e0ed835b1692212461741db9fb23b1427c8fde814f583c05381db183a2dac1b985c283b7583c35a872700c21b7c0ed89c906fe110a053cc552302029c61544438886482c2aa9120888715041b98fee83b717040ed8551227231545c085cf1691076e2e085e31855029630a87dc80c3076c0528bbf00c22eac3598bb90c5a1c1443f90f72802171a0edc1db000a006a216d26109c21a8a20acc0d18521e2c5fa4277967a2cdc59a8167104d02960ed80a50035082e2da8d0c83b709dc00d41bb98ba06ec603404380860104545804303b6082c20a83830b99105610581730086076c1c1936d0392110c34e8363045a55ec92e8625278e4fac67984d5293d082e02181db0416010460c8c2b097a2ee40b386d926da006c27d936b2b520c443da8ee919d6249c05a420b82ca010c020801b0a3e30645dc86ad04160da41c28b4509f62f1c15783110f6a045c3d58825085a312a105c04300822ee460c801b09f6384c2e48505180219140e4820b189610545a24505985612f45dc816509bb108c2a7853d0813203c8a895b283b7010c0ed8383081208b41a3867f2c851026021816503b60e0c20444db8e6e4b6a266c4cd185d1026020801b18aa30ac347835b08124b6a0edc0430082006c28f81da899b153c60244a3975e153c5d2445986e22ca2216c2fd03ba56342d68658882b0c4408b44098082306425e801b0d5a147c439886d104a449cab98bdd0392110c62591e928461b221dbcbb3183231545dc8c2b0d1e0d5415784bd0392312cac895be84df0edc7ee420b819e2fecb2e89db188902c61b98276814b00145d58bbd12c22eba021c0b1014a2a440218363003602941054043a78e010a052c0a50162096e34e9504814b02c434e80a506921bf405880a50692096c9e3869d052613641374261830a0634732425b816202941a493c705264db4995825b00361fcc95d826084b70a4c05880a506924f1c26c87290c050296052825a85bf381c77e425b81621a74394853b081246544c686db05264db426c86f70aea15542b682df04b61924ab8426f8d8e522c2c5815d0335029605882930e524654995898d014a2064291825b8e5246544c6801b09aa13642fb82a11bee2da418a8df91d0225547d440b1803602c45488a6b151e258453c40b184b602c41378413aafa583a137c0b106924a04149872104b64db40b881732c1e54f411682a70a0a4214313936b03a209744ad899d2d42137426c8cfa81630a4c390936d04de02c42aa841300fa1794b5084dd02c227142cf848488270a4c390825b016215549b6854109b210a416f912f089e335216fc42d054e256420a426f8036059416f928105261c8412d8583138e) (q (ReplayFast.packedGroup 6 0x173c35f86dd09861a741c885e307be145c9f38351033633e44d545e387221cac34e85cf09861afc6ba898f0bc63a54302c6bf1bf61b7438f85f1190a34e438045e38632178a1c8c5cf09861afc1c8860387be0e6626c851687231cac34e85cf09861afc36e839907060e442c2c1cf19090e461cc87130e5614fc37886f506321b7421c83910ad703d40e7957087331cac18c85690a7e12bc37a83571b0e0c4c18a8f950ad60e642c28f588ad3173c35f85688c03100c02f45f58bea2d7a2fbc40b096d133e34e93c70fe6133a2facb41254117be1888b668bdb08ec84545e3861239f22b4c19f19f215a20c3ce811de2061c6fc45dfa07a5bd22ebc34d06b62d6a2e7c1a90085171e75a945c8b87152424c96a28b8312bc7e945b38b6a59e486f8d068b3f12640f0437b8abe3f4a0dec37b037a55ba2c7c4af0a82407216dc38305b516368d5914d25b5162e25e85431275160e3498c128ae700145d8456d8796415c1278d808ad7541c6f94569833a0f7c21c44098b6a0c441b884088aa30c442a845238a460c445bb455186e20e8a2a7c68f0d2e2dba29ec621271114de1b98fc88a470c549ff42918c860a42282c3572db913ee18c8fbc89ef585c9f3807c89e7486cadc44ddabb2579a249d3371b8d01de0b3807688b338140c18efe8887348c10c958c884f522c99584270909031e0639539084f01140cd44258cfa13aa055c19b021a02aa03bc36b00ed1056111836d1bad104e34786c887df056c9a043e38c5616d42c7858d03ba0f3c36240c38f6e030a1dbc6ad0d1e4aac18896c920e20abc1b587a92d950e2e85183ee83770ab442740a58c4e23ca030c061008629ac05281bb146a0e0c4ef867f2bfa0184052804314d606ec51a831d870648720ddc6bb037629e425e801b06220dac15786d90dba2a2c0e78625063a2a242b385b5251613ec5038a1f070a105218ec01b15160c441b582af0c8a230436e86bd2c0e281c1118631053649543859541143e0d240ee8cc70b56543448483e3135208bc4dd41bb855e2a3c00d96c90d1e0dac83892ab09e61ea438b40a5808629ac03081bb14b629e42a7842315160c740528a89003620b463e832b8a7e4972052ca790a9e18fc35e80a524b90c765458a5b14f2153c21184bd151e0edc544801b0f161a3c41590f70e6e14f4b8e8165082506ee0218a5b14d62a2c0dd8a8900361e2c41590f709de29e20ddc043151628d4030863f0d7a0e2c1c28a070376018435e863f0086296c535801b2bd2287c53c93350a9e02920ddc0b5151d029629f84ef014a292205ac36d0cc1010e03081bb00860e0c05a82db93be19fcafe40b580c206ec0218383228e01840dd8043016a0d8c89440b585b601840dd804324ba0e0c37a853f016a2c7400d8601215a0cfc18c82a9063a306460b8b37233e2daa18ec311095e0c745a28c010656312a18ec311063a153c7d18fb106e2320218ecb3517fe467c5b142db80c256dc02140b598562cf414d837100360c445fa84af17aa124c7cf94f11ed5010e0dd80610dba02d418e801b008630645d58c17069a0c4460684272b660e140e787b5082a0b6c5b5404380c206ec18e801b016a1b740218bb9147216d42b38baf0dae12f44c88b57084a0e14b03867b082910962da831108b22ca4204d28b0cbe5552021c061063a06ec00d80b50dba010c36c84250ace102461582af06d656cc25e81670f6a01dc493928917ba2df4348853f278e0714621440980c21b740dd80b5063a006c21286af0c5616d420483852c0e19ec26e8167055e0dac18895b30f6e1ed43dc882f0f562094406844289bb033c188920b255210545ea829716e6185434993be881316d41a684f70812059c3db87b50f7220bc3d58825101a0abc1b5831108871c5c61d8658884b0d346258c29097a059c1b5850500ee073c9058bda882b1894508920b04520d94218950b20fe33ca18ec0b503760c7460c8bab182e30340b3801b069a56cc1b58311128a1ed48358427182a0b6c3df822916d60e8c1b29686863b02d40dd84150dae12f418e8bb914722e9421285670846006c2da882d18ea264429f933516ad0c760dd80b5082a12f40b3801b0d5e0d34221831d09ba300218ec56702ce12f436b85b509f60c741a6816716c60dac4a2807717fa41645e54443897a2ffcad4854f084658aa18ec54f08460c7220acbaf185630a4157801b082a16d4419882f0f5e218c1b583110e2e110c27c86588a0b13345a144fb8d264eda221c6ad185630a45fa84150b6a0f4c418882f22aa218c3a396d917aa33d45b9431d8a7a460c3c54277908a559a05ac0b518322eac030834d055e07241c28b370886006a05ac061037648ac35e863f0ad61b7413b81c92c0e006c1b484f7097a02d45dc8b2906220a6c18e83a306920d5cb088185278e2e643128cc70c2a55cc4849509101626a410f83b4863b006c5948bb90d7a18fc3e287c3106e2094134891b16ae4cd46638bb50a7e434cb6b8b98816b006c27b834d02ce10243da87b920d620343df9573063a2f7413480b5278d0c7600d831d166209a49e38365164d0c7600d829b063913de5d7834d0a4509de03081bb0d7a18fc021838b06d20e1400d8277084a0d3429184bd0a9e059c59a8077062213da1c5c1c900c109de27d8523097a09dc5948311071509de20485050f72) (ReplayFast.packedGroup 6 0xd3c065440d8096213217fc6af05fd0b5630a8cbe8017002c3f44027804e2762100c2010035073e3688da9039e502439582d509b236bc6d98d9f0ab65a6a16ac6d128120b542068c8b28550b5616a8daf0aba364a212cacb13ee0d3c4f1440d8d0a19cca1c43eb80ea01bc25c436f86d631d20f4d337139a07a2058c0b100350d0e9728cce86771a3c2d943378d060464b3142ed86e22ada16fc01102f10a8e2f98e6b0c090a3e2288e48850323f42bc890c84e70204042941a84970004020419d866e063c0c28dde8243048422c41998cde10920c3c9990c05034e31384ad25461384b0540c78f6205cc01a40698d524ee4366401186320044063919500d2451c2e385cf0e36034c0ce81870b92384c1398198830f031c2e7871b0022067c2bf8186833b556c1ef84e1033a5c442648e130819034e034955b018e00448a3862521ae07bc151824905021a8c03383df0b92384c0868d60815700ec01f8e9280d3004431280c700d20d8c86b40698022073c36d80c70b9e01a48cb93150712284490582290c92031c2e7919700221b6c261869d21ce0a8c05585d723761a8c0698e13051e26e499540ab87be02aa034c011039e092c03442818502148a151cfc303522c52140cb150a8a13b2125c5cf018e1afc00886db0986171c8ca869d190a17bc25791bb0aea37242ae8b1480d30e2411480c70022073c31286db232a092c0c985c929c2183414384af00d239ea125c0c704960f7c8dd85630ae9092e00880c7033641742bf91f90bae019a090c185031e379a033cef1030637e2008c121002209242e780c706ce050403383df0d46175c03d41218b9e031c033828102820f7c090824b0ce90a0616f812180ce0f7c00880c70d4617cc30783a9162a539c329406780ce004406385cf02420d9c0a08249033301ec2eb80d28243019c68f8011018e173c2788121232e1a8c330824501ea0664125c5d70add06661d486610be63b147468f2329ce32c4026885703fe3f547e5876d027303b4a5d412180ce031c1d480670022031c2e7813902821a8c090960f0bc615ba09cc06700220b7c090c0c70b9e13c435186610be63b14746824501ea539c42b8f23235a06643298fd50eda2d8c24b849b0291019e2e7801102720d9c0668249049603c4033812105020dfcb2e406780ce031c2e784f700fa15a4abc833a850303c402984d90bde048428a867b0d820a040b583eb06dd04e62e78011018e04e48cb82a305da3f041a18b1527ce0bc2151c5cf018e04e48cb84c3255e13642f785150ce219fc33d82df2c1e411c0ef854106fe11e48844139818e12a415185cf09861afc28b93e7027112a62e78011018e13642f7867f0ce20b7cb07904703be0dfc9ab4343845a0d0c1a28785057a04ba151c6991f81061e06382a30bae061a0ccc66107523a342f98ec510ae4cac65894e70eda10d47e586531faa1f6c1fe80ed09510486125824909b217bc28a86c1024213840cc85408ce319c47ce46a38cea034c1248f9c85db0d9c16f82ec8d33158c8194675831a3a02008c011018e1a6433a4011818e173c00886bf232e05041b382df027217bc2f94011818e00445c98b150a46151c8fc4011818e173c2788ef1030606046fc8e811f8200441ef84d91f6a3b0c0ef8cb51f751a66abc81ee8ceb031c68246719fbe3f642ad8b148cd3539c330cea30c1d194e330818d0ca63f7a330cc891d55194e2ae8fd48c53130c20584110a2619bc6614605830a399a301c3cb0d4213aa189d15b025d06267538f1303123f72034c31300d2001463a447988f2192a2fdcd03030632322fac6db039e17b607a85ec8bdf130c30145ed8bda55c219dd55b07be04349f381a12e22130c4cb85150a2e05f433f833b265e130c61984e5263a145217acd6f05ea3b021ecc3a707ea514c1ec40f781ee2f022f1cb930a9a13b22ebc5231726151c58a459b8876458a28cc4c30a310dee7e8855b06f5161668989a4892312440c5417582a205d4242456b8cde19d428945698cde19d428b414b809a052a2b1c52309da154c5c944ed861217ba267c0f3099d11fe23f859b11110e461c88c76866f0cdc77b43eb806600bc1f58087025d0666b05819908bd133e23d85f6892315742b144899de60604741442786e61ad48be90d0831731b40c54337830637fa063c0c70e51062e0c58e8480d301a419b4391830a063472f418b831637f21a8c4911fa2156c7e942df86ae175a09cc5cf09861afc36e868707be066c28b8cf909be24e41a840c78e56173c1c886bf0dba130c34e8139018e0f7c28b81cf06a1031e2e786dd0d7e277c261869d21ce191488e8d7511ba13b464284cf01ae09049d58457018e109a130c26105bd04e6395869d0b9e130c1c886bf13be1b7430185850a7e1bc437a869d0b9e130c35f839113be191436e84390ad650e4a4581cf03361224345813928f64d42274c4c3127a578a1c8c3910b9e1afc36e84c30e561a7427483df28b6145c26c8351170a31946d244e98e561a742e784c307221afc36e85690706178c27488dd09da133c00081a916f9178e2b4871307061cac18c869d0722173c35f86dd0dea1bc429f84af0bea178c21c81932c06516c5c28c651b1d178e2fa84af0ad6351a2b4c72b06321a742e786bf09860e4438f85690bf6181437a853f095e17d46c343918e56))) (q (ReplayFast.packedGroup 6 0x13e21a8f79008a114422a8f811eea054c076804e83cb3de42358f90809f07cc4874045810a02040448f63132a084c10d8f391e3a3e4c0d9804503ca09ac7c084011ef2013c21a8f8d08aa3dd46ee83a7077a1f443e587910faa41eca30826308ce50cc280404f9f02086c0f282131e3a02040448085132a3ce47c681f301024cac773804f02aa053421bd35d1f0d013e076803d009e1cd43a994b70fbd10067b1826b1f0203b410d804503ca084c78e803d0102022404289951e72013c0f984010e7e1e0c7c6866326563b9c3e184e1086d1f0e7c98f1d23ba3dd2331cf630426086c0228f8d1f26198c22a97008cc73d8c10d804503ca084c78e803d0102022404289951e72013c1358f8101da07cc200873f0f0636f41608011295a10162ae8f908803051c0aa814d1d7a3e1ca428e7684d7011404487c283cb3e4c20284011f024eac7ba40459ec6063c0228f90831f37c409991bd031e51ac7b440459ec637c407282131e3a00f40408089010a265479c804f04363e4c0f9826b1f0e011420091db1ee901160f98f6304363e4c0408089010a265479c804f04263c7401e8df101ca09ac7c3804503ca1cfc8b88f8d0f1e3b9c0c984d91d7a198c73b478fa8a237c2022cf7106e20112135c155080e156ca5640459ee202040448085132a3ce402282fb1d7901160f98081011202144ca821b04263c7479c81b3007a37c47b8826b1c6a06448de804503cb05540a68f87100239da022c1f30102022404289950436084c78e8f39036600f47b8826b1c6a06447738f9101ca3e4c022877b0e9e06bc434855b0aba10d47c394571f010116027878f0e864d6c0f284071ef2161c0228f8684d7039479c804f1f26023c13594650eae1e3c0f282fb0b0e374475e80451f0e0554b524805858200421ebc0df07ae34ba400c4d91f191fc64e28f788fdf13847ba47ed8e5a51e471a843529151fa608d95a08fbf522c71a47dd81da037c7c0801d1c691f666a092910c1a04ca3e7c147029a3af49488e768f8f183471a47c39eaa3e323dfc55f1f711ee62ae855b1f591e5e3bc875f26791036047804b01ca00e420694ac8d9b106c045821b2d7d1a7e31b81e30f2d16be2da85af178917b612685ec86870d0c42b465b80aa471214fc4c30d3a1a8a0d2c01b140e248c490891d0cb6018423487bf10b613c4594834d06d61abc03b831107461974366829d053e0694428465ba0d6248c23495b31651120e2468ca309050cc625a8a8b06622a22234c38300221a7c02140c3869e088c234865b0cbe24bc061469f8d7e1a7a3d7c6452c1a018239ec3550e791d162b0881b102e20dc87b89d12bcd0fb61f687448f4b09a43e1458d869e163235dcbd3035229120ddc6ab037513ee50784b5034e27f225aca0f09f6280c35d89fd055e281c36c84b50a424a6c506885d0082281425e85431b3113ee35f84fb141a51245008a07140a15144fe836b09323f9c257871b0f6e1caa27dca0f141a281450387b909f6151450083690d7e27f415784b506221cac26186250f6e27fc3d284210f5e1c5c098945b255e0f3c2798a0a8f5f185425a87ad0f5e1f94433843d2776246c1dc85ad23ee28223dcd193140d13ee5078a0d0e261b74188872b09861a7431286a30f6e1e9427d86f50f720b643e392f729e21bc412b47c79f62118c3ded35526f11ee64fe89fb06322c3227dd33509f51ede26186bf278e14fc1b2824b27ae44723d8c61313011e8615085408d131a2426990a68f3b0d3463a47958c5e20e23c6c6b50d7629da3c4c693062a0dcc0344325845e0c923c0c36b14811dfe35295268eeb267cb7b80348e8f038c02584148e831abc96347318dae2a945288a9f0536108430a87948e4b28ec51e840914711c860d38a2680b716b42da805a8aff15fc5164715944e0dcc968470f863e256a334c66905451c064fa83b713d11bee2048a5e8df3130caf141cf939629ea07bc1cf01ed0cde0e783368bdb073c2f643ef839e0fba37bc1cf23f5128e0e784a288c3073c23046f3839e212a054c1cf01511bc60e795708ddf073c71b46ed839e4d02129c1cf04a51b560e7933e827b073c09e46d1839e580a365c1cf19a10a160e78284836f073c0db46c5839e598a0dfc1cf037d115e0e784568cdb073c3364237839e08da351c1cf131d1a660e7959a8d17073c8844685839e538a33dc1cf226119d60e7920a8ce7073c4ab409f839e027a338c1cf28b109d60e782748237073c08d450f839e143a329c1cf258118a60e792d48c1f073c484460d839e49ca302c1cf1069180e0e7908a867b073c19e4111839e04422f9c1cf21b517be0e7860c8bc7073c34545d7839e191488445cfae0600422b1c5631549171e61a89cb16e9146e1aa851a8b67184c30d8a4e8aff0014528457986f231ea274c1c928fe13a22bad205163515cead684ee818f4fac063456f8e2e5ca494d45638ae630fa276cbc921f62e9a250c68f2cf221cc4128875106e184c4a8896712ba55dcadc804f03ee128427644f389e6148e35584a889ef19dc33f85ef1d2113b60ab86008993441c37644a98c5659920ddc5670b6a06ea24dc3852a3d125e4f0835913ed11669308094888718b431c8a6087e3020422141bd8c7606f21c5c3f10715009e016802681a702ec0694183882e18a206ec183264d005e06e80168197) (q (ReplayFast.packedGroup 6 0x3e4427c8caf031e00f47b1400b808a3e1c0058f810abe012a005c0171c6a002c0228f8700723af427e8f79012e04d2025c04b0017005c71a948b00161dc4401876d008a3e1c01c8ebd028e01347c68f9101ba156c03585268017005c71a80ef008a3e1c01c8ebd0016013c14c885708b63dc417b82fb01fa39dc7738f39240242245ef85dc809f01147c380391d7a005c71a81951dce04b47c84045808a4cb400b8e35001600740b081631ec607bc73b80171c6a0654773885f1f223e340278135086a11446f88869010a1d3a027c0391d7a3de427f88572e261da416282c722e23da40738f1c808b00e475e80171c6a002c0448f81003a05840b18e77008a133c42b804f1ef1011673b8f63002e38d43b3877701360394022409b80723af400b8e35072e138c7b881951dcd022601c8ebd028e005c71a800b01da200473b8f91011206547b883971ec6058c04d88570eda1d9c3ed8777035e04cc07787ed0fe1026e01c8ebd100239dc076814709e2010c3cb81ae811300e475e88011cee03fc076885f1a8900e601c8e7710023e1c00b8e351f22156c01c8e77032e3dc40cb819100c20f7c38d957d016101166f8809b288e3e3201cc0171c6a047c01c80ed01ca3e046f8809b111a002c0ae87dc807300e400b8e3503223b9c0c0814d1f22065c00581af03de156c2ae815b1f0e00747c04039802e38d40c88ee711721de200bc01709e200e477380891f1a136473b814d008a037c7c880b71d7a215c3b4876722e21ddc0d7855d013902de04480391dce002c0c9936b03dd005e7c8806100723b9c0448f8d008a15747c094e71be2005c23384710a9215347bc8a77249608f2044cf911f0e0554022855b1a5e1dec3fe80b70806022205bc0451f0e05542ad8d2f0ef245c401c8ee71f1a037c04ecf8129ce59246f840898a4e012e2788060808b00e47738f8d008a3af40c98f711f22012c7c3855b008613c402f8f8129ce063c0f7405f8ab6055423784030a4e1fe43fe88112642155a025c0391dce011475e8f9103263dc402a80110d4a3e3405f84d91cee04cc0c694e71ed23e042ae846f00861434283871b088e34e405b404580221a947c680391dce037c05f8d41026200f47b1818f013a539c7c080451f0e136473b818d1ed23e44066872d0aba1a647bc85090085011601c8ee71f1a00f47b1818f29ce3e040a380110d4a002c2af8403008613c429387f90ece215c73b908928d63364980403d860e04c40088f8d0016350417c82f71e7200f409981e905060a1c30187a0807b3e447c684d91f0e156c0218515003611fc8ea4039817e05940cd8039020a037c7c68f910216056426c84e11f0e3dd409f855b07fe13c46574039820a037c0258f8d0072022402284d909c23c747b180431f0e054c7ba803d03fe13c41ff805e820b059473b885f029a040408288d71f2104164948e76810b021473b40e7849e1e3a044c011030a0b847b440858ec224a2022c4d9201a3e4201cc1650022217c0c282e51ed1003600884fa8017086c01c8e77008a002c7c38157001a3b9c0c981951d7a3e447c68e3509f2156c06f804910ae3e043b394e70eee04cc0d7403980163e1c0068ee703e6086c0c981951d7a3e447c68e3509f2156c27080df1eea0ffc0a5400b810a02247c684d91cee002c75e8531179e00b6278801105820d0a005c00d1dce002c08990b2801b00e4016800d012f11447c6400d9f024cb40738e3500ba01140a98039005a05940f9806109e200347c6885f08aa037426c87ff1f0e3dcc293400d812e00347c840e7808a00e4016800b060e350408280e7286612043778d04820b11247c640e7808a0c1c6a08605051207ba06ec45108aa3e0409c8f74807300b421a8165008a0c1c6f88091007246f40a988690e9a1d3c3a5876b0ee607bc0cb8ebd1f220414a0f854302dd00e671a805d1be200b421a800b008a07cc040815301ba1d341dd8467092a17dc7c0402d82ca002c0228081011200e402e8e3502a600b42588c0308ce37c48de94931f220f5c3aa855b1f1a3e1c26c81e4805b037c0a9816503e602040448f8101ce05240168467260e1d5c3a1803b007e3e343f78e76829337c48de840c805b3e040a98097017a00b41f484f102923af42858f911f0e077ca33917b0a4d052606f8105283e1db41ce81490eb23da2073c3fd08063dd48ed8f868073002c09a8f81008a07cc202948b02ca46f40a981351be2039c01c8f810e9a22fca56849d1515079673b81011e61053e02881f30102022489f83f709723e02027c4ff1f21002e1098ee7009e3de4022830703e60204044800b1be246f47c6814f1c6a09ac7c083f7296a079475e426b8112020402784b8829f039401c815304d6053c7c0426b87ee10320a7c0510962119c98387570e8625ec1de400b9f1a01140a9804f1ef207cc0448f55291615047c08e35029e0fdc280800a829f013c7bc8051008a07cc0448f5529160a847c08d17002209cc1fb814f1ced084e7c68213009e3de4040932b04d50ef61fa8f8705df13547ba426b9be23e4407280391d7a01140f984ff0436065471a847129261d5c3b5897b10ae10da10dc045060e07ba109c045060e0bba0f2c19703dd013e7c6804f1be210d47bc804503e6054c07281e51f02112c4878f7483cb039401c8f7900a20fdc0f284052ac9) (ReplayFast.packedGroup 6 0x226a100c22904b2097c13f85ec83df226c0f788ab0692079446f807100de01cc03a836511460c244bb81e924560e14465811709f507be0f2836311bd07a6aad889a83cb226c0f288d30dc207a427d8723001507a60f488ab1176234c30981e511ce015c43590fb116507a646981e511ce21ec43f873726a6229c3d98883106e184c0378021069e25bc8a588c7043e18842d081d920b216b405e95d10ca1079646988db2456232c0f2840909f5079646d922b119618ac02b80530c8e08a4b468295052e0e04105834f1155077e02b80530c8e31bc0ef889a801701bc03982630536002a0efc07100de014c02a807300ea00640cd41af8c5e53ba0c7c54522fd044e8eb926d09ce144c35081ca81931ae43e9401da57a106c885820f0d821904ae384c3255e0574045801d090a54e40648932803b130c957815d257a1b0432095c70836442c107808b095a007495d9359162e1a8421784310bc618a408980350576439a0c0c37106d62cb20bfc311061202520b7c5210a8612f42c18d4f125905ae35e8d2082c73dfc7c285591f1d056e2f18113056e5baa0acc37109f5055e37a81aa82a3420c241414f998e0d94307414b8986135428b41498a3e1962007c00f0e562cea007c00f029202dc62a4149816e003c0d48aa6801f05240a5800e819b18dc066400f863a02dc5d88b9d0c8a28ec1ad814f17ca003c5d6414f816e0c745dc414b863a02dc0a4814b14764164008414b863a02dc0a48b2b17862a94395951719e1052605b81490b1a2a920a4c0b7141a2cfc048c36b055e0d3cad981670121039e21480e6827f0abc1a786130d1e0edc95592370f5221749dd85c50add04e61a7870b0746197c3a487c082670e1427d412d87e20a9a089c6a5136e178a085c627045617ba083c54109c90416029805902a24c341f54101893e108418740e78c4e17ba05bd707016d037635c829b23621a7c86485e104ed0346a7d881f126d033635c81e30b21026e1c2809a816f1cac8cb806081634d4c1348872814721c42c1409b87c6432442280cf013655dc10f96f0813b187caab409b8ace18ac2da83e31056432418d8845083a42ea04bc4dd288502565618011144d024691a865d0371023e28a85690986577c91640898a9627ca042c9f5062a278203bd10b257a0254648406b8076011403580770282492c89b95f1146a17c4198834921ad01de035869d1522417c100406b80961ca202fc0cf06fe05ac9f580c707c2349a025c04b008a4f1c545801b00c257c414f84fb00be28d403183830f5e0c6458a8c7d095e0dc47cf405f80c257c427d829f0db657a450f82d905720adc2048a890c4a18fc4e1809f045e097a025c363146a011437a8061266a287c54587292be213ec58a925480930d8483e86252af655f48da833c808b2c2c4f688fb00920114312836320fa006c34e90d7187244a455b82ed0536102458481c9067a55f456087a50a0901160248b0b13da2c3c1ad861324d221b443c903d0e7621ec5888045156e0a6c2a8801a80932c2c4f68ac7069a012458896231842308a024cac7161627b400d8049161e012c27887b715a62bec027c2af06d656cc03b87b50cba13043d5882527764a6c38b85c52309012e5638049161e1a743128b0b003627b41a68aed15f63084ad984bd128a1ed403b8b0715a641649c48ac0809327b41a68b0b0036133455b86e1076e1cac8f78aec808b1cac89d403d86323e8a01dc06113d900e633783c0802f1d94091401580e201cc18f400b854e00267c680151f0e136473b80091f0200ec6f880e50072002c3e784d51eea10ec20285d28013005c77380151f0e002c004935f1d79002600a8f870012341420b80391f1a136473b8163179d002600a8f871f1a136473b841700722f3c7c6803d0072002c00b8ee713ca113c00a8f87082e00ec6f88d4100fe058c0f78335001238d405188c908fa0a14068403d802a3e1c21a803d03d638d201ecf8d007637c400b8ee7002a3e1c005803d1d7a4b2c089916b1f2213c47bc847129261d5c3e484a505dd00f601d8df1011e00547c38f8d09b239dc07280390a490026676800880773e3401c80171dce002ca738f81080a27b201cc0171dce00547c3800b1f1a136473b8133031a539c7b48f911f021574585800104962baa00bc00b1a8200e407280df002d00e67c680151f0e13640b280151f0e002c3e78e7710be00ec08089291a8a1d743b187731f1a3e4446b855d1c6a3e0402980f3082e232423d8f791eaa37c404884f502de10d42a1814f13ba022c0ae8ebc802f1f1c6f8401580163e4400a84f109f23af4a9b8e77002e217c099818d195a3da441481ee802f002c7c8855b13d900567c8855b0a3e002c3e78aed002a3de428a83f9002e32bc29380ed01ca037c3fc8f811be238d43ea93ab263e3dd423384a4802b3e442ad800b079e27b47c8855b00162bb428f87cf1a7e34ec7c680171d7a00e400d84d309c2145c7ba86a70d7e1b041ff8b111612149c8c287fb002a041c08487cd077e5bf4348934280733e3473b885f0266539c0248f80802f3e3400587d9252238d473b885f0266063408994e702fe3da47c0833500be3dc2005c0171c6a00f47c084cf008a3e1c01c8ebd1f2213e42ad800b1be203947bc851507f2010c657403d808a3e1c201855f001637c407280391d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc4f4804113d6150c7dc4067808a27d42da806710c620dc5f389e50f6e14fc4f4925d266a27ac25e89e313c21b5c0dd406786221962032c06513ea27ac27d84c313d21c1c4f2853f24ba4cd4044406593d61b5c4fa867d09764a944f183110d5e0abc26189e900821484383854317d627947dc89ef0a7e4f1c0e2831880b30c6497b933506ca14fc378825c80af0554967405580aa0114185805910e61eac41285830a42015c30d806480af0154436903d222e21cc0338ad906e209a202ac05706b22acc022805910e620942c192932086147c2d68ad10986015456a85b515ad015618586c12d16077402a40018002056a10fc0010d99017e000805e84370004234421380020c92105c0010ee9031e00080c6830f00040c341f5800216120f7c0010469079e000967483bf000413e41d7800233020e6c0011a2506fe0008ccc836b000436541a5800206fa052c00101490606000898482fb00040f3417780020f12085c001137d041600089b6820700044d740d7800226a2049c001134d022e00084ca80fb00044d040758002267a039c001133901c60008998806b000401a406f8002022a02bc04524ee21cc41285830a42015c038806f15dd01c6022927710e6209494985830a4216f45794057a4ee21cc41292930b5a0c2c261806f00ae4af42df857524ee21cc41292930b5a4af41ac861b0d262c4c03886bf22222c62038d27710e6209494985ad257a2c4c1ac85830a3e0c2c436903d0f5601542c490d1163251fc28b836902621d0202bc04505560c2c30d84c300de0d644b2811f24ee21cc3d1869305960a0441285830a3e4a4c43a87e50da60b040388abd083e41a4b5983b919523a444808b130cde159c95686352b4e015c08183ab012606d40fa873280e349dc4398825252616b418586c100ae0774b458abb2a1e2ae2037c6a124ee21cc1ac853c80cf0dc41ac82ab0d5e0c2c56a81e305fa136c3d4406585560d641b889650e8206a44ee405780ae147c2c1885d0e6e01661ac92da80af0d6402ac69305561abc37388730f5658fc18040538f721efc7d84025800213840958ce080470c445394019a7de14e421086ba802b1cac00a81c907060e1431f86bd00221b74000862506ca331c0a78019004a542401189a8804b0004214909f0216008eb758324803300640d48ba480330d9431293350d4a0d340058b350a7e1b4459984af165e059c77a4015802a173c0088019266a008c00581a9167a069429f8b30804700440118181165a03742d685a10b5d008e204802183522ca200ac015003357c40324015802a06a45a140158b9e28e4005c34d099a2d1a000c07d00160054038806f00b2008c010805300aa01cc03a8001245633f400c817d0336241c485890311ea23b42da816708da077a00cc07100de01cc03a800119fa48ac278805300aa073442c800b00ae008c010805300aa241c022890b120605dc47485b503c63d3475c8e2d1dba126465b40018e52002c02c802300420094029801902ea196c000837713050066033801500e201bc039807501ae006415140d78016014c02c84d1090a035c1bb898881af0054033865b129613641aa8fdc80cf134406b86a500e201bc02c80570046015403980750dbe0ad408294a9098617543518067120e244448589031226184c34781d712ce0bec88940678d4a0ad40388023002a130c35186df2952002c02c805300aa1214a9e864b03de019c13741ef8dbe002c02c8055287a08b421a860308ae17e2082c0d700e201cc38740d78016005402c802300420094029801102ea0ddc478406789b21452005c00b07d6188c03e80670d3a556c32d89070002512a03ec01500cb06a4021400b80e201bc039807500160194483801900f901960058065004600840be807d80ce4f8a032c06f00ea12dc005810500ce123c00a807100ae014c0398911122623b4309862d06aa0b2403286eb11d1002e1f5806f00ea12dc2eb80672af601bc03a84b70e4e005436f83eb0022241c33a800a80cf0054038806f00b2014c039807500ce12dc1f5842900fa0044b5a810529d6123400c8335054e035c39380f703de539c57041ef802a01bc13785dd05c6341207bc6690751035e037807300ea12dc033807d00e2005400c8b79020a4f54008407da36a019e010801500fa511c07b81ef00de01cc03a84b707d6082c72985fb0242459433a8067054e46fa03ec0f7002a01bc03a807d01ae50f425b820b0bc901f60388023002a04bc07b81ef00de008403a84b707d6082c03e8dab295e19d4930838900ea01cc214805900ae48ac322800f12061744377842513a5082e02c8053261a1c9a07bc0f700de01d499a853f097103de36d81ef002a01c4011812f0022082c312821301ae090484b80f68427082c00a8021288e1bd472941ef86d207ba105c0150d8e1a1c228943c83df014c02a819b091e0054038802300ea55f409788eb03de4bb44d88f55087107be00a8357120e01c4037807300ea24449a986130d2e21d441b95e711d20734a5589128017002c47440438086011208ec62d023907a68168c4d202507963599256839b0e040e68c6b0cf5077e0298059090a23c200ac1e903ca237c36d806f004a01cc0f78625002a077c4c386ff1a0a080415341df91a6236c0ef84fb0812232c915872883bf07a40ef897706fe) (ReplayFast.packedGroup 6 0x1c5c0b282c58262066a13bca2f026610d42578a5b010a57c41c28a57008214841b58fe281471854531827714ce028c3188d7f057f0af425a40a394c60afc2de80a314b90afe0998a630d1e185414ad5530c9d028e531861504ee299c2d685b50b42297c50c80a3039109de347862d0d520e3c43d82892df616f44418a19145e29741af822d0791079e2a18a58826710d419640b58c3e09da04dc06b151d0196076846b1ab1008e5388023072a0b12011ca73072a29dc53886dd14621b6453586af016a191c0118675029e1aec35e861514de026c032402394d629c41ca8a77146202d46ec836b0046010452b84990266079c29f9195266a00e4388831908823e7a0f3ca5714d61aec2578098826729ac5388a5709320e5453b8a31016a191c11486250d3a0dac01186dd026612bc03283851f3e4bf402c831907de4bdc0f382c11d8e5c4c74741339bb21a7402086dd0a7e4cd418c8065070a3e7c8ad844101af1bdc27340c794e229ac0638a77052a04ca063ca7114d6098c05ac4fb0e0629cc15f80c714360d9405a93c70d7502d627d8703057e031c50d804914620db430a80b514de159c0808a68818f1c0c15f829b0c6257a45188363081250fc5378a6d0c7e035c866883727821aec032842b018d0b1653982bf94ea29dc34782bf10e61eac41282c51462008c9dd82af06d61abcadc85ad05fa561453742c594ea0afc43988250d1e008c48d95b914da29bc4e586bd14360bcc39584c8857f184c9a993cf14360d241a78a3100c6272c8ff8a6d2a6a13ea0a7d6070109031e1c18341018d035e14d87c50aa2218c48d8a6d10ea035c53a834f26a628c44e58a1a81af1f1414d83710aa20d24131863f0d7a01949e386bb0c2a02d488c8a30816b18fc35e86dd09f60a6c31895e9044602d450d83b514ea218c1b286250046053c35782af123655049e38a6d03ba431493085ab01ae48e215ec6bd171e021214ac395139629b4308957b06d20d7c15a870314e61e341f64133943621ec4418289026629d2144c87b27be21fa099c28902661aea144c703280104ce41b862d27660dcc53481bd03f616f45364099810a29c430a841f0932026435e863f171e446425a8a312bce0c3c421866721ee063c534409994de29c43178a730b6a126430a864f108a4324ad583d1108643dc42085670356010420f88b5116e29a42a291890a720a2414a84c1013204ca14ac72b203a3f9c37a839306a1044e261808f07be044a144c6d708461e52143c01d27910a1626382bd0bc50a0e1b185cd070642fa0fdc42103f50a06024963284fb57c40324277885219b2139c01114fd001e1398007185509ce2a38044838b0714575426b80c20112010c02109f509061208f2a84bb287418a8a8084b30254a218a3c844b19245f142198456560a06bc2190426035a10cc6412dd5076635285a103b2554410c8256844308bc21885ee80eb01d4508416d8c2a127caf3884321ee0a6c318842105aa462429c8221044a12fc260816c84a7119c2a285c083f7185431692270a8e127c5468c8703f620343f38155080e14a40d68539087e513c3fd40a7814e14d211ac31516d9026604c8223044205b2118d181187e150c612422799de21120e2c011064d06f6210849f19a506ee1c19046827755ec4d940b18c261a3c3c583d3105643242798737108a5c741cd957680931a94abd82a107060122051c369016100761f3801c810b27cc05189f7010a21b481e806510f627e2051c06513f204ec4f08045037613ec0e289e70a9a06f44f18363044e05949e380a313c906f6156834b0379089e1c685cc838b27d403289f9037613ec31d81c5008a0df48928881104a04ec4f086a92db2410c2d689e9257a01944fc89f1037613ec09d89e106fa443c44087ab10c106ee0dd8065129d0716032895e837701941b18c4713de27cc1b1806513f20dcc3128231257e27d20adc3692bf904ee15080650e51028e4be89ea810b021405189e50c3604ec9b889e28277028c4f289cb0b6227ba051d25313de4164042c6e113c2125c93f4065810a01944fb849702761092042c06513ee0214051813b856a0d7c4e591ff13de13ec4f9953513e904b63428252814727d44f0812d0556028a096c06525b627da051c9e1062a01944fb869710e61e8c41282cb038627cc9dd85ad0b7a371c4f7408593c6021427d812d014627d403289f713c21a5c4f1812d06d61abc1db96c9255627a428f87a90986145c09892c6825b01944fb86bf0e01028e4fa86dd0d4a028c2f184bb00ca24ac4fb40a393d6191c03289f70dba225444c82a905720adc66e808913ca186c4fa92db0d1e0edc49588732cfe48dc25f84c10f56209404c82270e5e1c5c17f916c811301cc302408593c601944fb858d13e9019e412881480cb27cc02289f500ce14844f4829f0d7e147c34e806503561b743db85172156358c9488629079e44ac274826d0dea056c90681cb218a278404282bf02761a4c279838100fe2fbc4f8812d1a6d019e04486bd00ce27c2044c69d008a27d403286dd0bc60aa403389f103920da40ad89e1010a02242d6958d03ba1abc051415b8c4a1b7415a933506ca0b6410083868113019c4f881c906d227d44f080850cb2218c42e88370f6602246b189e50caa185414d864f09f6179c952832913c502260228319010a)) (q (ReplayFast.packedGroup 6 0x3f7426c84d509ae3a3407b8fcb0156178c25287d70faa1d7c3e68735024e22440f981c7058215c499d8f22827f142c7e783f5028104b60b5812d00c204fc096c12d1fbe01142ae8fd501ee02120b5cfdf02d605b47ec855b008905b62338fdf0a163f3c23584711faa234471e416b82d604fe0968e8d08ce3f7c2ae855b1faa3f747ec8417051e04fc7028e3d03220a342bd8efe82d713c40968fdf02da3f640c78fd508de05ac71e81910545063e09680f700d505b60968e8d08ce3f7c285813f1f9e38f423581911faa3bfc151816d090d04b6295812d07bd05b66b480eb01ca037c7b48e051c7a522ca19844508a609d20b5c0ed080632ba096d3f325223f7c6b486a5025a3f54235846f1f9e38f4287819705ae1602096d3f302d61a942618d69025a3f3c288850f0de60b5c00d964b122e3412096c16b00d64a447ef8d6908e238f40cb8191024204b422e416b9fbe055e2ad8fdd09b23f620a5cf551cb105261ef86a5245905067e584d51fb904fe7ef846708e2466c7e741139f3a07fc0898f2281df03bc6b48245047609347918671286609ec13182791fc2273c09a8f451f963f3c0d991dd265241ea099ce3d025b522c3138445047619c413a9432824b3f742788fd9024a149c8e884511c2d04961f984031eaa3f5208ec0732b9d044e7ce8d6903f2080c1038f451ed2044c7f04117a92638f2089d385036e0ae409590a68203004464a40dd883212b40374047882203e402340d181da0492061c185031a397204dc00b0089013e26192910731002e03580112be21afc0058b45009e00842618672809f006c03595f106d613c409f8b490f6e2cc40278b3c8017002c04d80d117720db403580110d7e2bf415787b50f562a94188858d0d5e1c5c261811705fa31540988c4b03ba0d9499a85170296563429784d908b2087a04dc06b06b60d3406e821b1771002e03580110d4a57c435f86dd0016030c1a4835b01ba086c00d8625081228e426186530c7e05ac15c82b7198e0f9401a8213013503761a4806b002249445de40c380d6004400580c3002a0a6c068872b266a006c2a887c50a7e20dc8608b9881a3173c03540c3a496050438d8a3906d2037406885ad0b422ed204dc09f04bd002e005806b813601ac545861301f628d4089810109f602140078a5b018629e2080c101022703ec1e14101808a57c401d40fb951601ac04d801b0d1e1cac18880fb143e0bcc9a9828909f621cc5488825070256e438c8a8881f703ec27d801b06222a2cabd89cb06d20e04543891f152103ee00d8a8b013654d44e58a8681b70114051c1a901090266317868f0c2600dc04c80a3052a16b42de95d48147184c05185ad0b6a16f42d08a9314961af431f862701b628dc06182be81b71b74352957b025a55f2051c62f0c26193c422882519b50266317868f0c26026414a868f0c26028c27d95e710861cdcb3c40a3857a16d42d6825123d2293204cca2b06b2036c6d640378266028c01b8099020203ec317861521fa2a0434786a9071e0a24b7d85bd143a073c5194101955e2a0c30a862f15561aa42a9811d29f2220c41b88810f56107c3f58473079e25d454c864f0b6a2a8432785ad053613ec2d085a706e655fc51440fb81322ab434780a30c2a063c06dcaad0b5a16f454d86a10c421684515935306b24e244394099806e5ba404c80370266028c06d97070035036e27880db013622f42508a8881b7130c35f86dd0c2a03ec28f81010ace16d435580db2b460f3c42288410a3a209420986c90d1a1a4c35186291452018c4bc938b058d0406550936314f903ee20f862f0df20f3c06d8aa124ee21d43f584730a8a29f206dc6ab01b5026621a84af006e028c20f8133008203ecb748101013229aa080c1010a9200ea080c82d2032148454440fb886a00dc051813314e6006c2a4858e81b718542da84a9103e568a01bc0a3026610d437080db0226055c257809b01f61b8404d80370e0e1b8404d85450c2a052446188c514da362c04295f109f604040b641498d3a1b8404d8545083e18bc0de880b0a720594370809b0a8a187421a80850506008c129877d2be20e7c97b8d5f054e3df201bc6e10136107c3178a7b0d3a18743f98cd31036218c2e1808514d20a7caf884fb2dc6210c3f18037077257b42be82d90b5a13dc12e8148831f554cad141578226036c37080a3083e18bc0998435095e026c0ab8a970d361874669880b10362a040428545031e47c42b084bb14e6147c35f85170efa04dc48241578dc2026c36d862f0c2a15c40ab8837035e193caf3829704a212d431f8625045201646a341578dc2026c40585710aca236446a8615010a055c42081a32be213ec540938b0a8a05b20d1ca7323e22a020abc62f0c2a10d40d7864f2bce0a5c12884b50c7e0e1431285ea8227036c85f40fb844e540a06dc69d01b61bd40998435095e03ec37081570135036e370809b0346036c12593350b6e10d42578133202e1484089802283471b8404d8435095e028c09981a3150109de1b09099050509a60b282828147298c134811504d2028c12d8a6484d3028c53281330c2a10d413b804914320c641648369070213ecaf38409108a09a452f42c986c612bc6c342c7971e12d213bc08504ee13ec51781330c2a579c4208793082a02fc42187b3108a1eac1b682af107e) (q (ReplayFast.packedGroup 6 0x8740354113948e00dc53f403f807e044c16141278a8e0992092c54903cd048e247855d10a504861d08162822f085c56d403f807e0b0a089c03714a903b61b380ec820f0dcc3c0404580d600440224105a84a006a070d70d2be9015e30984230c5e15146838499035e13bc23a84730ac2081407083fb00ad03fe008801c81df0d0c40289dc81cb4f1c1e640df84a2503c55240c981922fdc2a18bf0819315242a28c10817f067c04240b584fa13ea053c379055e1ad448c401d800a037c50a4005812a289400e8a29143a001450c80b1200e28aa00eca1d016228ac3548005143253e44408825144a541434d891b1441001650e8005143612f403580b11456151c072801d09f6029c514853f142e462487b887f0e29029e06f8a15016228ac50e806b0a8e001450d84bd01ca1acc921886d0dc2494c2a080b5144100760588a2b143a001450d80e50c76489c2108a170a7e03bc5144005810a00740028a2309860a1a002c0b1145601ac50e8547014e0f3c06480051429029e0588a2b000a02c45158a1d00d6151c8a1887f21ee22043d5813707be04c445088a5142a029c06790cf10d6121407c81831a61029e35a854709f615e40f183050cd60acc15880a716fd007603580b1145628742a3801d14461ac48a180df110a285439c80c9079e145428f8561091e121405f80cf09f615e466281e304e2193451240c9a286220c4178fd70192077443584fa803b0f9c00e8514800b001404a40ef92c20252072c0b11456289406f8a1501ca28a431295ff045a0d8c2db8a21012a19dc0ad92be81cb0394347809481cb289405892f51455037e0588720818721ec865937081630254025ca25010a0394077804b1452037c50d800f143202c451186bd0c7e07245c7911906d213ec50a817f018503be07780df1436148402080f782fe0c647dc40ef81be286c2a18a1c81db1e1c00140e5810a289459d924b09f6288c204809481bf01ac06f81ab1449037e3958a2501be00dc3db8a1681bf039451280ed142e185450e8421232e119c35f84f10e06012c04a80df093e130c1438a230c562f9c4228843219220943f1852319ae10f41fa83a70d22513425240ed81ca1edc51240e5801e021206fca2b012a16b42de85b51442288c35e80df09f647a450b814f006d037e2d68a2b012a16d451186bd0c7e16942de8a2104c6124a068ca53006e2a9a062c00b0089030e14d8138816718942fa40ab81861222005c00b00c1026e36f828480cb0b6c18e405d8c120692028c6830279013629684c307ba10442558106808f19dc3a8403f806e15fa01dc1050ca500b65648afe8027004c17a8f4880270bd476482f91f41000e0168fd90006156c7ef4003805a004c0ed803b005a3f640098ec500063a3407f9185005a3f64001840301ee3f5201dc047005a004c0ed402d9fbe00ec7ea80031d1a004c762803f01fe03b42ae8d45005a010a01fcfdf00763f542ae8044807700ec77f84171fba3d54702804d00263b140018e8d01fe051409184f50eba10d43a9803e809b3bfc0018e8d0296062201dc00301ee00ea01fc417180612bc0f58e0508ce045a01dc03b09e2011a01dc00301ee3f7401d94e71c0a3f7c0098ec500063a3407f8145007e011c7e785430a92048c3ae8753292638f423d8a58808f004c762800313ba3a3201fc0131d8a000c74684ff13b9000e7ef81570a56004c0ed8fd91d8a051c026804500c214547ee80031faa102c2708f551f96381401f83ff01ca149c02387fe8007004c7628fd903b6051c02680ed0806149c3fc87ff0ece0a640018047a27e07cc1868c091f39004e02380130086011c009803a808f3f7c2ad8fd90aba3f5420b8971002701447ec815509e23f7c2ad80471f960ffc29387ff0fb61fe43a9803f025a01940098fd501da458c25384352916017471e8601018a07cc14e826321863da2009c06500263f3c2058c0300ca014402384510292139a032cfdf00a23f642ad815509e2011c7e583ff0a4e1fe43a980131f9e04b470280e50b363f54032847b01e6296c8f9812080cb04b408b40479fbe01447ec855b09e204b4023843500ca3f54226844b04de01aa032c15501da458a023c0131f9e0eb40288fd902aa3f7c2ad84f103961a840328fd50806149c3fc87fd008e1deca4581551fbe3f74270866101a101960098fcf075a072c35080511fb205547ef855b026a38f402387770ff234bc07b812509c209ba023cfdf00a23f642ad80451c7a037c0098fcf0a2213c4096875310224c1c06285571dfe098c381819303ea12ca009c0511fb205547ef855b09e204b41fc85270ff21fec3ea9171094a0f547e5801300ca3f5404d80470035026e21a844d0896381413780b2808f01947ea84f100a23f641fc812d02aa3f7c2ad85270ff21f541ea83a5094a3f2c1ed87ff008e356407580e501be3da470280ef1c79011e0f985bb0226011c7f0800928d207f4791406589e204b40288fd907f205547ef855b0a4e1fe43ea83db0b0e12947e587ff0fb603b403284a703e616e48258fe080a33f7c0288fd50aba142c0968d6900d6026c29d80ab090a011460381930a6d02ae0c892910c1a1982028cd690156014407580e501be3da40998e048157141c2868d6902a605347ce8e8d09be057c2f14051827e142c7e780510a0e1434278812d1ad2) (ReplayFast.packedGroup 6 0x5600a8cf5003d005600a801319ea007200accf5004e1a7400a8aad0a7e002c55280410b6e28f401984fb1bb200e4190806a807314fc34e86db0882456c01c80d6806700740bf9254804f005455686db0c8a175c33a80e7147a13ec67a801d0a7e4f1c2b68241152e2a942478611012d00560058a7300d62a042a186db0e060054531867509f60dd443f87b3065658cc12c401580162a04b688a728017036c005802700220052013c0db0066002c07f8013004e0aa400895f109f603fc51e8aa5069605fc38540338016036c07f8013002201ac01995f100ca0e0c27d8a63150205fc18c854500b500ce01386772a09009e14f802700160052013c00b003f004406d401580d600740098aad15020dcc552872903f64654528400bac660a7c0058365266a19fc15a81792c66005438f804f010a04d4055401580160ae415b82b52c6600540bc8365266a189436d8387212e25e46ec820101120ec416e82d9086602843634015a8fe01d41c3400b802a189401986db003e17bc115822f01161a9415087290d460ae414086bf0da24cd4022800b288e082a005c033003e4a9c14086250db617bc115822f01160a8439486bf0d4a1a8c3688015008a1b541b282b9138600ec005933515be009c02382e725ee4f1c378404786ca4cd416b84d9278e0dec3ce8d46804f4cd456f862506ca1a9402382d709c213640138bf900a6339c06f8120808f18941b293350db60b9c97b853f0de1011615083650db611940238256802b189401986db003e17bc117822b01164a9c35282a10e521a8c15c89c305021afc368800b06ca4cd42f6823726aa53c487581d905ce13649e3805d095e04cc029812d0226037c00a85452045007e00f803305420d9439486451bb21c4c022965915c10116322819f286603c40a3401f850200cc15083650d4a189436d85c90e5219146ec86bf0c7e1c4c3f4801f15c207649aa935701ca02a426186530de60b64022836f031500ce14080330d7e58ca02cd33506ca19fc21685ff0c16189436d90a700b24bf410b936b28ee0662019c5ff0c160a841b286a50c4a1b6c36880330142097c26186530de6011e21c82d88067189435285ff0db61b441b280330c1600ec04583af08560ec42f1926119e60b6416e81d5008e4aec2d1836504c206a40824033806600ac01d407f829e2a9202fc3850c8e17aa022c0ab2de61c3201fc15d0dd900d618c80952886036c008849b09f5004e06d8035002601941c182c1002200fc52c8a6100be011452b405fabe2072437d84fa808b1b5c01a80db0016410c29084bd10ba43dc42385e9128d00fe01a80db0016004c1c183150582004418c805f008a410c2a4885d21ee00fc01a80db00160b04008831500260e0c18c805f008a410c43287390b8629fa02fc00b2be2072427d805f0a8a29f42048a7e80bf13ec02dc3711f450116233803501b6004c160801114e2031c01b84fb02161aea01fc42304d24f82009c0450582036c008803f004614840098a3b006a010407b8543146500fe00982c101b6004451d8315006a1a4caf88021053618c401f8a2f00b61c9415586af06e24efc88585e118b100feaf880210022119c3db815280270b0406d801100d60c5415680350582036c008805f0d5a410c42e885b0f661e9ca2184fb070a0c641b5803f233a547c7d3813103ba1bd4009405f862a0ab419180350582036c0088693004657c427d836d0f3e510c0778ce90f6900fe1b58716806b0b0406d801102fe01ac0ab86a90d2600d4b6c885b207a58ec27d803f00fe346c193943b00bd01fe0ab86a9006a5b642ef885a807f041c09392d0806b069c2d682c101b600440bf806b02ae1aa401a86330c7618e427d803f00fe110c02fc17d00be433c53e8349052e0dcc2a3814a80ff28e495e8114807f0b0406d801100d6055c34981c5007e008c290927c807f0b0406d801102ae0c6431d84fb06fe1ca4b5440358582036c008817f00d6055c35486930f1200d429081c5072a29a43828283055622040b284270f4625f407786bb2ac60b3201ac2c101b600442d6803f006a28e42da8a3a806b036c0ab87890a3e1b6c14181730d3a130c03f80350bc60aec049403580fe036c141817102e613c416081570f12147c0bf86930cfe023c1f0803504660aac8688427110203bc3d187ab059e316c899408f8cfe05fc18c851503260644a75833f06e658da03fc4c30d3a036c14181710b5a0b04008817f063201ac0ab86a91a361c1444088252082147c0ad808f02be1bf464f911d04ee0c5c03f84b71f5d057e16080db0022346c141817f0632421c28a86f503263e641c98fa2811f1a742888597011e3a4429f90990666014a0adc4c30b5a0044289859723ea037a01fc2c101b600440ab86a90db64af43608d1b0e0a220441290410a3e00fc141869d0986178c28983e5039900fe95e82c101b600443949195007d055e06d82c10022069c12d8a40808b0b0402241558e52000a0a9c14f006e25aa0a7c03714a105361888373123d052e81f870882930d7c00141478c8e4a7400f41458dce1ba432e865f0bc206e41974141869e1a3c36c85db20de4f3a09fc2b72a1a0744174820d0efd04e630b8a94802b0c44552801514c504de0cd808482470dec1c8818d024504d6566864708ed04ce1bd819d0ab6157c0c28f08825b)))) (q (q (ReplayFast.packedGroup 6 0x5bc7dc8a7d14b208f47d54095810a0156027805d00aa00bc6a993a080bb0154017804f0d4e01742e7835b2c5a028404a82ab0b162c0202ec05d00aa00bc02780311502175c53187b11549017602a802f03522a0435e8a9f009e1afc2a191e514a2175c313838b2366298a02ac02f0d1e1a5c04a957b0706028a017c04f0d7a00bc022805b00961484042806500a61adc024402f8052173c0d5802e809f013c35f826a809f1afc02a804f2e060172027c6bf00aa02cc008804e81671afc02e80558d7a1afc33780b30a9e02dc1ac80bd010a2bd457880552c5a4ff4313887327122bba05ec6bf016602dc1ac822d0cfe0e0c032801114d20d1c52b8a7325b60594211854524d502de07f8abe816719fc1af80a98376036a050d57b06be1c44001403b81522e8c01d8b9d014249e45cd40a181422e7a057c54710a902ae34796792cd2438a050c0a1007602a45d185a10b5a0e3c5ce40a181522e8c01d868f0d6a2d545ce86130c5a02ac050923a815702a41b98ba281532b14015cb9700762e7c3478b9d001e184c5ca802b2daa1aea015c03b0d1e57c4010802b173102861ae8a2c813f14cc5424097819230ac2d48c188003000407640938002034202ac00100a9023e00080b6811700043c340898002090a041c00104710206000835280ff0004b744075800225fa033c0012c85017e000872680bb000457b405b80022aaa02cc00118a9014e0008a82809f000453a404d800228fa025c001154101260008a64808f0004529404580022a9a020c001155d00fe0008b50807b00045a9403b80022e8201cc001169d00d60008a98806700041b3403180021502017c001164100aeb3c8875106e1fac30985450932284c1338667125d00a6000872a804f290c01b8a60803312e4a2b840b0ad6033c000804d09710056352864902fa033c04082a517e608948678953194e07b4287802b005e05ea007c001001d004e00081c080170444a3d85e28003006400080af005201ac00a800b0c4a58cc61c801d06c6004c018802280330004057802900d6005400586250db6006499a83650092008c0188027149e291c2cf85431486191437880b325ee118a013c019000200a40358015006629fc089849f0c8a009a019c02900d6002c00c80490046005400080af0062148435680352916150c25e91f110121fdc04282c50a0500c65408a51154a150c25e8615093e1f8200cc02900d60054005801d002629cc5408a510a8647c44079151003228f4a21808509f60e140bf836b007900660148013002a0062000c029002a00c40008049003a004c00cc07f00ca036a000c03100020594014806b002a002c0118033150228f42a18019101e454401a801d069656a201ac01502ca00a403580330016008c54085430032202c3f28a510842189436d8aa500fe010430a849f0c8a10f436283b9262500ce00580290046059403580150c4a1b6c009804b0d4a4cd41b28033008200d409286450d8a1b4408693130d7a01640a84035808205e40b280390e0e167c01a8a43085a191419b40398a4228cc01d84fb06d60e147f5403580321c1c4048067149500ce00980290096005499a83650d5a01ac005816914fe293c216854300322a5440486190aee1fdc2d680e101bd00c6014800102ca00c40099633003900c6014800b14e62a04556837303c90006014806b002a002c0188283004600041a48365003a004c5408a51147a12f48f8879b101e2ab48a8944309f600d403f4001802a002c01480310506008c0358001147a28b45198707147500063128015005200c4141800b004600cc10c8c39002a0a0c014800b004618940198039000213ec6ec805f171e01649f9905c80030054014806b000201fc09681130a42078425e874514c10006111836d04c61a7401480150c4a1b6c3228221055e01c401f8a8100021cc201fcc3d0d3a00a4035800b0a420c4401f8169085a423454a8935153900fe131804105363ee4a788f82807729fc5238615093e57bcb5140398d3a002c0148283004601ac31286db064e04942a1864504422a0453f8071006a13ec2048a7d00031af40004035870a033c05f403380d600740098a8114a228f42a191f10696203c3329151006a2ab2018c0850053002c021800b003e4cd41b282a1006600c414984d9007210e42e4803b005234940eb403b8b920d9431286db008900e600f80150062002c14980db0db6522c99580bd00521a940cd871d007d00c601980db002a00e4018948b033e2dc40d04031803e00ec01880830066007c15083650c4a1b6c21c85c90922104498980458d8a040c0a39632806300e4019801f05420d9402284390b921244b19801506ca18940e4937903b200c40814045803e00ee09580390066036c00593f31aa900c601880e5262500e600f933506ca005401c84d3098a131c33e803305421a9431286db007610e408186d104fe1ef4248403b802a007c99a8039098e002c1b286892cbe00cc06d948b0d9d00e601980db002a007c1b286a50db600e433f82b9007609b402287e92756048a022c2a106ca189421c85c9020632f4248403b8cfe0a841b293350016189436d86f327e608041c48713066e066ca4581330f7a119201cc01f05421a9436d85e30e2258ca019c281003d009e00a862506ca4cd436d809f288e02f497b80f51a8d) (q (ReplayFast.packedGroup 6 0x5c118804500662aa4612801100be004c5f28003005a185c34a851b06be2f22019c061002e08c40228373006d00b65f4800718c5005e00b8bb1005a304455283b70089005e4cd802d18220114552868f0052004c00b887310da21e43d58825207a1cec0248c3f005e585457f402d95fe00cc61f802d008a004c01a8b3f222e21fc39b8017235e1a5c2e34035805a0dfcabd8272806700b426186bf0ce609ca016cbb1005a01141aa8a7e805b00b4436906b14fe2ec402283550ac603a4af88afe802f01148d786e5186a186c00b402d808a46bc9668c35002f001c5eb401596c2001c5c34005808a00540028a7100d6298434b8a7f13020112005c5392412108c5f840078c3e415c8f483cb000e4164019802d03a6025c00584c700e201cc05c845f083212dc0798017298605cc06d4017803200d40f8400ba3d20f2c01986a109d600b4003804d012e415c0e985711b36195c0a180510b261af42cc800b00be01cc2248eab2026400c03d80fd002d01460168033009a47a41e586a109d6001c32b915b083625c414990571b36025c0e98051194a002c12780b90bfa18fc32185950bc6017c06a81bf02320a8c09b40518c0e01cc224811b013607c400c400b805a47a4003865722b641641e59057194a128c2f9824f0015013682b81d3014a2ad2016c007085200cc82c905723d20854350804d010e1754320868b0102006401a8051002200b402986d5027a0402029c6810d06014a026d05703a647a410a83cb0c3e195c06e81870172582a01ac2df003100ce01991e920ae085402685d50c8210a482c868b01020064008805102f200d2028c6790d7a04f40aa4035a0b200cc8f49057042a01342ea8641000e10a435080d30d1601bc040801902c20044032802d09a6014c0288efb006a010a029d08d0bc6017c681404d806641641e591e920ae187c04384192c1604bc84c810f00f9002e040800a8067047c82c800723d216b41e590570d4201b4043841b0832103c2e58097009a0f7c84c810f00b201f403c8097154a070c019802f00be07a41a29207046a018a019c033008a0064168805280fb093c11f8345003e0062036d1e920ae08542ea81d3000e41641e586a1012e01b402c8073009a165409781b522b6020408e84a3049e3592036d1e920ae08542ea8587079610d435e859927e6017c0269013200604a41ec853103d10166086811101360064008802d19fd013682b81d30796077c189811c80672db45ba8b8b0ae62d92005c6dd02a9001e82c80070986415c8f4821507961a8400584eb07be00cc36085d5081e1452019c3cb09861a8400584eb07be1b7c8f491fd0136178c28c8087057602742ca81b480171b7c261905723d208541e5861f0d4214b42978d9b00de1b0404d85e3057601f40bb81b527ca02ec320806d2762234419c80ac800f4164040800700660552003d1e920ae1a841e59059000e01fc6cd4007898613ac00386dd0d7e002a003c729058601340bc802d000e3c52026c045002203fc0268c611551011602c81a9008902162ad806a80cf00bc1c1806680c715547e1405785e206047a94007800e2c8a029ca39174e2ec42b98bac809f004c96d404b8026000a024c6ad2c76004c34793c506e64eec94d83112dea1d6c4718407040a13e40758302808f004c2a3804f019621fc9be40378026013c046403595e6150c57f4013806e0d641ad834f008e001407d806300620d24054805f006a0bc400992f728ad011e01b835b0692011c024804b01b655ecabe953d02e605c40ca813f036a06fc2ce84790d8605d4325404baafa19cc0428173027e01c2024c2b503760212023c35906b6007201bc35b003100d61ce8fc0804f059c9588023a172051200cc001006e0064029806b000201242a2805b003a0c54026808b00660c647cc401980d6000401b8049004e1b7402d804d00ae008c35f801900a6151401a851f0986194c15482b70572019c37c8517079e04c438b87ad0fd60214af88193032e13ec31e80cd2736012c02394c5137900d6035805b0d5e0c44104804720b200d49de804480af000402d806b00ae00d434885650a4201343fa805280af000401b9059012500de013800f0109009e000808880330db405a40158c2604e2000c06b012a0004013804d00be0d3c30980c30f762384472809f10ea21b443b80e30fd620dc8938739002a299c24c8056802b13ec11480850cea19240678dab1956122c2308c8c8003009c026805f0002184c1a780311b56030c47088e5013e2954071803710262f9427d80850046005400c4027810a009c0478613009a0d3c3dd887510da21dc3cc8837224e1ce404c84fb05361d1c0d788b08133023c36e86472be21814011841d108e29642e18a80804f1c0c026834f0f7621d443688770fd620dc893873901b6023c013803702260cb445688af00af026402b4095809a01565528311076e0152026c06b1476013404a80a11481013651e8a2f012a29040268a3b00fe0cec51c4095947a1aa4026868f012a28ea050c08f010902560578a3280cb1a841e583c7014a139202ec355014d0156b6486af0d1e0d3c1b582af255605043d487c10e2e0bf41d18109053206b40fb876f2a3606c2027d0f70e6e0362017c6bf04d600bc369804f0d7a1afc02e852100aa02541c18065024a55ec18c817f003a) (ReplayFast.packedGroup 4 0xc06d80052be201140008b4500ea015401040018006036c002807501b600140038349001e01140008bb9174e002c30d8617005a00aa005c045002e000c2a28371000a130c35f939d0dd21974b0c8aa48003011400b80910001001e014804b0089001600180db154a00140088aa9002201142618007009e21cc4368825207a01ac022868f002e2e242ec85830a3e00ca003c01716fa151c003886d207a2e248a18c97050e4182003c04524a649dc00a4005800a004c1614005800600d4009852f0a5a1a9402f8aa50986084400590610d82001400380311b56178c15c80230bca5684b0b40238c420eca002c017008a01dc00283550046009c605400b80160b4a01ac03500270114009805f029100d600182c309862a941088017008a0b4c1ad80472792009a002c045256a0012013c017008a03046008027174d002e022800b00ba2ee2005c017008a151c8a1887f0e7a436439b92530015008e211854506aa059c01194fc8067005c022854721f61b8c436903d228641849e48a6080172f0c003803a800b005c27680448007036c02280610066000c1c1802f002e003c04b80130b9e0014374886d224e002c0b281ef0ce6005c02280b114e23624530400580060e0c00780452af6001400385b2806701840d48018805b001c5e1400380c2))) (q (ReplayFast.packedGroup 3 0x440048159019e346a004c003001600161b4800302fe003c009801d01b6019c1bf800500020024318800d0d26021403440138006007a007c02900060c640bf8fc2801b0a2402d4009955a584c020400380520d7c000800300120d7c15a822d215a045c09f877f048a091c06d837f054e53c407c895b004a00c2004c35f056a002408b822d215a1dfc122826f001a1e1402b806a80130d7c0008003845a42b40048003001b0dfc06d400380060e3414d8004801700a40bf813a800f09447e24005801a0d7c002800d000e00044e58039029a00fa003c4fb000600f4008835f000b00a402540038052036c01796148003) (q (ReplayFast.packedGroup 2 0x19c0038159000a002a003c009001e036c03380030022001418c817f0dbe098c0148e3b091637e40038d1b255219d4152932a800f000c0bf800500120004014831901b600441318e3b091637e411692ef068e54cc12482550cee0bac148828b041e4414003400b863205fc3948fa68013003c06d80670006) (ReplayFast.packedGroup 1 0xa000c0d480c50036020c3478007177e2ebc06d80430002438c055900717da28e40be8ba4800f069c00d40058032000e00180db0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36402 : (runProg 6 (evenMask 217) (s36402,get4 s36402 0) p36402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h64 h78 h86 h91 h96 h106 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36402 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3730,(R (R Z7814 u46 46) u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R Z4773 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R (R Z5734 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R Z6844 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1165,Z1165⟩,⟨Z2022,Z6006,Z2022,Z2022⟩,⟨(R u121 Z2940 121),(R Z7127 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4099 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1365 27),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2210,Z6286,Z2210,Z2210⟩,⟨Z3209,Z7368,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z653 16),(R Z4538 u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1594,(R Z5401 u112 112),Z1594,Z1594⟩,⟨Z2609,(R Z6642 u111 111),Z2609,Z2609⟩,⟨Z3488,(R Z7677 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,(R (R Z7839 u46 46) u64 64),(R u65 Z24 65)⟩,⟨(R u53 Z1036 53),(R Z4793 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1879 53),Z5802,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6904,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3985 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1205 u22 22),(R Z4896 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2046,Z6078,Z2046,Z2046⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7164 u111 111),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z461,(R Z4227 u112 112),Z461,Z461⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5052 u15 15) u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2248,Z6422,Z2248,Z2248⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7521 u64 64),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z4642 u109 109),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5530,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2659,(R (R Z6690 u46 46) u111 111),Z2659,Z2659⟩,⟨Z3564,(R Z7701 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1110 86),(R Z4825 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1951,(R Z5838 u112 112),Z1951,Z1951⟩,⟨(R u117 Z2844 117),(R Z7015 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4024 u78 78) u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1288,(R (R Z4945 u15 15) u112 112),Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z6150,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3039 121),(R Z7244 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4302 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1496,(R Z5290 u109 109),Z1496,Z1496⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6492 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3352,Z7586,Z3352,Z3352⟩⟩,⟨⟨Z859,(R Z4682 u124 124),Z859,Z859⟩,⟨(R Z1738 u42 42),Z5572,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2679,Z6736,Z2679,Z2679⟩,⟨Z3615,(R (R Z7729 u46 46) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1128 86),(R (R Z4855 u78 78) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1974,Z5856,Z1974,Z1974⟩,⟨(R u57 Z2920 57),(R Z7064 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4045 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,(R Z5006 u15 15),Z1326,Z1326⟩,⟨(R u106 Z2180 106),Z6226,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3158,Z7333,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z587 68),Z4416,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,(R Z5359 u120 120),Z1533,Z1533⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6554 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3415,Z7641,Z3415,Z3415⟩⟩,⟨⟨Z930,(R (R Z4735 u15 15) u78 78),Z930,Z930⟩,⟨Z1802,(R Z5692 u112 112),Z1802,Z1802⟩,⟨(R u53 Z2725 53),(R Z6775 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3671,(R Z7768 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3737,Z7821,(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R Z4778 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z5743 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R Z6862 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3919,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1175,(R (R Z4884 u78 78) u112 112),Z1175,Z1175⟩,⟨(R Z2027 u111 111),Z6022,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2944 121),(R Z7134 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4110 u15 15) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R Z5037 u15 15) u112 112),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2223,Z6358,Z2223,Z2223⟩,⟨(R Z3234 u64 64),(R Z7385 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z658,Z4548,Z658,Z658⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5405 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2620,(R Z6658 u46 46),Z2620,Z2620⟩,⟨Z3495,(R (R Z7682 u46 46) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R (R Z7843 u46 46) u111 111),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4797 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1900 117),(R (R Z5818 u109 109) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,(R Z6958 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),(R Z3994 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R (R Z4900 u78 78) u120 120),Z1235,Z1235⟩,⟨Z2056,(R Z6098 u64 64),Z2056,Z2056⟩,⟨(R u57 Z3000 57),(R Z7170 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4235,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1469,(R Z5228 u112 112),Z1469,Z1469⟩,⟨(R Z2266 u42 42),(R Z6438 u111 111),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7556 u64 64),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4654 u112 112),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u1 Z1666 1),(R Z5551 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R (R Z6698 u46 46) u64 64),Z2663,Z2663⟩,⟨Z3574,(R Z7711 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u86 Z1116 86),(R (R Z4842 u78 78) u112 112),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1959,(R Z5842 u112 112),Z1959,Z1959⟩,⟨(R u117 Z2848 117),(R Z7030 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z317,(R Z4031 u78 78),Z317,Z317⟩,⟨Z1305,(R (R Z4975 u15 15) u120 120),Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R Z6166 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3073 u64 64),(R Z7261 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4374,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1500,(R Z5296 u112 112),Z1500,Z1500⟩,⟨Z2406,Z6510,Z2406,Z2406⟩,⟨Z3359,(R Z7601 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R Z885 u22 22),Z4692,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1749 106),(R Z5583 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2690,Z6740,Z2690,Z2690⟩,⟨Z3620,(R Z7740 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3866,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,(R (R Z4868 u78 78) u109 109),Z1135,Z1135⟩,⟨Z1981,(R Z5867 u124 124),Z1981,Z1981⟩,⟨(R u57 Z2927 57),Z7087,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4056 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1336,(R Z5011 u15 15),Z1336,Z1336⟩,⟨(R u106 Z2185 106),Z6242,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7343,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z618,(R Z4482 u109 109),Z618,Z618⟩,⟨Z1553,(R Z5382 u109 109),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R Z7651 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4742 u15 15) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1813,(R Z5704 u120 120),Z1813,Z1813⟩,⟨(R u53 Z2731 53),Z6798,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3683,(R Z7786 u64 64),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R (R Z7829 u46 46) u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z4782 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),(R (R Z5792 u109 109) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),(R Z6873 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3958 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1179,(R (R Z4888 u78 78) u112 112),Z1179,Z1179⟩,⟨Z2032,Z6034,Z2032,Z2032⟩,⟨(R u57 Z2948 57),(R Z7141 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4116 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R (R Z5041 u15 15) u112 112),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z2235,Z6378,Z2235,Z2235⟩,⟨Z3244,(R Z7393 u46 46),Z3244,Z3244⟩⟩,⟨⟨Z742,(R Z4606 u120 120),Z742,Z742⟩,⟨(R u32 Z1608 32),(R Z5413 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2639,(R Z6669 u64 64),Z2639,Z2639⟩,⟨Z3505,(R (R Z7686 u64 64) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,(R (R Z7849 u46 46) u111 111),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z4817 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),(R (R Z5822 u109 109) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2810 53),Z6976,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4005 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4923 u15 15),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2078 u112 112),Z6118,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3010 57),(R Z7214 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,Z4250,Z493,Z493⟩,⟨Z1473,(R Z5251 u112 112),Z1473,Z1473⟩,⟨(R (R Z2293 u112 112) u124 124),Z6466,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3323,(R (R Z7565 u64 64) u111 111),Z3323,Z3323⟩⟩,⟨⟨Z811,(R (R Z4662 u112 112) u124 124),Z811,Z811⟩,⟨(R u65 Z1698 65),(R (R Z5562 u109 109) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R (R Z6708 u64 64) u111 111),Z2668,Z2668⟩,⟨Z3589,(R Z7720 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1120 86),(R (R Z4846 u78 78) u124 124),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1965,(R Z5846 u112 112),Z1965,Z1965⟩,⟨(R Z2881 u64 64),Z7042,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z328,(R (R Z4035 u78 78) u120 120),Z328,Z328⟩,⟨Z1313,(R Z4993 u15 15),Z1313,Z1313⟩,⟨(R u106 Z2166 106),Z6182,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3078 u64 64),(R Z7282 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4392 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1506,(R Z5310 u124 124),Z1506,Z1506⟩,⟨Z2413,Z6526,Z2413,Z2413⟩,⟨Z3376,(R Z7626 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u86 Z895 86),(R Z4699 u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1777,Z5662,Z1777,Z1777⟩,⟨(R Z2715 u120 120),Z6746,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3639,Z7754,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1154,(R (R Z4872 u78 78) u120 120),Z1154,Z1154⟩,⟨Z1995,Z5966,Z1995,Z1995⟩,⟨(R u121 Z2931 121),Z7109,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4080 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1340,(R Z5024 u15 15),Z1340,Z1340⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨Z3198,(R Z7352 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z637,(R Z4502 u124 124),Z637,Z637⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5389,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2560,(R Z6600 u64 64),Z2560,Z2560⟩,⟨Z3430,(R Z7659 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4746 u15 15) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1817,(R Z5721 u120 120),Z1817,Z1817⟩,⟨(R u117 Z2737 117),(R Z6828 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,(R (R Z7795 u64 64) u111 111),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7834 u111 111),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R Z4788 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R (R Z5798 u112 112) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z3975 u15 15) u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u32 Z1190 32),(R Z4892 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2038,Z6054,Z2038,Z2038⟩,⟨(R u57 Z2955 57),(R Z7159 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4198,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5046 u15 15),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2239,Z6402,Z2239,Z2239⟩,⟨Z3259,Z7501,Z3259,Z3259⟩⟩,⟨⟨(R Z752 u80 80),(R Z4626 u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5525 u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2647,(R Z6677 u111 111),Z2647,Z2647⟩,⟨Z3540,(R Z7694 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1104 86),(R Z4821 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1931,(R Z5826 u109 109),Z1931,Z1931⟩,⟨(R u53 Z2820 53),(R Z6988 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4016 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1271 121),(R Z4931 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6138,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7225,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z532,Z4291,Z532,Z532⟩,⟨Z1479,Z5280,Z1479,Z1479⟩,⟨(R Z2319 u46 46),Z6486,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3337,(R Z7577 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z843 65),Z4674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R (R Z5568 u112 112) u120 120),Z1712,Z1712⟩,⟨Z2673,Z6725,Z2673,Z2673⟩,⟨Z3595,(R Z7724 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1124 86),(R (R Z4851 u78 78) u109 109),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1970,(R (R Z5850 u112 112) u124 124),Z1970,Z1970⟩,⟨(R u57 Z2914 57),Z7057,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z333,(R (R Z4039 u78 78) u124 124),Z333,Z333⟩,⟨Z1319,(R Z5001 u15 15),Z1319,Z1319⟩,⟨(R u106 Z2175 106),Z6210,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7291 u64 64) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4408 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1513 32),(R Z5336 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2459,Z6538,Z2459,Z2459⟩,⟨Z3386,Z7633,Z3386,Z3386⟩⟩,⟨⟨(R u86 Z908 86),(R Z4722 u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1789,(R Z5687 u112 112),Z1789,Z1789⟩,⟨(R u53 Z2721 53),Z6768,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3645,(R Z7762 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1161,Z1161⟩,⟨Z2009,Z5986,Z2009,Z2009⟩,⟨(R u121 Z2935 121),Z7118,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4095 u15 15) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1349 27),(R Z5028 u15 15),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2196,Z6274,Z2196,Z2196⟩,⟨Z3205,(R Z7358 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4522 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u27 Z1566 27),(R Z5396 u109 109),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,(R Z6628 u64 64),Z2585,Z2585⟩,⟨Z3470,(R Z7672 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4750 u15 15) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R Z5730 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R Z6838 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3725,(R Z7802 u64 64),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R (R Z7816 u64 64) u111 111),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4775 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R (R Z5735 u112 112) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z6845 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1166,(R (R Z4881 u78 78) u109 109),Z1166,Z1166⟩,⟨(R Z2024 u111 111),Z6010,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2941 121),Z7128,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4104 u15 15),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u27 Z1366 27),(R (R Z5034 u15 15) u109 109),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2212,(R Z6292 u64 64),Z2212,Z2212⟩,⟨Z3211,Z7381,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z654 16),(R Z4540 u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1595,(R Z5402 u112 112),Z1595,Z1595⟩,⟨Z2610,Z6646,Z2610,Z2610⟩,⟨Z3489,(R Z7679 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R Z7840 u111 111),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R Z4794 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),Z5806,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),(R Z6916 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3986 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1209 86),(R Z4897 u78 78),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2047,Z6082,Z2047,Z2047⟩,⟨(R u121 Z2981 121),(R (R Z7167 u46 46) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4228 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1447,(R (R Z5053 u15 15) u120 120),Z1447,Z1447⟩,⟨Z2259,Z6426,Z2259,Z2259⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7530 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4649 u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5531,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2660,(R (R Z6692 u46 46) u111 111),Z2660,Z2660⟩,⟨Z3566,(R Z7702 u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1113 86),(R Z4838 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1952,(R (R Z5839 u112 112) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2845 117),(R Z7021 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4025 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1299,(R (R Z4949 u15 15) u124 124),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6154 u46 46),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7247 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z546,(R Z4303 u124 124),Z546,Z546⟩,⟨Z1497,(R Z5293 u112 112),Z1497,Z1497⟩,⟨Z2402,Z6494,Z2402,Z2402⟩,⟨Z3353,(R Z7593 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z864,(R Z4683 u124 124),Z864,Z864⟩,⟨(R u106 Z1743 106),(R Z5573 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2681,Z6737,Z2681,Z2681⟩,⟨Z3616,(R (R Z7731 u64 64) u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,(R (R Z4856 u78 78) u124 124),Z1129,Z1129⟩,⟨Z1975,(R Z5859 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z7065 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4046 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,(R Z5007 u15 15),Z1328,Z1328⟩,⟨(R u106 Z2182 106),(R Z6230 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7339 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4418,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1535 86),(R Z5366 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2507,(R Z6558 u111 111),Z2507,Z2507⟩,⟨Z3417,(R Z7642 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z4737 u15 15) u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1803,Z5693,Z1803,Z1803⟩,⟨(R u53 Z2726 53),(R Z6776 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3672,Z7782,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R Z7822 u64 64),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R Z4779 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R Z5749 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z6868 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3930,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1176,Z1176⟩,⟨(R Z2028 u111 111),(R Z6026 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2945 121),Z7135,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4112 u15 15) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1398 27),(R (R (R Z5038 u15 15) u112 112) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2224,Z6362,Z2224,Z2224⟩,⟨(R Z3235 u64 64),Z7386,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z663 16),(R Z4590 u109 109),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5408 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2623,(R Z6661 u111 111),Z2623,Z2623⟩,⟨Z3498,(R Z7683 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R (R Z7845 u46 46) u64 64),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4798 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z6964,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3996 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z4901 u78 78) u124 124),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2057,(R Z6100 u64 64),Z2057,Z2057⟩,⟨(R u57 Z3001 57),(R (R Z7171 u64 64) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4238 u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1470,(R Z5231 u120 120),Z1470,Z1470⟩,⟨(R Z2268 u42 42),Z6442,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7560 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4655 u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u1 Z1668 1),(R Z5552 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,(R (R Z6700 u46 46) u64 64),Z2665,Z2665⟩,⟨Z3575,(R Z7715 u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3831,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1117 86),(R Z4843 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1961,(R (R Z5843 u112 112) u120 120),Z1961,Z1961⟩,⟨(R Z2857 u120 120),(R (R Z7033 u46 46) u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z321,(R Z4032 u78 78),Z321,Z321⟩,⟨Z1310,(R Z4977 u15 15),Z1310,Z1310⟩,⟨(R u121 Z2125 121),(R Z6168 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3074 u64 64),(R Z7271 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4376,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1501 32),(R Z5297 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2407,Z6514,Z2407,Z2407⟩,⟨Z3372,(R Z7620 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R Z887 u22 22),(R Z4694 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1755 106),(R Z5656 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2695,Z6742,Z2695,Z2695⟩,⟨Z3632,(R Z7747 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R (R Z4869 u78 78) u112 112),Z1146,Z1146⟩,⟨Z1982,Z5954,Z1982,Z1982⟩,⟨(R u57 Z2928 57),(R Z7091 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4060 u15 15),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1337,(R (R Z5021 u15 15) u109 109),Z1337,Z1337⟩,⟨(R u106 Z2186 106),Z6249,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3183 u46 46),Z7347,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z619,(R Z4486 u112 112),Z619,Z619⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5383 u112 112),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6578,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,Z7654,Z3425,Z3425⟩⟩,⟨⟨Z966,(R (R (R Z4743 u15 15) u78 78) u109 109),Z966,Z966⟩,⟨Z1814,(R Z5717 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z6820,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3684,(R Z7788 u111 111),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R (R Z7831 u64 64) u111 111),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z4783 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z5795 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),(R Z6877 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z3963 u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1180,(R Z4889 u78 78),Z1180,Z1180⟩,⟨Z2033,Z6038,Z2033,Z2033⟩,⟨(R u57 Z2950 57),(R Z7151 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4118 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1404 27),(R Z5042 u15 15),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2236 u111 111),(R Z6386 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3246,(R (R Z7394 u46 46) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z743,(R Z4610 u124 124),Z743,Z743⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5416 u124 124),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2644,(R Z6670 u64 64),Z2644,Z2644⟩,⟨Z3536,(R Z7687 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R Z4818 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u109 109),(R Z5823 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2817 53),Z6980,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z250,(R Z4008 u78 78),Z250,Z250⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z4925 u15 15),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z2079 u120 120),Z6122,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3011 57),Z7220,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4266,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1474,(R Z5260 u109 109),Z1474,Z1474⟩,⟨Z2308,Z6470,Z2308,Z2308⟩,⟨Z3325,(R Z7566 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4664 u112 112) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5564 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,(R Z6710 u64 64),Z2670,Z2670⟩,⟨Z3591,Z7721,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3839,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1121 86),(R Z4847 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1966,(R (R (R Z5847 u112 112) u120 120) u124 124),Z1966,Z1966⟩,⟨(R Z2883 u64 64),Z7051,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z329,(R (R Z4036 u78 78) u120 120),Z329,Z329⟩,⟨Z1315,(R (R Z4995 u15 15) u112 112),Z1315,Z1315⟩,⟨(R u106 Z2169 106),Z6190,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4396 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1507,Z5312,Z1507,Z1507⟩,⟨Z2415,(R Z6529 u64 64),Z2415,Z2415⟩,⟨Z3382,(R (R Z7627 u46 46) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u86 Z897 86),Z4702,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1782,(R Z5673 u112 112),Z1782,Z1782⟩,⟨(R Z2716 u124 124),(R Z6747 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3641,(R Z7756 u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1157,(R (R Z4873 u78 78) u124 124),Z1157,Z1157⟩,⟨Z1998,Z5974,Z1998,Z1998⟩,⟨(R u121 Z2932 121),(R Z7114 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4090 u15 15) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1343 27),(R (R Z5025 u15 15) u120 120),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2193,Z6262,Z2193,Z2193⟩,⟨Z3199,Z7353,Z3199,Z3199⟩⟩,⟨⟨Z639,Z4510,Z639,Z639⟩,⟨(R u32 (R u27 Z1560 27) 32),(R (R Z5390 u109 109) u112 112),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2576,Z6602,Z2576,Z2576⟩,⟨Z3441,Z7662,Z3441,Z3441⟩⟩,⟨⟨Z970,(R (R (R Z4747 u15 15) u78 78) u120 120),Z970,Z970⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z6829,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3692,(R Z7796 u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R Z7836 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R Z4790 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R (R Z5799 u112 112) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3976 u15 15) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1191 32),(R Z4893 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2040,Z6058,Z2040,Z2040⟩,⟨(R u121 Z2977 121),(R Z7160 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4222 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5047 u15 15) u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2240 u111 111),Z6406,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3260 u111 111),Z7510,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4633 u109 109) u120 120),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u32 Z1617 32),Z5526,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2649,(R Z6678 u111 111),Z2649,Z2649⟩,⟨Z3548,Z7695,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1105 86),(R (R Z4822 u78 78) u120 120),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1937,(R Z5827 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2821 53),(R Z6991 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4020 u78 78) u109 109),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1279 121),(R (R Z4933 u15 15) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6140,Z2083,Z2083⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7226 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4296,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1481,(R Z5282 u124 124),Z1481,Z1481⟩,⟨(R Z2320 u46 46),(R Z6489 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3339,Z7579,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z845 65),Z4676,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),(R (R Z5569 u112 112) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,(R Z6730 u64 64),Z2675,Z2675⟩,⟨Z3596,(R Z7726 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3858,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1125 86),(R (R Z4852 u78 78) u112 112),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1971,(R (R Z5851 u112 112) u124 124),Z1971,Z1971⟩,⟨(R u57 Z2916 57),Z7058,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,(R (R Z4040 u78 78) u124 124),Z334,Z334⟩,⟨Z1320,(R Z5003 u15 15),Z1320,Z1320⟩,⟨(R u106 Z2176 106),Z6214,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4410 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1516 32),Z5338,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u16 Z2461 16),Z6542,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3390,Z7637,Z3390,Z3390⟩⟩,⟨⟨Z914,(R Z4726 u124 124),Z914,Z914⟩,⟨Z1790,(R Z5688 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2722 53),Z6769,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3647,(R Z7764 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1162,(R (R Z4877 u78 78) u109 109),Z1162,Z1162⟩,⟨Z2010,Z5990,Z2010,Z2010⟩,⟨(R u121 Z2936 121),Z7122,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4096 u15 15) u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u27 Z1358 27),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2197,(R Z6278 u46 46),Z2197,Z2197⟩,⟨Z3206,(R Z7359 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4526 u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1568,(R Z5398 u112 112),Z1568,Z1568⟩,⟨Z2602,Z6630,Z2602,Z2602⟩,⟨Z3471,(R Z7674 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z980 4),(R Z4768 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R Z5731 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),Z6839,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3726,Z7806,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R Z7817 u64 64),(R u1 Z6 1)⟩,⟨(R u4 Z989 4),(R (R Z4776 u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z5736 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z6847 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1169,(R (R Z4882 u78 78) u109 109),Z1169,Z1169⟩,⟨(R Z2025 u111 111),(R Z6014 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2942 121),Z7131,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4106 u15 15) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1367 27),(R (R Z5035 u15 15) u109 109),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2217,Z6350,Z2217,Z2217⟩,⟨(R Z3232 u64 64),(R Z7382 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z655 16),(R Z4542 u124 124),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1599,Z5403,Z1599,Z1599⟩,⟨Z2611,(R Z6650 u64 64),Z2611,Z2611⟩,⟨Z3491,Z7680,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R (R Z7841 u64 64) u111 111),(R u65 Z26 65)⟩,⟨(R u53 Z1039 53),(R (R Z4795 u78 78) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1888 53),(R Z5813 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6930,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3987 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1211 86),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2052,(R Z6086 u46 46),Z2052,Z2052⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7168 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4230,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1450,(R Z5056 u15 15),Z1450,Z1450⟩,⟨Z2261,Z6430,Z2261,Z2261⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7554 u111 111),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R Z4650 u112 112),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1659,(R Z5535 u112 112),Z1659,Z1659⟩,⟨Z2661,(R Z6694 u46 46),Z2661,Z2661⟩,⟨Z3570,Z7703,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1114 86),(R Z4840 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1954,(R (R Z5840 u112 112) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2846 117),Z7025,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4027 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1300,(R Z4967 u15 15),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6158 u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3066,(R Z7256 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z548 4),Z4306,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1498,(R (R Z5294 u112 112) u120 120),Z1498,Z1498⟩,⟨Z2403,Z6502,Z2403,Z2403⟩,⟨Z3355,(R Z7596 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z873,Z4686,Z873,Z873⟩,⟨Z1744,(R Z5574 u124 124),Z1744,Z1744⟩,⟨Z2683,Z6738,Z2683,Z2683⟩,⟨Z3617,(R Z7732 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3863,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1131,(R Z4857 u78 78),Z1131,Z1131⟩,⟨Z1976,(R Z5861 u124 124),Z1976,Z1976⟩,⟨(R u57 Z2922 57),Z7066,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4047 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1331,(R (R Z5009 u15 15) u124 124),Z1331,Z1331⟩,⟨(R u106 Z2183 106),(R Z6232 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3180 u64 64),Z7341,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z599,Z4420,Z599,Z599⟩,⟨(R u86 Z1544 86),(R Z5369 u120 120),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6560 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,Z7646,Z3420,Z3420⟩⟩,⟨⟨Z940,(R (R Z4739 u15 15) u78 78),Z940,Z940⟩,⟨Z1805,(R Z5698 u120 120),Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z6777,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3675,(R Z7783 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R Z7826 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R (R Z4780 u78 78) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R (R Z5789 u109 109) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),(R Z6870 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z175,Z3950,Z175,Z175⟩,⟨Z1177,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1177,Z1177⟩,⟨(R Z2029 u111 111),(R Z6028 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2946,(R Z7136 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z418 65),(R Z4113 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R (R (R Z5039 u15 15) u112 112) u124 124),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2225,Z6366,Z2225,Z2225⟩,⟨Z3237,(R Z7387 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z664 16),(R Z4594 u112 112),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5409 u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2634,(R Z6662 u111 111),Z2634,Z2634⟩,⟨Z3500,(R (R Z7684 u46 46) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R (R Z7847 u64 64) u111 111),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4814 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1907 117),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),Z6969,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,(R Z4001 u78 78),Z225,Z225⟩,⟨(R u57 Z1242 57),(R (R Z4902 u78 78) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2060,Z6106,Z2060,Z2060⟩,⟨(R u57 Z3002 57),(R Z7172 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4242 u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1471,(R Z5232 u124 124),Z1471,Z1471⟩,⟨(R u106 Z2270 106),Z6450,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3317,(R (R Z7561 u46 46) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4658 u112 112) u120 120),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u65 Z1689 65),(R Z5555 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R Z6702 u111 111),Z2666,Z2666⟩,⟨Z3577,Z7718,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1118 86),(R Z4844 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1963,(R (R Z5844 u112 112) u124 124),Z1963,Z1963⟩,⟨Z2878,(R (R Z7035 u64 64) u111 111),Z2878,Z2878⟩⟩,⟨⟨Z322,(R (R Z4033 u78 78) u120 120),Z322,Z322⟩,⟨Z1311,(R Z4978 u15 15),Z1311,Z1311⟩,⟨(R u106 Z2163 106),Z6170,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3075 u64 64),(R Z7277 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4380,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1503 32),Z5298,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2409,(R Z6518 u46 46),Z2409,Z2409⟩,⟨Z3373,Z7621,Z3373,Z3373⟩⟩,⟨⟨Z888,(R Z4697 u124 124),Z888,Z888⟩,⟨Z1761,Z5657,Z1761,Z1761⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6744 u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3633,(R Z7750 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R Z4870 u78 78),Z1151,Z1151⟩,⟨Z1984,Z5958,Z1984,Z1984⟩,⟨(R u57 Z2929 57),Z7107,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4068 u15 15),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1338,(R (R Z5022 u15 15) u112 112),Z1338,Z1338⟩,⟨(R u106 Z2187 106),Z6250,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3196,(R Z7349 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R Z620 u15 15),Z4490,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1555 32),(R Z5386 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6586 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R Z7656 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4744 u15 15) u78 78) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,(R Z5718 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z6823,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3686,(R Z7792 u46 46),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R Z7832 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R Z4785 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R Z5796 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R (R Z6878 u46 46) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z3973 u15 15) u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1181,(R (R Z4890 u78 78) u120 120),Z1181,Z1181⟩,⟨Z2035,Z6046,Z2035,Z2035⟩,⟨(R u57 Z2951 57),Z7156,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4120 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1407 32),(R (R Z5044 u15 15) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2237 u111 111),(R Z6390 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3255,(R (R Z7396 u64 64) u111 111),Z3255,Z3255⟩⟩,⟨⟨Z745,Z4614,Z745,Z745⟩,⟨(R u32 Z1611 32),Z5521,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2645,(R Z6672 u64 64),Z2645,Z2645⟩,⟨Z3538,Z7688,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R (R Z7851 u46 46) u64 64),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R Z4819 u78 78) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R (R Z5824 u109 109) u120 120),Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R Z6981 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4013 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 Z1268 121),(R Z4926 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6126,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7221,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z523,Z4272,Z523,Z523⟩,⟨Z1476,(R Z5261 u112 112),Z1476,Z1476⟩,⟨(R Z2316 u46 46),Z6474,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3327,Z7567,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z823 1),(R Z4666 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5566 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,(R Z6712 u64 64),Z2671,Z2671⟩,⟨Z3593,(R Z7722 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3840,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1122 86),(R Z4848 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1968,(R (R Z5848 u112 112) u120 120),Z1968,Z1968⟩,⟨(R Z2884 u64 64),(R Z7052 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z330,(R (R Z4037 u78 78) u124 124),Z330,Z330⟩,⟨Z1316,(R Z4997 u15 15),Z1316,Z1316⟩,⟨(R u106 Z2173 106),Z6194,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7287 u46 46) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4398,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1510,Z5328,Z1510,Z1510⟩,⟨Z2418,(R Z6530 u64 64),Z2418,Z2418⟩,⟨Z3384,(R (R Z7631 u64 64) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u86 Z901 86),(R Z4714 u120 120),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1787,(R (R Z5680 u109 109) u112 112),Z1787,Z1787⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6763 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3642,(R Z7758 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,(R Z4874 u78 78),Z1158,Z1158⟩,⟨Z2001,Z5978,Z2001,Z2001⟩,⟨(R u121 Z2933 121),Z7116,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4092 u15 15) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1346 27),(R (R Z5026 u15 15) u124 124),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2194,Z6266,Z2194,Z2194⟩,⟨Z3200,Z7356,Z3200,Z3200⟩⟩,⟨⟨(R Z646 u78 78),Z4518,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1562 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2581,(R Z6614 u46 46),Z2581,Z2581⟩,⟨Z3446,(R Z7666 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4748 u15 15) u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R (R Z5725 u109 109) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z6833,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3696,Z7797,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R (R Z7837 u46 46) u111 111),(R u65 Z22 65)⟩,⟨Z1018,(R (R Z4791 u78 78) u109 109),Z1018,Z1018⟩,⟨Z1871,(R Z5800 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2784 117),(R Z6883 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3982 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1200 32),(R (R Z4894 u78 78) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2042,Z6062,Z2042,Z2042⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7161,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z436,(R Z4225 u112 112),Z436,Z436⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5048 u15 15) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2241 u111 111),Z6410,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7511 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4634 u109 109) u120 120),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5528 u120 120),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2656,Z6682,Z2656,Z2656⟩,⟨Z3550,(R Z7696 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1107 86),(R (R Z4823 u78 78) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1945 u46 46),(R (R Z5833 u109 109) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2822 53),(R Z7000 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4021 u78 78) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1280 121),(R Z4941 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6142,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3036 121),(R Z7237 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z541,(R Z4297 u120 120),Z541,Z541⟩,⟨Z1485,(R (R Z5285 u109 109) u112 112),Z1485,Z1485⟩,⟨Z2321,(R Z6490 u64 64),Z2321,Z2321⟩,⟨Z3341,Z7582,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),(R Z4678 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z5570 u112 112),Z1735,Z1735⟩,⟨Z2677,Z6732,Z2677,Z2677⟩,⟨Z3613,(R (R Z7727 u46 46) u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3859,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1126 86),(R Z4853 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1972,(R Z5852 u112 112),Z1972,Z1972⟩,⟨(R u57 Z2917 57),Z7059,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4041 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1322,(R (R Z5004 u15 15) u109 109),Z1322,Z1322⟩,⟨(R u106 Z2177 106),(R Z6218 u46 46),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7330,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4412 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1519,Z5352,Z1519,Z1519⟩,⟨(R u16 Z2463 16),Z6546,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3412,(R Z7639 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z917,Z4730,Z917,Z917⟩,⟨Z1796,(R (R Z5689 u112 112) u120 120),Z1796,Z1796⟩,⟨(R u53 Z2723 53),Z6773,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3649,(R (R Z7765 u46 46) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1163,(R (R Z4878 u78 78) u109 109),Z1163,Z1163⟩,⟨Z2013,Z5994,Z2013,Z2013⟩,⟨(R u121 Z2937 121),(R Z7124 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,(R Z4097 u15 15),Z387,Z387⟩,⟨(R u27 Z1363 27),(R (R Z5030 u15 15) u109 109),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2198,(R Z6282 u111 111),Z2198,Z2198⟩,⟨Z3207,Z7360,Z3207,Z3207⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4529,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u27 Z1571 27),(R (R Z5399 u112 112) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2607,Z6634,Z2607,Z2607⟩,⟨Z3472,(R Z7675 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z982 4),(R Z4770 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z5732 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),Z6842,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3727,(R Z7807 u64 64),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R Z7820 u111 111),(R u1 Z7 1)⟩,⟨(R u4 Z990 4),(R (R Z4777 u78 78) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z5737 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),(R Z6852 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1173,(R (R Z4883 u78 78) u112 112),Z1173,Z1173⟩,⟨Z2026,(R Z6018 u111 111),Z2026,Z2026⟩,⟨(R u121 Z2943 121),(R Z7133 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4108 u15 15) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1394,(R (R Z5036 u15 15) u112 112),Z1394,Z1394⟩,⟨Z2219,Z6354,Z2219,Z2219⟩,⟨(R Z3233 u64 64),(R Z7384 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,Z4546,Z657,Z657⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5404 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2613,Z6654,Z2613,Z2613⟩,⟨Z3493,(R Z7681 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R Z7842 u64 64),(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),(R (R Z4796 u78 78) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1891 53),(R (R Z5817 u109 109) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6931 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3988 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4899 u78 78) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2055,Z6094,Z2055,Z2055⟩,⟨Z2999,(R (R Z7169 u46 46) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z466 u42 42),Z4234,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1455,(R Z5201 u112 112),Z1455,Z1455⟩,⟨(R Z2264 u42 42),(R Z6434 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7555,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z4651 u112 112),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R u1 Z1663 1),(R Z5538 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R (R Z6697 u46 46) u64 64),Z2662,Z2662⟩,⟨Z3572,(R Z7704 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1115 86),(R (R Z4841 u78 78) u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1957,(R Z5841 u112 112),Z1957,Z1957⟩,⟨(R u117 Z2847 117),(R Z7026 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z316,(R Z4028 u78 78),Z316,Z316⟩,⟨Z1302,(R (R Z4972 u15 15) u112 112),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6162,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3072,Z7259,Z3072,Z3072⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4310,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1499,(R (R Z5295 u112 112) u124 124),Z1499,Z1499⟩,⟨Z2404,Z6506,Z2404,Z2404⟩,⟨Z3357,Z7599,Z3357,Z3357⟩⟩,⟨⟨Z879,Z4690,Z879,Z879⟩,⟨(R u106 Z1746 106),(R Z5582 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2684,Z6739,Z2684,Z2684⟩,⟨Z3619,Z7735,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3864,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1132,(R Z4858 u78 78),Z1132,Z1132⟩,⟨Z1977,(R Z5865 u120 120),Z1977,Z1977⟩,⟨(R u57 Z2926 57),(R Z7067 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4048 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1335,(R Z5010 u15 15),Z1335,Z1335⟩,⟨(R u106 Z2184 106),Z6238,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7342 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z609,Z4470,Z609,Z609⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5370 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6562,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R Z7649 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z956,(R (R Z4740 u15 15) u78 78),Z956,Z956⟩,⟨Z1808,(R Z5699 u124 124),Z1808,Z1808⟩,⟨(R u53 Z2729 53),(R Z6778 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3677,(R Z7784 u111 111),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R (R Z7827 u46 46) u111 111),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R (R Z4781 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z5790 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z6872,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z176 1),Z3954,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,(R (R Z4887 u78 78) u112 112),Z1178,Z1178⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7139,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4114 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R (R Z5040 u15 15) u112 112),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨Z3242,(R (R Z7392 u46 46) u111 111),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z666 16),Z4598,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u32 Z1607 32),(R (R Z5412 u120 120) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2635,Z6666,Z2635,Z2635⟩,⟨Z3501,(R Z7685 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R Z7848 u64 64),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4815 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1909 117),(R (R Z5821 u109 109) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),(R Z6970 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z228,(R Z4003 u78 78),Z228,Z228⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4903 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6114,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7187 u64 64),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4246,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1472,Z5247,Z1472,Z1472⟩,⟨(R u106 Z2272 106),Z6454,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3319,(R (R Z7563 u46 46) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R (R Z4659 u112 112) u120 120),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨(R u65 Z1692 65),(R (R Z5559 u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R (R Z6706 u64 64) u111 111),Z2667,Z2667⟩,⟨Z3579,(R Z7719 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1119 86),(R (R Z4845 u78 78) u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1964,(R Z5845 u112 112),Z1964,Z1964⟩,⟨(R Z2880 u64 64),(R Z7036 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z327,(R (R Z4034 u78 78) u120 120),Z327,Z327⟩,⟨Z1312,(R Z4991 u15 15),Z1312,Z1312⟩,⟨(R u106 Z2164 106),Z6178,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3077 u64 64),(R Z7279 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4388,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1504 32),Z5301,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2412,(R Z6521 u111 111),Z2412,Z2412⟩,⟨Z3375,(R Z7622 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z890 u22 22),(R Z4698 u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1765,(R Z5660 u124 124),Z1765,Z1765⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6745 u111 111),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3635,(R Z7753 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R Z4871 u78 78),Z1153,Z1153⟩,⟨Z1986,Z5962,Z1986,Z1986⟩,⟨(R u121 Z2930 121),Z7108,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4078 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1339,(R Z5023 u15 15),Z1339,Z1339⟩,⟨(R u106 Z2188 106),Z6254,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3197,Z7351,Z3197,Z3197⟩⟩,⟨⟨(R Z621 u15 15),(R Z4498 u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1557 32),(R Z5387 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,Z7658,Z3428,Z3428⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4745 u15 15) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1816,Z5719,Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R Z6825 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3690,(R (R Z7793 u46 46) u64 64),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7833 u46 46),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z4787 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z5797 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6879 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3974 u15 15) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R (R Z4891 u78 78) u124 124),Z1182,Z1182⟩,⟨Z2036,Z6050,Z2036,Z2036⟩,⟨(R u57 Z2953 57),(R Z7157 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4190,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5045 u15 15),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2238 u111 111),Z6394,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3258 u111 111),(R Z7397 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z748,(R (R Z4622 u109 109) u112 112),Z748,Z748⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5524 u109 109),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2646,(R Z6674 u46 46),Z2646,Z2646⟩,⟨Z3539,Z7691,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R (R Z7852 u64 64) u111 111),Z35⟩,⟨(R u86 Z1103 86),(R Z4820 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1925,(R (R Z5825 u109 109) u124 124),Z1925,Z1925⟩,⟨(R u53 Z2819 53),Z6986,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4015 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u121 Z1270 121),(R (R Z4930 u15 15) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6130,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),(R Z7223 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z526,Z4290,Z526,Z526⟩,⟨Z1478,(R Z5278 u112 112),Z1478,Z1478⟩,⟨(R Z2318 u46 46),(R Z6478 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3331,Z7576,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R Z4670 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5567 u112 112),Z1706,Z1706⟩,⟨Z2672,Z6719,Z2672,Z2672⟩,⟨Z3594,(R Z7723 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3841,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1123 86),(R Z4850 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1969,(R (R Z5849 u112 112) u120 120),Z1969,Z1969⟩,⟨(R Z2885 u64 64),Z7056,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z332,(R (R Z4038 u78 78) u124 124),Z332,Z332⟩,⟨Z1317,(R (R Z4998 u15 15) u120 120),Z1317,Z1317⟩,⟨(R u106 Z2174 106),Z6206,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7289 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4406 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1512 32),(R Z5333 u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2426 u15 15),(R Z6532 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3385,(R Z7632 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u86 Z903 86),(R Z4718 u120 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1788,(R (R Z5683 u109 109) u120 120),Z1788,Z1788⟩,⟨(R (R Z2718 u120 120) u124 124),Z6767,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3644,(R Z7760 u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1160,(R Z4875 u78 78),Z1160,Z1160⟩,⟨Z2007,Z5982,Z2007,Z2007⟩,⟨(R u121 Z2934 121),(R Z7117 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4094 u15 15) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1347 27),(R Z5027 u15 15),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2195,Z6270,Z2195,Z2195⟩,⟨Z3204,Z7357,Z3204,Z3204⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4520,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u27 Z1564 27),(R (R Z5394 u109 109) u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2582,(R Z6626 u64 64),Z2582,Z2582⟩,⟨Z3469,Z7671,Z3469,Z3469⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4749 u15 15) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R (R Z5728 u109 109) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z6837,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,Z7801,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7838 u46 46),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4792 u78 78) u112 112),Z1023,Z1023⟩,⟨(R u53 Z1874 53),(R Z5801 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),(R Z6900 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3984 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),(R (R Z4895 u78 78) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2044,Z6074,Z2044,Z2044⟩,⟨(R u121 Z2979 121),(R Z7162 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z440,(R Z4226 u112 112),Z440,Z440⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5050 u15 15),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨(R Z3263 u111 111),Z7520,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4638 u109 109) u124 124),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5529 u124 124),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2658,(R Z6686 u64 64),Z2658,Z2658⟩,⟨Z3563,Z7699,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1108 86),(R Z4824 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1948 u46 46),(R (R Z5834 u109 109) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2843 117),(R Z7008 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,(R (R Z4023 u78 78) u112 112),Z281,Z281⟩,⟨(R Z1282 u91 91),(R Z4943 u15 15),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2100 57),Z6146,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3037 121),Z7242,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4298 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1495,(R (R Z5288 u109 109) u120 120),Z1495,Z1495⟩,⟨(R u106 Z2391 106),(R Z6491 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3351,(R Z7584 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R Z4681 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1736 u42 42),(R Z5571 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,Z6734,Z2678,Z2678⟩,⟨Z3614,(R Z7728 u46 46),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3860,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1127 86),(R Z4854 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1973,(R Z5854 u124 124),Z1973,Z1973⟩,⟨(R u57 Z2918 57),Z7062,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4044 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1325,(R (R Z5005 u15 15) u112 112),Z1325,Z1325⟩,⟨(R u106 Z2178 106),(R Z6222 u111 111),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7332,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4414,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u86 Z1531 86),(R Z5356 u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u16 Z2472 16),Z6550,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3413,(R Z7640 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u27 Z922 27),(R (R Z4734 u15 15) u78 78),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1799,(R (R Z5690 u112 112) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z6774,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,(R (R Z7767 u64 64) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1164,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1164,Z1164⟩,⟨Z2016,Z6002,Z2016,Z2016⟩,⟨(R u121 Z2938 121),Z7126,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4098 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1364 27),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2207,(R Z6284 u111 111),Z2207,Z2207⟩,⟨Z3208,(R Z7361 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z651 u109 109),Z4530,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1593,(R (R Z5400 u112 112) u124 124),Z1593,Z1593⟩,⟨Z2608,(R Z6638 u46 46),Z2608,Z2608⟩,⟨Z3475,Z7676,Z3475,Z3475⟩⟩,⟨⟨(R u4 Z984 4),(R Z4772 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R Z5733 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z6843,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R Z7811 u64 64),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36402 ok36402)
